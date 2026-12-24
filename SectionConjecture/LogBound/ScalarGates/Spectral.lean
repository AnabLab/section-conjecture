import OAI.Analysis.Fourier.SpectralProjectors
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.BlockCost
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Binomial

/-!
# Spectral projectors of a label action over any field

[S] (`main.tex`, §"Frames on the finite registers", l.9557–9566) realizes a
permutation `G` of the labels with `G^N = 1` by the projectors
`P_j(G) = N⁻¹ ∑_h ζ^{−jh} G^h` and the frame `z^{[G]} = ∑_j P_j(G) (z^{1/N})^j`.
For a joint action of `(ℤ/N)^J` the same is done with joint characters.

openai/math has this over `ℂ` (`OAI.Analysis.Fourier.spectralProjector`,
`characterMatrix`). The gates of the full rows have coefficients in a number
field inside `qbar`, so here the projectors are defined over any field `F` of
characteristic zero with a primitive `N`-th root of unity. They agree with
openai/math's after any embedding into `ℂ` (`map_projector`). The proofs
follow openai/math's.

Coefficient costs of the projectors at every place (`quote_projector`): the
operator norm is at most one at infinity and at most `‖N‖_v^{−|J|}` at a finite
place ([S] l.9750–9756: "an offset … bounded at finite places by the log norm of
the reciprocal group order").
-/

namespace SectionConjecture.LogBound.ScalarGates

noncomputable section

open Matrix
open Equiv (Perm)

variable {F : Type*} [Field F] {N : ℕ} [NeZero N] {ζ : F} {J m : Type}

/-! ### Additive characters of `ℤ/N` -/

section Phases

variable (hζ : IsPrimitiveRoot ζ N)
include hζ

theorem powVal_add (x y : ZMod N) : ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val :=
  (AddChar.zmodChar N hζ.pow_eq_one).map_add_eq_mul _ _

theorem powVal_nsmul (n : ℕ) (x : ZMod N) : ζ ^ (n • x).val = (ζ ^ x.val) ^ n :=
  (AddChar.zmodChar N hζ.pow_eq_one).map_nsmul_eq_pow _ _

theorem powVal_sum (s : Finset J) (f : J → ZMod N) :
    ζ ^ (∑ j ∈ s, f j).val = ∏ j ∈ s, ζ ^ (f j).val := by
  classical
  induction s using Finset.induction_on <;> simp_all [powVal_add hζ]

theorem powVal_eq_one (x : ZMod N) : ζ ^ x.val = 1 ↔ x = 0 :=
  AddChar.IsPrimitive.zmod_char_eq_one_iff N
    (AddChar.zmodChar_primitive_of_primitive_root N hζ) x

variable [CharZero F] [Fintype J] [DecidableEq J]

theorem sum_powVal_dot (j : J → ZMod N) :
    ∑ d : J → ZMod N, ζ ^ (j ⬝ᵥ d).val =
      if j = 0 then (Fintype.card (J → ZMod N) : F) else 0 := by
  by_cases hj : j = 0
  · simp [hj]
  rw [ite_eq_right hj]
  let ψ : AddChar (J → ZMod N) F :=
    { toFun := fun d => ζ ^ (j ⬝ᵥ d).val
      map_zero_eq_one' := by simp
      map_add_eq_mul' := by intro a b; simp only [dotProduct_add, powVal_add hζ] }
  change ∑ d, ψ d = 0
  rw [AddChar.sum_eq_zero_iff_ne_zero]
  intro he
  apply hj
  funext k
  have : ψ (Pi.single k 1) = 1 := by rw [he]; rfl
  change ζ ^ (j ⬝ᵥ (Pi.single k 1)).val = 1 at this
  simpa using (powVal_eq_one hζ _).mp this

end Phases

/-! ### Projectors and character matrices -/

section Defs

variable [DecidableEq m] [Fintype J] [DecidableEq J]

/-- The projector onto the joint eigenspace of frequency `j` of the action `P` of
`(ℤ/N)^J` on the labels. -/
def projector (ζ : F) (P : (J → ZMod N) → Perm m) (j : J → ZMod N) : Matrix m m F :=
  (Fintype.card (J → ZMod N) : F)⁻¹ • ∑ d, (ζ ^ (-(j ⬝ᵥ d)).val) • (P d).pmat F

/-- The generating matrix `∑_j (∏_k v_k^{j_k}) P_j`; with `v_k` the `N`-th roots of the
arguments, this is the frame `z^{[G]}` of [S] l.9562. -/
def charMatrix {A : Type*} [CommSemiring A] [Algebra F A] (ζ : F) (P : (J → ZMod N) → Perm m)
    (v : J → A) : Matrix m m A :=
  ∑ j : J → ZMod N, (∏ k, (v k) ^ (j k).val) • (projector ζ P j).map (algebraMap F A)

/-- After an embedding into `ℂ` the projector is openai/math's. -/
theorem map_projector (σ : F →+* ℂ) (P : (J → ZMod N) → Perm m) (j : J → ZMod N) :
    (projector ζ P j).map σ = OAI.Analysis.Fourier.spectralProjector (σ ζ) P j := by
  ext
  simp [projector, OAI.Analysis.Fourier.spectralProjector, Matrix.sum_apply,
    Equiv.pmat_apply, apply_ite σ]

theorem projector_ne_zero_map (σ : F →+* ℂ) {P : (J → ZMod N) → Perm m} {j : J → ZMod N}
    (h : projector ζ P j ≠ 0) :
    OAI.Analysis.Fourier.spectralProjector (σ ζ) P j ≠ 0 := by
  rw [← map_projector]
  intro h0
  apply h
  ext x y
  have := congrFun (congrFun h0 x) y
  simpa using this

end Defs

section Laws

variable [CharZero F] [DecidableEq m] [Fintype J] [DecidableEq J]
variable (hζ : IsPrimitiveRoot ζ N) {P : (J → ZMod N) → Perm m}
  (hP : ∀ d e, P (d + e) = P d * P e)
include hζ hP

theorem sum_projector : ∑ j, projector ζ P j = 1 := by
  have hp : P 0 = 1 := by simpa using (hP 0 0).symm
  unfold projector
  rw [← Finset.smul_sum, Finset.sum_comm]
  have key (j d : J → ZMod N) : -(j ⬝ᵥ d) = (-d) ⬝ᵥ j := by
    rw [neg_dotProduct, dotProduct_comm j]
  simp_rw [key, ← Finset.sum_smul, sum_powVal_dot hζ]
  simp [ite_smul, hp, smul_smul]

variable [Fintype m]

omit [CharZero F] in
theorem pmat_mul_projector (d j : J → ZMod N) :
    (P d).pmat F * projector ζ P j = (ζ ^ (j ⬝ᵥ d).val) • projector ζ P j := by
  unfold projector
  rw [Matrix.mul_smul, smul_comm (ζ ^ _), Matrix.mul_sum]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft d) _ _ fun e => ?_
  rw [Matrix.mul_smul, show Equiv.addLeft d e = d + e from rfl, hP, Equiv.pmat_mul_perm,
    smul_smul, ← powVal_add hζ, dotProduct_add, neg_add, add_neg_cancel_left]

omit [CharZero F] in
theorem projector_eq_zero {d j : J → ZMod N} (hd : P d = 1) (hne : j ⬝ᵥ d ≠ 0) :
    projector ζ P j = 0 := by
  have hzero : (ζ ^ (j ⬝ᵥ d).val - 1) • projector ζ P j = 0 := by
    rw [sub_smul, ← pmat_mul_projector hζ hP, hd, Equiv.pmat_one, one_mul, one_smul, sub_self]
  rwa [smul_eq_zero, sub_eq_zero, powVal_eq_one hζ, or_iff_right hne] at hzero

theorem projector_mul (j k : J → ZMod N) :
    projector ζ P j * projector ζ P k = if j = k then projector ζ P j else 0 := by
  have key (d : J → ZMod N) : -(j ⬝ᵥ d) + k ⬝ᵥ d = (k - j) ⬝ᵥ d := by
    rw [sub_dotProduct, sub_eq_neg_add]
  conv_lhs => lhs; rw [projector]
  rw [Matrix.smul_mul, Matrix.sum_mul]
  simp_rw [Matrix.smul_mul, pmat_mul_projector hζ hP, smul_smul, ← powVal_add hζ, key]
  simp only [← Finset.sum_smul, sum_powVal_dot hζ, sub_eq_zero, eq_comm (a := k)]
  split_ifs
  · subst k
    rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]
  · rw [zero_smul, smul_zero]

variable {A : Type*} [CommRing A] [Algebra F A]

theorem charMatrix_one : charMatrix ζ P (1 : J → A) = 1 := by
  simp only [charMatrix, Pi.one_apply, one_pow, Finset.prod_const_one, one_smul,
    ← RingHom.mapMatrix_apply, ← map_sum, sum_projector hζ hP, map_one]

theorem charMatrix_mul (v w : J → A) :
    charMatrix ζ P (v * w) = charMatrix ζ P v * charMatrix ζ P w := by
  unfold charMatrix
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum]
  simp_rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul, projector_mul hζ hP]
  rw [Fintype.sum_eq_single j]
  · simp only [Pi.mul_apply, mul_pow, Finset.prod_mul_distrib, ite_true]
  · intro k hk
    rw [ite_eq_right (Ne.symm hk), Matrix.map_zero _ (map_zero _), smul_zero]

/-- The character matrices of units are inverse to each other. -/
theorem charMatrix_mul_inv (v : J → Aˣ) :
    charMatrix ζ P (fun k => (v k : A)) * charMatrix ζ P (fun k => (((v k)⁻¹ : Aˣ) : A)) = 1 := by
  rw [← charMatrix_mul hζ hP]
  convert charMatrix_one hζ hP using 2
  funext k
  simp

theorem charMatrix_inv_mul (v : J → Aˣ) :
    charMatrix ζ P (fun k => (((v k)⁻¹ : Aˣ) : A)) * charMatrix ζ P (fun k => (v k : A)) = 1 := by
  rw [← charMatrix_mul hζ hP]
  convert charMatrix_one hζ hP using 2
  funext k
  simp

end Laws

/-! ### Costs of the projectors at every place -/

section Costs

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real

variable [CharZero F] [DecidableEq m] [Fintype m] [Fintype J] [DecidableEq J]

theorem opNorm_pmat_le {v : Option Nat.Primes} (f : m ≃ m) :
    opNorm v (f.pmat (completedAt v)) ≤ 1 := by
  rw [← Matrix.mul_one (f.pmat (completedAt v)), Equiv.pmat_mul]
  exact (opNorm_submatrix v _ f.symm.injective Function.injective_id).trans (opNorm_one_le v)

/-- The offset of a joint projector: zero at infinity, `|J| log ‖N‖_v⁻¹` at a finite place. -/
def projCost (v : Option Nat.Primes) (N : ℕ) (J : Type) [Fintype J] : ℝ :=
  if v = none then 0 else Fintype.card J * wild v N

theorem projCost_nonneg (v : Option Nat.Primes) (N : ℕ) (J : Type) [Fintype J] :
    0 ≤ projCost v N J := by
  unfold projCost
  split
  · exact le_rfl
  · exact mul_nonneg (Nat.cast_nonneg _) (wild_nonneg v N)

theorem opNorm_projector_le (hζ : IsPrimitiveRoot ζ N) {v : Option Nat.Primes}
    (σ : F →+* completedAt v) (P : (J → ZMod N) → Perm m) (j : J → ZMod N) :
    opNorm v ((projector ζ P j).map σ) ≤ exp (projCost v N J) := by
  have hζv : ∀ k : ℕ, ‖σ (ζ ^ k)‖ = 1 := fun k => by
    rw [map_pow, norm_pow]
    have : ‖σ ζ‖ = 1 := (isOfFinOrder_iff_pow_eq_one.2
      ⟨N, NeZero.pos N, by rw [← map_pow, hζ.pow_eq_one, map_one]⟩).norm_eq_one
    rw [this, one_pow]
  have hmap : (projector ζ P j).map σ =
      (σ (Fintype.card (J → ZMod N) : F)⁻¹) •
        ∑ d, σ (ζ ^ (-(j ⬝ᵥ d)).val) • (P d).pmat (completedAt v) := by
    ext x y
    simp [projector, Matrix.sum_apply, Equiv.pmat_apply, apply_ite σ]
  have hterm : ∀ d, opNorm v (σ (ζ ^ (-(j ⬝ᵥ d)).val) • (P d).pmat (completedAt v)) ≤ 1 :=
    fun d => by rw [opNorm_smul, hζv, one_mul]; exact opNorm_pmat_le _
  have hcard : ‖σ (Fintype.card (J → ZMod N) : F)⁻¹‖ =
      ‖(N : completedAt v)‖⁻¹ ^ Fintype.card J := by
    rw [map_inv₀, map_natCast, norm_inv, Fintype.card_fun, ZMod.card, Nat.cast_pow, norm_pow,
      inv_pow]
  rw [hmap, opNorm_smul, hcard]
  by_cases hv : v = none
  · subst v
    rw [projCost, ite_eq_left rfl, exp_zero]
    calc ‖(N : completedAt none)‖⁻¹ ^ Fintype.card J *
          opNorm none (∑ d, σ (ζ ^ (-(j ⬝ᵥ d)).val) • (P d).pmat (completedAt none))
        ≤ ‖(N : completedAt none)‖⁻¹ ^ Fintype.card J * ∑ _d : J → ZMod N, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left ((opNorm_sum_le _ _ _).trans
            (Finset.sum_le_sum fun d _ => hterm d)) (by positivity)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul,
            mul_one, Nat.cast_pow]
          change ‖((N : ℂ))‖⁻¹ ^ Fintype.card J * (N : ℝ) ^ Fintype.card J = 1
          rw [Complex.norm_natCast, ← mul_pow, inv_mul_cancel₀ (by exact_mod_cast NeZero.ne N),
            one_pow]
  · rw [projCost, ite_eq_right hv]
    have hsum : opNorm v (∑ d, σ (ζ ^ (-(j ⬝ᵥ d)).val) • (P d).pmat (completedAt v)) ≤ 1 :=
      ultra_sum_op hv zero_le_one fun d _ => hterm d
    have hN : 0 < ‖(N : completedAt v)‖ := norm_pos_iff.mpr (by exact_mod_cast NeZero.ne N)
    calc ‖(N : completedAt v)‖⁻¹ ^ Fintype.card J *
          opNorm v (∑ d, σ (ζ ^ (-(j ⬝ᵥ d)).val) • (P d).pmat (completedAt v))
        ≤ ‖(N : completedAt v)‖⁻¹ ^ Fintype.card J * 1 :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = exp (Fintype.card J * wild v N) := by
          rw [mul_one, wild, ite_eq_right hv, ← Real.exp_log (inv_pos.mpr hN), ← Real.exp_nat_mul,
            Real.log_inv]

/-- The projector, as a matrix of constant Puiseux series, at every place. -/
theorem quote_projector {L K : Type} [Fintype L] [Field K] [CharZero K] {e : L → ℕ+}
    {v : Option Nat.Primes} (σ : K →+* completedAt v) {h : L → ℝ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ N) (P : (J → ZMod N) → Perm m) (j : J → ZMod N) :
    Quote e v σ h 0 (projCost v N J) ((projector ζ P j).map HahnSeries.C) :=
  quote_C (opNorm_projector_le hζ σ P j)

end Costs

end

end SectionConjecture.LogBound.ScalarGates
