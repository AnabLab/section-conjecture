import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Weights
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Exp
import SectionConjecture.PartI.GenericRank
import OAI.NumberTheory.Transcendence.PadicLogarithms.Theorems

/-!
# Shifting generators puts the constant row in the row span

The linear algebra behind the scalar in (11.4) (`eq:matrix`), for the argument from
`p`-adic logarithms of Frobenius elements.

The rows `r i` have entries in a ring `A ⊆ L`. Suppose that for every set `s` of at most
as many indices as columns some ring map `φ : A → L` fixes the rows in `s` and sends some row `r i` to
`r i + c`. Then `c` lies in the `L`-span of the rows (`mem_span_of_shift`).

Each minor that is nonzero after applying `φ` is already nonzero over `A`,
and therefore remains nonzero under the embedding into `L`. Thus applying `φ`
can only lower the rank (`PartI.rank_map_le_rank_map`). Take finitely many
rows spanning all rows, and choose `i`, `φ`
for them. Adding `r i` to these rows does not raise the rank, so adding
`φ (r i) = r i + c` does not either. Hence `r i + c`, and with it `c`, lies in the span.

`algebraMap_mem_span_of_shift` is the case of rows `∑ j, w i j t • a i j` with
coefficients in `K`, coefficient sums `∑ j, w i j t = c t` independent of `i`, and
shifts `a i j ↦ a i j + 1`.
-/

open Matrix Module

namespace SectionConjecture.LogBound.Kummer.ShiftSpan

noncomputable section

section Core

variable {A L ι d : Type*} [CommRing A] [Field L] [Fintype d]

/-- Rows `r i` with entries in a ring `A` embedded in a field `L` by `f`. Suppose that
for every set `s` with at most as many indices as columns there is a row `r i` and a
ring map `φ` that sends
`r i` to `r i + c` and fixes every row in `s`. Then `c` lies in the `L`-span of the rows.
The map `φ` need not be injective. Linear algebra for the scalar in (11.4)
(`eq:matrix`). -/
theorem mem_span_of_shift (f : A →+* L) (hf : Function.Injective f) (r : ι → d → A)
    (c : d → L)
    (h : ∀ s : Finset ι, s.card ≤ Fintype.card d → ∃ i, ∃ φ : A →+* L,
      (∀ t, φ (r i t) = f (r i t) + c t) ∧ ∀ k ∈ s, ∀ t, φ (r k t) = f (r k t)) :
    c ∈ Submodule.span L (Set.range fun i t => f (r i t)) := by
  classical
  set R : ι → d → L := fun i t => f (r i t)
  -- finitely many rows spanning all rows
  obtain ⟨κ, a, -, haspan, hali⟩ := exists_linearIndependent' L R
  have : Finite κ := hali.finite
  have : Fintype κ := Fintype.ofFinite κ
  obtain ⟨i, φ, hφi, hφs⟩ := h (Finset.univ.image a) (by
    apply le_trans Finset.card_image_le
    simpa using hali.fintype_card_le_finrank)
  -- the row `r i` together with the spanning rows
  let M : Matrix (Option κ) d A := Matrix.of fun o => Option.elim o (r i) fun k => r (a k)
  have hle : (M.map φ).rank ≤ (M.map f).rank :=
    SectionConjecture.PartI.rank_map_le_rank_map M f hf φ
  have hf_le : Submodule.span L (Set.range (M.map f).row) ≤
      Submodule.span L (Set.range R) := by
    rw [Submodule.span_le]
    rintro _ ⟨o, rfl⟩
    cases o with
    | none => exact Submodule.subset_span ⟨i, rfl⟩
    | some k => exact Submodule.subset_span ⟨a k, rfl⟩
  have hφ_ge : Submodule.span L (Set.range (R ∘ a)) ≤
      Submodule.span L (Set.range (M.map φ).row) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hk : (M.map φ).row (some k) = (R ∘ a) k := funext fun t =>
      hφs (a k) (Finset.mem_image_of_mem a (Finset.mem_univ k)) t
    exact Submodule.subset_span ⟨some k, hk⟩
  have hfin : finrank L (Submodule.span L (Set.range (M.map φ).row)) ≤
      finrank L (Submodule.span L (Set.range (R ∘ a))) :=
    calc finrank L (Submodule.span L (Set.range (M.map φ).row)) = (M.map φ).rank :=
          (Matrix.rank_eq_finrank_span_row _).symm
      _ ≤ (M.map f).rank := hle
      _ = finrank L (Submodule.span L (Set.range (M.map f).row)) :=
          Matrix.rank_eq_finrank_span_row _
      _ ≤ finrank L (Submodule.span L (Set.range R)) := Submodule.finrank_mono hf_le
      _ = finrank L (Submodule.span L (Set.range (R ∘ a))) := by rw [haspan]
  have heq := Submodule.eq_of_le_of_finrank_le hφ_ge hfin
  have hmem : R i + c ∈ Submodule.span L (Set.range R) := by
    have hi : (M.map φ).row none = R i + c := funext fun t => hφi t
    rw [← haspan, heq, ← hi]
    exact Submodule.subset_span ⟨none, rfl⟩
  have hRi : R i ∈ Submodule.span L (Set.range R) := Submodule.subset_span ⟨i, rfl⟩
  simpa using sub_mem hmem hRi

end Core

section Generators

variable {K L ι J d : Type*} [Field K] [Field L] [Algebra K L] [Fintype J] [Fintype d]

/-- The constant row from shifts of generators, for the scalar in (11.4) (`eq:matrix`).
The rows are `t ↦ ∑ j, w i j t • a i j` with coefficients in `K`, and the coefficient
sums `∑ j, w i j t = c t` do not depend on `i`. Let `S` be a subalgebra containing every
`a k j`. Suppose that for every set `s` with at most as many indices as columns there is an `i` and a
`K`-algebra map `S → L` sending `a i j ↦ a i j + 1` and fixing `a k j` for `k ∈ s`. Then
the constant row `c` lies in the `L`-span of the rows. -/
theorem algebraMap_mem_span_of_shift (S : Subalgebra K L) (a : ι → J → L)
    (ha : ∀ i j, a i j ∈ S) (w : ι → J → d → K) (c : d → K)
    (hw : ∀ i t, ∑ j, w i j t = c t)
    (h : ∀ s : Finset ι, s.card ≤ Fintype.card d → ∃ i, ∃ φ : S →ₐ[K] L,
      (∀ j, φ ⟨a i j, ha i j⟩ = a i j + 1) ∧ ∀ k ∈ s, ∀ j, φ ⟨a k j, ha k j⟩ = a k j) :
    (fun t => algebraMap K L (c t)) ∈
      Submodule.span L (Set.range fun i t => ∑ j, algebraMap K L (w i j t) * a i j) := by
  let r : ι → d → S := fun i t => ∑ j, algebraMap K S (w i j t) * (⟨a i j, ha i j⟩ : S)
  have hr : ∀ (ψ : S →ₐ[K] L) i t,
      ψ (r i t) = ∑ j, algebraMap K L (w i j t) * ψ ⟨a i j, ha i j⟩ := by
    intro ψ i t
    show ψ (∑ j, algebraMap K S (w i j t) * (⟨a i j, ha i j⟩ : S)) = _
    simp only [map_sum, map_mul, AlgHom.commutes]
  have hrS : ∀ i t, S.val (r i t) = ∑ j, algebraMap K L (w i j t) * a i j :=
    fun i t => hr S.val i t
  have key : (fun t => algebraMap K L (c t)) ∈
      Submodule.span L (Set.range fun i t => S.val.toRingHom (r i t)) := by
    refine mem_span_of_shift S.val.toRingHom (fun _ _ hxy => Subtype.ext hxy) r
      (fun t => algebraMap K L (c t)) fun s hs => ?_
    obtain ⟨i, φ, hφi, hφs⟩ := h s hs
    refine ⟨i, φ.toRingHom, fun t => ?_, fun k hk t => ?_⟩
    · change φ (r i t) = S.val (r i t) + algebraMap K L (c t)
      rw [hr φ, hrS, ← hw i t, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hφi j, mul_add, mul_one]
    · change φ (r k t) = S.val (r k t)
      rw [hr φ, hrS]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hφs k hk j]
  have hfun : (fun i t => S.val.toRingHom (r i t)) =
      fun i t => ∑ j, algebraMap K L (w i j t) * a i j :=
    funext fun i => funext fun t => hrS i t
  rwa [hfun] at key

end Generators

open OAI.NumberTheory.Transcendence.PadicLogarithms

attribute [local instance 2000] Valued.completable

variable {ι J d : Type} [Fintype ι] [Fintype J] [Fintype d] (p : ℕ) [Fact p.Prime]

private def combination {α K : Type} [Fintype α] [CommRing K] (x : α → K) : (α → ℤ) →+ K where
  toFun n := ∑ i, (n i : K) * x i
  map_zero' := by simp
  map_add' := by simp [add_mul, Finset.sum_add_distrib]

private lemma combination_single {α K : Type} [Fintype α] [DecidableEq α] [CommRing K]
    (x : α → K) (i : α) : combination x (Pi.single i 1) = x i := by
  simp [combination, Pi.single_apply]

/-- If every multiplicative relation up to powers of p has zero total weight
in every row, then the constant vector belongs to the span of the log rows. -/
theorem mem_span_of_log_weight (a : ι → J → ℂ_[p]) (ha : ∀ i j, a i j ≠ 0)
    (halg : ∀ i j, IsAlgebraic ℚ (a i j)) (hd : Fintype.card d < Fintype.card ι)
    (w : ι → J → d → cpAlg p) (c : d → cpAlg p) (hw : ∀ i t, ∑ j, w i j t = c t)
    (hrel : ∀ (n : ι × J → ℤ) (m : ℕ), 0 < m → ∀ z : ℤ,
        (∏ x, a x.1 x.2 ^ n x) ^ m = (p : ℂ_[p]) ^ z → ∀ i, ∑ j, n (i,j) = 0) :
    (fun t => algebraMap (cpAlg p) ℂ_[p] (c t)) ∈
      Submodule.span ℂ_[p] (Set.range fun i t =>
        ∑ j, algebraMap (cpAlg p) ℂ_[p] (w i j t) * PadicComplex.log (a i j)) := by
  classical
  let L : ι × J → ℂ_[p] := fun x => PadicComplex.log (a x.1 x.2)
  have hL (x) : L x ∈ logs p := ⟨_, ha _ _, halg _ _, rfl⟩
  refine algebraMap_mem_span_of_shift (logRing p (cpAlg p)) (fun i j => L (i,j))
    (fun i j => Algebra.subset_adjoin (hL (i,j))) w c hw fun s hs => ?_
  obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
    by_contra! h
    exact (hs.trans_lt hd).ne (by rw [Finset.eq_univ_of_forall h, Finset.card_univ])
  let D : ι × J → ℂ_[p] := fun x => if x.1 = i then 1 else 0
  have hker (n) (hn : combination L n = 0) : combination (L + D) n = 0 := by
    have hz : PadicComplex.log (∏ x, a x.1 x.2 ^ n x) = 0 := by
      rw [PadicComplex.log_prod (fun x _ => zpow_ne_zero _ (ha _ _))]
      simpa only [PadicComplex.log_zpow, combination, AddMonoidHom.coe_mk, ZeroHom.coe_mk, L]
        using hn
    obtain ⟨m, hm, z, hz⟩ := (PadicComplex.log_eq_zero
      (Finset.prod_ne_zero_iff.mpr (fun x _ => zpow_ne_zero _ (ha _ _)))).mp hz
    have hd0 : combination D n = 0 := by
      change ∑ x, (n x : ℂ_[p]) * D x = 0
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simp [D, ← Int.cast_sum, hrel n m hm z hz i]
      · intro k _ hki
        simp [D, hki]
      · simp
    simpa [combination, mul_add, Finset.sum_add_distrib] using congrArg₂ (· + ·) hn hd0
  obtain ⟨φ, hφ⟩ := Specialization.assembled p (cpAlg p)
    (fun x => mem_algebraicClosure_iff.mp x.property) _ _ hker
  have key (x : ι × J) :
      φ ⟨L x, Algebra.subset_adjoin (hL x)⟩ = L x + D x := by
    have h := hφ (Pi.single x 1) (by rw [combination_single]; exact hL x)
    simpa only [combination_single, Pi.add_apply] using h
  refine ⟨i, φ, fun j => ?_, fun k hk j => ?_⟩
  · simpa only [D, ite_true] using key (i,j)
  · have hki : k ≠ i := fun h => hi (h ▸ hk)
    simpa only [D, ite_eq_right hki, add_zero] using key (k,j)

end
end SectionConjecture.LogBound.Kummer.ShiftSpan


namespace SectionConjecture.Standard

/-- A product of integral powers of a fixed nonzero element of a field. -/
private theorem prod_zpow_eq_zpow_sum₀ {J K : Type*} [Field K] {x : K} (hx : x ≠ 0)
    (s : Finset J) (n : J → ℤ) : ∏ j ∈ s, x ^ n j = x ^ ∑ j ∈ s, n j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ hx]

/-- The `r`-adic valuation as a homomorphism on nonzero rationals: it is `1` at `r` and
trivial at every other prime. -/
private theorem exists_ratValuation {r : ℕ} (hr : r.Prime) :
    ∃ v : ℚˣ →* Multiplicative ℤ,
      (∀ x : ℚˣ, (x : ℚ) = (r : ℚ) → v x = Multiplicative.ofAdd (1 : ℤ)) ∧
      ∀ (x : ℚˣ) (l : ℕ), l.Prime → l ≠ r → (x : ℚ) = (l : ℚ) → v x = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  let v : ℚˣ →* Multiplicative ℤ :=
    MonoidHom.mk' (fun x : ℚˣ ↦ Multiplicative.ofAdd (padicValRat r (x : ℚ))) fun x y ↦ by
      change Multiplicative.ofAdd (padicValRat r ((x * y : ℚˣ) : ℚ)) =
        Multiplicative.ofAdd (padicValRat r (x : ℚ)) *
          Multiplicative.ofAdd (padicValRat r (y : ℚ))
      rw [Units.val_mul, padicValRat.mul x.ne_zero y.ne_zero, ofAdd_add]
  refine ⟨v, fun x hx ↦ ?_, fun x l hl hlr hx ↦ ?_⟩
  · change Multiplicative.ofAdd (padicValRat r (x : ℚ)) = Multiplicative.ofAdd (1 : ℤ)
    rw [hx, padicValRat.self hr.one_lt]
  · have hdvd : ¬ r ∣ l := fun h ↦ hlr ((Nat.prime_dvd_prime_iff_eq hr hl).mp h).symm
    change Multiplicative.ofAdd (padicValRat r (x : ℚ)) = 1
    rw [hx, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hdvd, Nat.cast_zero, ofAdd_zero]

/-- Let `a i j` be complex numbers with `‖a i j‖ ^ 2 = q i ^ f i`, where the `q i` are distinct
primes different from `p` and `f i ≠ 0`. If a power of a Laurent monomial in the `a i j` is an
integral power of `p`, then the exponents over each `i` sum to zero. -/
theorem sum_eq_zero_of_prod_zpow_pow_eq_prime_zpow {ι J : Type*} [Fintype ι] [Fintype J]
    {p : ℕ} (hp : p.Prime) {q : ι → ℕ} (hq : Function.Injective q)
    (hqprime : ∀ i, (q i).Prime) (hqp : ∀ i, q i ≠ p)
    {f : ι → ℤ} (hf : ∀ i, f i ≠ 0) {a : ι → J → ℂ}
    (ha : ∀ i j, ‖a i j‖ ^ 2 = (q i : ℝ) ^ f i)
    (n : ι × J → ℤ) {m : ℕ} (hm : 0 < m) (z : ℤ)
    (h : (∏ x : ι × J, (a x.1 x.2) ^ n x) ^ m = (p : ℂ) ^ z) :
    ∀ i, ∑ j, n (i, j) = 0 := by
  -- The squared norm of the monomial.
  have hprod : ‖∏ x : ι × J, (a x.1 x.2) ^ n x‖ ^ 2 =
      ∏ k, (q k : ℝ) ^ (f k * ∑ j, n (k, j)) := by
    rw [norm_prod, ← Finset.prod_pow, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk : (q k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hqprime k).ne_zero
    rw [Finset.mul_sum, ← prod_zpow_eq_zpow_sum₀ hk]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change ‖a k j ^ n (k, j)‖ ^ 2 = (q k : ℝ) ^ (f k * n (k, j))
    rw [zpow_mul, ← ha k j, norm_zpow, ← zpow_natCast (‖a k j‖ ^ n (k, j)) 2,
      ← zpow_natCast ‖a k j‖ 2, ← zpow_mul, ← zpow_mul, mul_comm]
  -- The resulting equation between real numbers.
  have hreal : (∏ k, (q k : ℝ) ^ (f k * ∑ j, n (k, j))) ^ m = ((p : ℝ) ^ z) ^ 2 := by
    rw [← hprod, ← pow_mul, mul_comm 2 m, pow_mul, ← norm_pow, h, norm_zpow,
      Complex.norm_natCast]
  -- The same equation between nonzero rational numbers.
  have hQex : ∀ k, ∃ u : ℚˣ, (u : ℚ) = (q k : ℚ) := fun k ↦
    ⟨Units.mk0 (q k : ℚ) (Nat.cast_ne_zero.mpr (hqprime k).ne_zero), rfl⟩
  choose Q hQ using hQex
  obtain ⟨P, hP⟩ : ∃ u : ℚˣ, (u : ℚ) = (p : ℚ) :=
    ⟨Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero), rfl⟩
  have hunits : (∏ k, Q k ^ (f k * ∑ j, n (k, j))) ^ m = (P ^ z) ^ 2 := by
    apply Units.ext
    apply Rat.cast_injective (α := ℝ)
    simp only [Units.val_pow_eq_pow_val, Units.coe_prod, Units.val_zpow_eq_zpow_val, hQ, hP,
      Rat.cast_pow, Rat.cast_prod, Rat.cast_zpow, Rat.cast_natCast]
    exact hreal
  -- Take the valuation at `q i`.
  intro i
  obtain ⟨v, hv, hv'⟩ := exists_ratValuation (hqprime i)
  have hprodv : v (∏ k, Q k ^ (f k * ∑ j, n (k, j))) =
      Multiplicative.ofAdd (1 : ℤ) ^ (f i * ∑ j, n (i, j)) := by
    rw [map_prod v, Finset.prod_eq_single i]
    · rw [map_zpow v, hv (Q i) (hQ i)]
    · intro k _ hki
      rw [map_zpow v, hv' (Q k) (q k) (hqprime k) (fun hk ↦ hki (hq hk)) (hQ k), one_zpow]
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  have hval := congrArg v hunits
  rw [map_pow v, map_pow v, hprodv, map_zpow v, hv' P p hp (hqp i).symm hP, one_zpow, one_pow,
    ← zpow_natCast, ← zpow_mul] at hval
  have hint := congrArg Multiplicative.toAdd hval
  rw [toAdd_zpow, toAdd_ofAdd, toAdd_one, smul_eq_mul, mul_one] at hint
  -- `hint : f i * ∑ j, n (i, j) * m = 0`
  rcases mul_eq_zero.mp hint with h₁ | h₁
  · exact (mul_eq_zero.mp h₁).resolve_left (hf i)
  · exact absurd h₁ (Nat.cast_ne_zero.mpr hm.ne')

end SectionConjecture.Standard

namespace SectionConjecture.Standard

open OAI.NumberTheory.Transcendence.PadicLogarithms
open OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces

attribute [local instance 2000] Valued.completable

variable {ι J d : Type} [Fintype ι] [Fintype J] [Fintype d] (p : ℕ) [Fact p.Prime]

/-- Every Frobenius row has a well-defined weight at its own prime, and the other
rows have weight zero there. Applied to the trace of the logarithm this gives the
trace of the identity in the span of those rows. -/
theorem mem_span_of_weighs {q : ι → ℕ} (hq : Function.Injective q)
    (hqprime : ∀ i, (q i).Prime) (hqp : ∀ i, q i ≠ p)
    {f : ι → ℤ} (hf : ∀ i, f i ≠ 0) {a : ι → J → ℂ_[p]}
    (ha : ∀ i j, Weighs (q i) (f i) (a i j)) (hd : Fintype.card d < Fintype.card ι)
    (w : ι → J → d → cpAlg p) (c : d → cpAlg p) (hw : ∀ i t, ∑ j, w i j t = c t) :
    (fun t => algebraMap (cpAlg p) ℂ_[p] (c t)) ∈
      Submodule.span ℂ_[p] (Set.range fun i t =>
        ∑ j, algebraMap (cpAlg p) ℂ_[p] (w i j t) * PadicComplex.log (a i j)) := by
  refine LogBound.Kummer.ShiftSpan.mem_span_of_log_weight p a
    (fun i j => (ha i j).ne_zero (hqprime i).pos)
    (fun i j => (ha i j).algebraic) hd w c hw fun n m hm z hz => ?_
  let b : ι → J → cpAlg p := fun i j => ⟨_, (ha i j).choose⟩
  let σ : cpAlg p →+* ℂ := (IsAlgClosed.lift : cpAlg p →ₐ[ℚ] ℂ).toRingHom
  have hb : (∏ x : ι × J, b x.1 x.2 ^ n x) ^ m = (p : cpAlg p) ^ z := by
    apply (cpAlg p).val.injective
    simp only [map_pow, map_prod, map_zpow₀, map_natCast]
    exact hz
  refine sum_eq_zero_of_prod_zpow_pow_eq_prime_zpow (Fact.out : p.Prime)
    hq hqprime hqp hf (a := fun i j => σ (b i j))
    (fun i j => (ha i j).choose_spec σ) n hm z ?_
  simpa only [map_pow, map_prod, map_zpow₀, map_natCast] using congrArg σ hb

end SectionConjecture.Standard
