import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.RingHoms
import SectionConjecture.PartI.PowerSaturation

/-!
# Counting ranks modulo `p` and the growth of the defect

The rank comparison in the final counting argument of draft §5, Theorem 5.1
(`thm:metrotower`, `splitglobal.tex` lines 569–595).
-/

namespace SectionConjecture.PartI

open Module

variable {R k M W : Type*} [CommRing R] [Field k] [AddCommGroup M] [Module R M]
  [AddCommGroup W] [Module k W] {σ : R →+* k}

/-- The subspace spanned by the reductions of elements of `N` under a semilinear map. -/
def reductionSpan (f : M →ₛₗ[σ] W) (N : Submodule R M) : Submodule k W :=
  Submodule.span k (f '' (N : Set M))

private theorem reductionSpan_eq_span_basis {I : Type*} [Fintype I]
    (f : M →ₛₗ[σ] W) (N : Submodule R M) (b : Basis I R N) :
    reductionSpan f N = Submodule.span k (Set.range fun i ↦ f (b i : M)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    let xN : N := ⟨x, hx⟩
    change f (xN : M) ∈ _
    rw [← b.sum_repr xN]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smulₛₗ]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨_, (b i).property, rfl⟩

private theorem finite_reductionSpan [Nontrivial R] (f : M →ₛₗ[σ] W) (N : Submodule R M)
    [Module.Free R N] [Module.Finite R N] : Module.Finite k (reductionSpan f N) := by
  rw [reductionSpan_eq_span_basis f N (Module.finBasis R N)]
  exact Module.Finite.span_of_finite k (Set.finite_range _)

variable [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R M] [Module.Free R M]

/-- A semilinear reduction of a submodule of a finite free PID module has rank
at most the rank of the submodule (draft Theorem 5.1, `thm:metrotower`). -/
theorem reductionSpan_finrank_le (f : M →ₛₗ[σ] W) (N : Submodule R M) :
    finrank k (reductionSpan f N) ≤ finrank R N := by
  rw [reductionSpan_eq_span_basis f N (Module.finBasis R N)]
  simpa only [Set.finrank, Fintype.card_fin] using (finrank_range_le_card (R := k)
    (fun i ↦ f (Module.finBasis R N i : M)))

/-- For a saturated submodule of a finite free PID module, the rank of a semilinear
reduction can increase by at most the quotient rank (draft Theorem 5.1, `thm:metrotower`). -/
theorem reductionSpan_finrank_le_add_quotient (f : M →ₛₗ[σ] W) (N : Submodule R M)
    [Module.IsTorsionFree R (M ⧸ N)] :
    finrank k (reductionSpan f ⊤) ≤ finrank k (reductionSpan f N) + finrank R (M ⧸ N) := by
  obtain ⟨s, hs⟩ := N.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr N.mkQ_surjective)
  let g : (M ⧸ N) →ₛₗ[σ] W := f.comp s
  let A := reductionSpan f N
  let B := reductionSpan g ⊤
  have hadd : reductionSpan f ⊤ ≤ A ⊔ B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, _, rfl⟩
    let q := N.mkQ x
    have hq : N.mkQ (s q) = q := DFunLike.congr_fun hs q
    have hx : x - s q ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hq]
      exact sub_self _
    have hxa : f (x - s q) ∈ A := Submodule.subset_span ⟨_, hx, rfl⟩
    have hxb : f (s q) ∈ B := Submodule.subset_span ⟨q, Submodule.mem_top, rfl⟩
    rw [← sub_add_cancel x (s q), map_add]
    exact (A ⊔ B).add_mem ((show A ≤ A ⊔ B from le_sup_left) hxa)
      ((show B ≤ A ⊔ B from le_sup_right) hxb)
  have hB := reductionSpan_finrank_le g (⊤ : Submodule R (M ⧸ N))
  rw [finrank_top] at hB
  have : Module.Finite k A := finite_reductionSpan f N
  have : Module.Finite k B := finite_reductionSpan g ⊤
  exact (Submodule.finrank_mono hadd).trans
    ((Submodule.finrank_add_le_finrank_add_finrank A B).trans (Nat.add_le_add_left hB _))

end SectionConjecture.PartI

namespace SectionConjecture.PartI

open scoped Pointwise

variable (p : ℕ) [Fact p.Prime] (R : Type*) [AddCommGroup R] [Module ℤ_[p] R]

/-- The target for reduction modulo `p` in the last step of Theorem 5.1. -/
abbrev ModPReduction := R ⧸ (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] R)

noncomputable instance : Module (ZMod p) (ModPReduction p R) :=
  AddCommGroup.zmodModule fun x ↦ by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] R)) x
    rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      ← Nat.cast_smul_eq_nsmul ℤ_[p]]
    exact ⟨y, Submodule.mem_top, rfl⟩

/-- The canonical semilinear reduction from a `ℤ_p`-module to its quotient modulo `p`. -/
noncomputable def modPReduction : R →ₛₗ[PadicInt.toZMod (p := p)] ModPReduction p R where
  toFun := ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] R)).mkQ
  map_add' _ _ := map_add _ _ _
  map_smul' a x := by
    have ha : a - ((PadicInt.toZMod a).val : ℤ_[p]) ∈
        RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
      simp only [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at ha
    obtain ⟨b, hb⟩ := ha
    rw [← ZMod.natCast_zmod_val (PadicInt.toZMod a), Nat.cast_smul_eq_nsmul,
      ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← map_sub,
      ← sub_smul, hb, mul_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨b • x, Submodule.mem_top, rfl⟩

/-- The kernel of the canonical reduction is exactly the submodule of multiples of `p`. -/
theorem modPReduction_ker :
    (modPReduction p R).ker = (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] R) := by
  ext x
  exact Submodule.Quotient.mk_eq_zero _

end SectionConjecture.PartI

namespace SectionConjecture.PartI

open Module Filter
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {M R W : Type*}
  [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M] [Module.Free ℤ_[p] M]
  [AddCommGroup R] [Module ℤ_[p] R] [Module.Finite ℤ_[p] R] [Module.Free ℤ_[p] R]
  [AddCommGroup W] [Module (ZMod p) W]

omit [Module.Finite ℤ_[p] M] [Module.Free ℤ_[p] M] in
/-- Draft Theorem 5.1 (`thm:metrotower`), lines 568–581. If `L(N)` lies in
the saturation of `A` modulo `p`, its reduction has rank at most the rank of
`A`. One can use the canonical quotient `modPReduction` or reduce in coordinates. -/
theorem reductionSpan_finrank_le_of_saturation (L : M →ₗ[ℤ_[p]] R)
    (π : R →ₛₗ[PadicInt.toZMod] W) (N : Submodule ℤ_[p] M) (A : Submodule ℤ_[p] R)
    (h : ∀ x ∈ N, L x ∈ powerSaturation (p : ℤ_[p]) A ⊔
      (p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] R)) :
    finrank (ZMod p) (reductionSpan (π.comp L) N) ≤ finrank ℤ_[p] A := by
  let B := powerSaturation (p : ℤ_[p]) A
  have hle : reductionSpan (π.comp L) N ≤ reductionSpan π B := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, z, hz, heq⟩ := Submodule.mem_sup.mp (h x hx)
    obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
    change π (L x) ∈ _
    rw [← heq, map_add, map_smulₛₗ, map_natCast, ZMod.natCast_self, zero_smul, add_zero]
    exact Submodule.subset_span ⟨y, hy, rfl⟩
  have : Module.Finite (ZMod p) (reductionSpan π B) := finite_reductionSpan π B
  exact (Submodule.finrank_mono hle).trans ((reductionSpan_finrank_le π B).trans_eq
    (powerSaturation_finrank (show (p : ℤ_[p]) ≠ 0 by
      exact_mod_cast (Fact.out : p.Prime).ne_zero) A))

/-- The rank subtraction in the proof of draft Theorem 5.1. The loss of rank
on a saturated submodule is bounded by the defect whenever its codimension is. -/
theorem sub_le_defect_of_reductionSpan (g : M →ₛₗ[PadicInt.toZMod] W)
    (N : Submodule ℤ_[p] M) [Module.IsTorsionFree ℤ_[p] (M ⧸ N)] {δ l u : ℝ}
    (hδ : (finrank ℤ_[p] (M ⧸ N) : ℝ) ≤ δ)
    (hl : l ≤ (finrank (ZMod p) (reductionSpan g ⊤) : ℝ))
    (hu : (finrank (ZMod p) (reductionSpan g N) : ℝ) ≤ u) : l - u ≤ δ := by
  rw [sub_le_iff_le_add, add_comm]
  refine hl.trans (le_trans ?_ (add_le_add hu hδ))
  exact_mod_cast reductionSpan_finrank_le_add_quotient g N

/-- The numerical lower bound for `δ` in Theorem 5.1 from the integral
containment before division by `p^s`, with `s = h₀ + f` in the draft. -/
theorem defect_lower_bound_of_smul_mem (L : M →ₗ[ℤ_[p]] R)
    (π : R →ₛₗ[PadicInt.toZMod] W) (N : Submodule ℤ_[p] M)
    [Module.IsTorsionFree ℤ_[p] (M ⧸ N)] (A : Submodule ℤ_[p] R)
    {b c f n s : ℕ} {c₀ C δ : ℝ}
    (hδ : (finrank ℤ_[p] (M ⧸ N) : ℝ) ≤ δ)
    (hl : c₀ * (p : ℝ) ^ (c * b + f * n) ≤
      (finrank (ZMod p) (reductionSpan (π.comp L) ⊤) : ℝ))
    (hA : (finrank ℤ_[p] A : ℝ) ≤ C * (1 + n : ℝ) * (p : ℝ) ^ ((f - 1) * n))
    (h : ∀ x ∈ N, (p : ℤ_[p]) ^ s • L x ∈ A ⊔
      (p : ℤ_[p]) ^ (s + 1) • (⊤ : Submodule ℤ_[p] R)) :
    c₀ * (p : ℝ) ^ (c * b + f * n) - C * (1 + n : ℝ) * (p : ℝ) ^ ((f - 1) * n) ≤ δ := by
  refine sub_le_defect_of_reductionSpan (π.comp L) N hδ hl (le_trans ?_ hA)
  exact Nat.cast_le.mpr <| reductionSpan_finrank_le_of_saturation L π N A fun x hx ↦
    mem_powerSaturation_add_of_smul_mem _ _ (h x hx)

end SectionConjecture.PartI

namespace SectionConjecture.PartI

open Filter
open scoped Topology

/-- The counting estimate at the end of draft §5 gives divergence after normalization.
Writing the error as a quotient allows any natural growth exponent `f`. -/
theorem tendsto_defect_div_pow_atTop_of_div_error {p c f : ℕ} (hp : 1 < p) (hc : 1 ≤ c)
    {δ : ℕ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (h : ∀ᶠ b : ℕ in atTop, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      c₀ * (p : ℝ) ^ (c * b + f * n) -
        C * (1 + n : ℝ) * (p : ℝ) ^ (f * n) / (p : ℝ) ^ n ≤ δ n) :
    Tendsto (fun n ↦ δ n / (p : ℝ) ^ (f * n)) atTop atTop := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp
  have hgrowth : Tendsto (fun b : ℕ ↦ c₀ * (p : ℝ) ^ (c * b)) atTop atTop := by
    simp_rw [pow_mul]
    exact (tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ hp' (Nat.ne_of_gt hc))).const_mul_atTop hc₀
  refine tendsto_atTop.2 fun r ↦ ?_
  obtain ⟨b, ⟨C, hC⟩, hb⟩ := (h.and (hgrowth.eventually_ge_atTop (r + 1))).exists
  have hsmall : Tendsto (fun n : ℕ ↦ C * (1 + n : ℝ) / (p : ℝ) ^ n) atTop (𝓝 0) := by
    have hsum := (tendsto_pow_const_div_const_pow_of_one_lt 0 hp').add
      (tendsto_pow_const_div_const_pow_of_one_lt 1 hp')
    simpa only [zero_add, mul_zero, pow_zero, pow_one, ← add_div, ← mul_div_assoc]
      using hsum.const_mul C
  filter_upwards [hC, hsmall.eventually_lt_const zero_lt_one] with n hn herror
  have hpn := pow_pos (zero_lt_one.trans hp') (f * n)
  apply (le_div_iff₀ hpn).2
  calc
    r * (p : ℝ) ^ (f * n) ≤
        (c₀ * (p : ℝ) ^ (c * b) - C * (1 + n : ℝ) / (p : ℝ) ^ n) *
          (p : ℝ) ^ (f * n) :=
      mul_le_mul_of_nonneg_right
        (le_sub_iff_add_le.mpr ((add_le_add le_rfl herror.le).trans hb)) hpn.le
    _ = c₀ * (p : ℝ) ^ (c * b + f * n) -
        C * (1 + n : ℝ) * (p : ℝ) ^ (f * n) / (p : ℝ) ^ n := by
      rw [sub_mul, mul_assoc, ← pow_add, div_mul_eq_mul_div₀]
    _ ≤ δ n := hn

/-- In the final estimate of draft §5, first fix a sufficiently large `b`, then let
`n` grow. The eventual threshold and the error constant for `n` may depend on `b`. -/
theorem tendsto_defect_div_pow_atTop {p c f : ℕ} (hp : 1 < p) (hc : 1 ≤ c) (hf : 1 ≤ f)
    {δ : ℕ → ℝ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (h : ∀ᶠ b : ℕ in atTop, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      c₀ * (p : ℝ) ^ (c * b + f * n) - C * (1 + n : ℝ) * (p : ℝ) ^ ((f - 1) * n) ≤ δ n) :
    Tendsto (fun n ↦ δ n / (p : ℝ) ^ (f * n)) atTop atTop := by
  refine tendsto_defect_div_pow_atTop_of_div_error hp hc hc₀ ?_
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (zero_lt_one.trans hp)
  filter_upwards [h] with b hb
  obtain ⟨C, hC⟩ := hb
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  have hfn : f * n = (f - 1) * n + n := by
    calc
      f * n = (f - 1 + 1) * n := by rw [Nat.sub_add_cancel hf]
      _ = (f - 1) * n + n := by rw [Nat.add_mul, Nat.one_mul]
  have hpow : (p : ℝ) ^ (f * n) / (p : ℝ) ^ n = (p : ℝ) ^ ((f - 1) * n) := by
    rw [hfn, pow_add, mul_div_cancel_right₀ _ (pow_pos hp' n).ne']
  rwa [mul_div_assoc, hpow]

end SectionConjecture.PartI
