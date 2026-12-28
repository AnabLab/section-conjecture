import SectionConjecture.Phase2.NodeAnnulusOrder
import SectionConjecture.Standard.CyclicNorm

/-!
# Removing zeros and poles from a node annulus

In the descent in §5, `prop:arbitrary-roots`, of *The p-adic section conjecture*
(6 October 2026), a horizontal point on the chosen branch is determined by its
base coordinate. Thus a power of `t - β` corrects its order without affecting
any other point of that branch.
-/

set_option autoImplicit false

namespace SectionConjecture.Phase2

open scoped IntermediateField

open IsLocalRing in
/-- The horizontal coordinates of the cyclic cover satisfy its defining
Kummer equation after taking residues. This is the equation of the cover in
§5 (`prop:arbitrary-roots`, lines 75–85) of *The p-adic section conjecture*. -/
theorem branch_residue_equation {K L : Type} [Field K] [Field L] [Algebra K L]
    [CharZero K] [CharZero L] {α β ζ : K} {t z : L} {ℓ : ℕ}
    (hz : z ^ ℓ = t * (t - 1) / (t - algebraMap K L α)) (ht : Transcendental K t)
    (hβα : β ≠ α) {V : ValuationSubring L} (hc : ∀ c : K, algebraMap K L c ∈ V)
    (hb : V.valuation (t - algebraMap K L β) < 1)
    (hzv : V.valuation (z - algebraMap K L ζ) < 1) :
    ζ ^ ℓ = β * (β - 1) / (β - α) := by
  let j : K →+* V := (algebraMap K L).codRestrict V.toSubring hc
  have htV : t ∈ V := by
    simpa only [sub_add_cancel] using
      add_mem ((V.valuation_le_one_iff _).mp hb.le) (hc β)
  have hzV : z ∈ V := by
    simpa only [sub_add_cancel] using
      add_mem ((V.valuation_le_one_iff _).mp hzv.le) (hc ζ)
  let T : V := ⟨t, htV⟩
  let Z : V := ⟨z, hzV⟩
  have hden : t - algebraMap K L α ≠ 0 :=
    fun h => ht (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap α)
  have hcross : Z ^ ℓ * (T - j α) = T * (T - 1) :=
    Subtype.ext ((eq_div_iff hden).mp hz)
  have hT : residue V T = residue V (j β) :=
    (Standard.CyclicNorm.sub_mem_nonunits_iff V htV (hc β)).mp (V.mem_nonunits_iff.mpr hb)
  have hZ : residue V Z = residue V (j ζ) :=
    (Standard.CyclicNorm.sub_mem_nonunits_iff V hzV (hc ζ)).mp (V.mem_nonunits_iff.mpr hzv)
  have hres := congrArg (residue V) hcross
  simp only [map_mul, map_pow, map_sub, map_one, hT, hZ] at hres
  apply (eq_div_iff (sub_ne_zero.mpr hβα)).mpr
  apply ((residue V).comp j).injective
  simpa only [map_mul, map_pow, map_sub, map_one, RingHom.comp_apply] using hres

/-- The branch labeled by a root of minus one contains at most one root of
any specified value. This is the unit-residue branch separation in §5
(`prop:arbitrary-roots`, lines 96–116) of *The p-adic section conjecture*. -/
theorem branch_root_unique {K L : Type} [Field K] [Field L] [Algebra K L]
    [CharZero K] [CharZero L] {η ζ ξ : K} {W : ValuationSubring L} {ℓ : ℕ}
    (hℓ : 0 < ℓ) (hW : W.valuation (ℓ : L) = 1) (hη : η ^ ℓ = -1)
    (hζ : W.valuation (algebraMap K L ζ - algebraMap K L η) < 1)
    (hξ : W.valuation (algebraMap K L ξ - algebraMap K L η) < 1)
    (heq : ζ ^ ℓ = ξ ^ ℓ) : ζ = ξ := by
  let a := algebraMap K L
  have hηW : W.valuation (a η) = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le hℓ.ne').mp
    rw [← map_pow, ← map_pow, hη, map_neg, W.valuation.map_neg, map_one, map_one]
  have hξW : W.valuation (a ξ) = 1 :=
    Standard.CyclicNorm.valuation_eq_one_of_sub_mem W (W.mem_nonunits_iff.mpr hξ) hηW
  have hξ0 : a ξ ≠ 0 := by
    intro h
    rw [h, map_zero] at hξW
    exact zero_ne_one hξW
  have hpow : (a ζ / a ξ) ^ ℓ = 1 := by
    rw [div_pow]
    apply (div_eq_one_iff_eq (pow_ne_zero _ hξ0)).mpr
    rw [← map_pow, ← map_pow, heq]
  have hnear : W.valuation (a ζ - a ξ) < 1 := by
    rw [show a ζ - a ξ = (a ζ - a η) - (a ξ - a η) by ring]
    exact (W.valuation.map_sub _ _).trans_lt (max_lt hζ hξ)
  have hu : a ζ / a ξ - 1 ∈ W.nonunits := by
    rw [W.mem_nonunits_iff, div_sub_one hξ0, map_div₀, hξW, div_one]
    exact hnear
  exact a.injective ((div_eq_one_iff_eq hξ0).mp
    (Standard.CyclicNorm.eq_one_of_pow_eq_one W hW hpow hu))

variable {K L : Type} [Field K] [Field L] [Algebra K L]

namespace NodeAnnulus

/-- A horizontal point over `β` on the annulus labelled by `η`, in §5 of
*The p-adic section conjecture* (`prop:arbitrary-roots`). The valuation `V`
is trivial on constants. The final three inequalities are tests at `W`. -/
structure OnBranch (W : ValuationSubring L) (t z : L) (α η β ζ : K)
    (V : ValuationSubring L) : Prop where
  rank : IsCoatom V
  constants : ∀ c : K, algebraMap K L c ∈ V
  base : V.valuation (t - algebraMap K L β) < 1
  sheet : V.valuation (z - algebraMap K L ζ) < 1
  inner : W.valuation (algebraMap K L α) < W.valuation (algebraMap K L β)
  outer : W.valuation (algebraMap K L β) < 1
  near : W.valuation (algebraMap K L ζ - algebraMap K L η) < 1

variable {W V : ValuationSubring L} {t z : L} {α η β ζ : K} {ℓ : ℕ}

namespace OnBranch

variable (h : OnBranch W t z α η β ζ V)

include h

private theorem base_ne : β ≠ 0 := by
  rintro rfl
  have hh := h.inner
  rw [map_zero, map_zero] at hh
  exact hh.not_ge zero_le

/-- The parameter is a horizontal unit over every nonzero point of the annulus. -/
theorem t_unit : V.valuation t = 1 := by
  have hβ := valuation_const_of_mem h.constants h.base_ne
  exact (V.valuation.map_eq_of_sub_lt (hβ.symm ▸ h.base)).trans hβ

private theorem other_unit {b : K} (hb : b ≠ β) : V.valuation (t - algebraMap K L b) = 1 := by
  have hd : β - b ≠ 0 := sub_ne_zero.mpr hb.symm
  have hval := valuation_const_of_mem h.constants hd
  refine (V.valuation.map_eq_of_sub_lt ?_).trans hval
  rw [hval, map_sub (algebraMap K L), sub_sub_sub_cancel_right]
  exact h.base

end OnBranch

variable [CharZero K] [CharZero L]

private theorem OnBranch.unique {ξ : K} {V' : ValuationSubring L}
    (D : IsCyclicCover W t z α η ℓ) (h : OnBranch W t z α η β ζ V)
    (h' : OnBranch W t z α η β ξ V') : ζ = ξ := by
  have hh : β ≠ α := fun e ↦ h.inner.ne (by rw [e])
  exact branch_root_unique D.prime.pos D.valuation_prime D.root h.near h'.near
    ((branch_residue_equation D.pow_eq D.transcendental hh h.constants h.base h.sheet).trans
      (branch_residue_equation D.pow_eq D.transcendental hh h'.constants h'.base h'.sheet).symm)

omit [CharZero K] [CharZero L] in
private theorem OnBranch.sheet_ne (D : IsCyclicCover W t z α η ℓ)
    (h : OnBranch W t z α η β ζ V) : ζ ≠ 0 := by
  have hη := D.valuation_root W D.root
  have hn := h.near
  rintro rfl
  rw [map_zero, zero_sub, W.valuation.map_neg, hη] at hn
  exact lt_irrefl _ hn

private theorem exists_branch_factor (D : IsCyclicCover W t z α η ℓ)
    {m : ℕ} {g : L} (hgm : g ∈ K⟮t⟯⟮z⟯) (hg : g ≠ 0)
    (hdiv : ∀ V : ValuationSubring L, IsCoatom V → (∀ c : K, algebraMap K L c ∈ V) →
      ∃ b ∈ K⟮t⟯⟮z⟯, V.valuation g = V.valuation b ^ m) (b : K) :
    ∃ a ∈ K⟮t⟯⟮z⟯, a ≠ 0 ∧
      (∀ ζ V, OnBranch W t z α η b ζ V → V.valuation g = V.valuation a ^ m) ∧
      ∀ β ζ V, OnBranch W t z α η β ζ V → b ≠ β → V.valuation a = 1 := by
  by_cases he : ∃ ξ V, OnBranch W t z α η b ξ V
  · obtain ⟨ξ, V, h⟩ := he
    obtain ⟨x, hx, hxv⟩ := hdiv V h.rank h.constants
    by_cases hm : m = 0
    · refine ⟨1, one_mem _, one_ne_zero, fun ζ V' h' ↦ ?_, fun _ _ _ _ _ ↦ map_one _⟩
      obtain ⟨x', _, hx'⟩ := hdiv V' h'.rank h'.constants
      simpa only [hm, pow_zero] using hx'
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_pow hm] at hxv
      exact ((_root_.map_ne_zero _).mpr hg) hxv
    have hz : z ^ ℓ ∈ K⟮t⟯ := by
      rw [D.pow_eq]
      have ht := IntermediateField.mem_adjoin_simple_self K t
      exact div_mem (mul_mem ht (sub_mem ht (one_mem _)))
        (sub_mem ht (IntermediateField.algebraMap_mem _ _))
    obtain ⟨n, hn⟩ := exists_branch_order (β := b) D.prime.pos (h.sheet_ne D)
      D.transcendental hz hx hx0
    have hf : t - algebraMap K L b ∈ K⟮t⟯⟮z⟯ :=
      IntermediateField.algebraMap_mem _ (⟨_, sub_mem
        (IntermediateField.mem_adjoin_simple_self K t)
        (IntermediateField.algebraMap_mem _ b)⟩ : K⟮t⟯)
    refine ⟨_, zpow_mem hf n, zpow_ne_zero _ (D.t_ne b), ?_, ?_⟩
    · intro ζ V' h'
      have hξ := h.unique D h'
      subst ζ
      rw [map_zpow₀, ← hn V' h'.rank h'.constants h'.base h'.sheet]
      obtain ⟨l, hl⟩ := exists_branch_order (β := b) D.prime.pos (h.sheet_ne D)
        D.transcendental hz hgm hg
      rw [hl V h.rank h.constants h.base h.sheet, hn V h.rank h.constants h.base h.sheet,
        ← zpow_natCast, ← zpow_mul] at hxv
      have hpos := V.valuation.pos_iff.mpr (D.t_ne b)
      have heq : l = n * (m : ℤ) := (zpow_right_strictAnti₀ hpos h.base).injective hxv
      rw [hl V' h'.rank h'.constants h'.base h'.sheet, hn V' h'.rank h'.constants h'.base h'.sheet,
        heq, zpow_mul, zpow_natCast]
    · intro β ζ V' h' hne
      rw [map_zpow₀, h'.other_unit hne, one_zpow]
  · exact ⟨1, one_mem _, one_ne_zero, fun ζ V' h' ↦ (he ⟨ζ, V', h'⟩).elim,
      fun _ _ _ _ _ ↦ map_one _⟩

/-- Clear all zeros and poles on one node annulus by a product of powers of
linear factors in the parameter. In §5 of *The p-adic section conjecture* this is
the divisor correction after descent of the division root. A single factor at
each exceptional base point works because the projection has just one point
on this branch over that coordinate. -/
theorem exists_branch_correction [Algebra.IsAlgebraic K⟮t⟯ L]
    (D : IsCyclicCover W t z α η ℓ)
    {m : ℕ} {g : L} (hgm : g ∈ K⟮t⟯⟮z⟯) (hg : g ≠ 0)
    (hdiv : ∀ V : ValuationSubring L, IsCoatom V → (∀ c : K, algebraMap K L c ∈ V) →
      ∃ b ∈ K⟮t⟯⟮z⟯, V.valuation g = V.valuation b ^ m) :
    ∃ a ∈ K⟮t⟯⟮z⟯, a ≠ 0 ∧
      ∀ β ζ V, OnBranch W t z α η β ζ V → V.valuation g = V.valuation a ^ m := by
  classical
  obtain ⟨S, hS⟩ := exists_finite_bad_fibres (t := t) (K := K)
    (Algebra.IsAlgebraic.isAlgebraic g) hg
  choose f hf h0 hsame hother using exists_branch_factor D hgm hg hdiv
  refine ⟨∏ b ∈ S, f b, prod_mem fun b _ ↦ hf b, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun b _ ↦ h0 b
  · intro β ζ V hV
    rw [map_prod]
    by_cases h : β ∈ S
    · rw [Finset.prod_eq_single_of_mem β h fun b _ hne ↦ hother b _ _ _ hV hne]
      exact hsame β ζ V hV
    · rw [Finset.prod_eq_one (fun b hb ↦ hother b _ _ _ hV (ne_of_mem_of_not_mem hb h)),
        one_pow]
      exact hS β h V hV.constants hV.base

end NodeAnnulus

end SectionConjecture.Phase2
