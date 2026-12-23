import SectionConjecture.Curves.Places
import SectionConjecture.PartI.Separate
import SectionConjecture.Ported.WeilCurves.Hurwitz.Tame

/-!
# Riemann–Hurwitz for curve function fields

The Riemann–Hurwitz formula of `WeilCurves` (ported in `SectionConjecture/Ported/WeilCurves/`,
`WeilCurves.FunctionField.riemannHurwitz`), transported to the language of
`SectionConjecture/Curves/Places.lean`: places as normalized valuations `Place K F`, their
degrees `Place.degree`, and the genus `genus K F` defined by Riemann's formula.

Let `F'/F` be a finite extension of function fields of curves over a field `K` of
characteristic zero, both with full constant field `K` (`IsCurveFunctionField`). Then
`2 g(F') - 2 = [F' : F] (2 g(F) - 2) + R` with `R ≥ 0` the degree of the ramification divisor
(`exists_two_mul_genus_sub_two_eq`). Consequences:

* `genus_le_genus`: `g(F) ≤ g(F')`. In particular a finite cover of a curve of genus at least
  two again has genus at least two (`two_le_genus_of_finite`), as used in draft Cor 9.4
  (`cor:full`): "The genus is at least two by Hurwitz."
* `finrank_eq_one_of_genus_le`: if `2 ≤ g(F')` and `g(F') ≤ g(F)`, then `F' = F`, the
  Riemann–Hurwitz step of draft Lemma 7.1 (`lem:separate`).

## The dictionary

* `isFunctionField`: a curve function field is a function field in the sense of `WeilCurves`.
* `Place.toWC`, `Place.ofWC`, `Place.equivWC`: places of `F/K` correspond to the valuation
  subrings of `WeilCurves`, compatibly with the valuations (`Place.ord_toWC`) and the degrees
  (`Place.deg_toWC`). The key point is that a normalized discrete valuation is determined by its
  valuation ring (`ord_eq_of_nonneg_iff`).
* `genus_eq`: the two genera agree.
-/

noncomputable section

open Module

namespace SectionConjecture

/-! ### Normalized valuations are determined by their valuation rings -/

section OrdUnique

variable {F : Type*} [Field F]

/-- A map `F → ℤ` that is additive on nonzero elements, as a homomorphism on units. -/
private def unitsHom (f : F → ℤ) (hf : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y) :
    Fˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (f u)
  map_one' := by
    have h := hf (one_ne_zero (α := F)) one_ne_zero
    rw [mul_one] at h
    simp only [Units.val_one, ofAdd_eq_one]
    omega
  map_mul' u v := by
    simp only [Units.val_mul, hf u.ne_zero v.ne_zero, ofAdd_add]

/-- Two normalized valuations (maps `F → ℤ`, additive on nonzero elements and taking the
value `1`) with the same nonnegativity set agree on nonzero elements. -/
theorem ord_eq_of_nonneg_iff {f g : F → ℤ}
    (hf : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y)
    (hg : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → g (x * y) = g x + g y)
    {a b : F} (ha : a ≠ 0) (hfa : f a = 1) (hb : b ≠ 0) (hgb : g b = 1)
    (h : ∀ x : F, x ≠ 0 → (0 ≤ f x ↔ 0 ≤ g x)) {x : F} (hx : x ≠ 0) : f x = g x := by
  set φ := unitsHom f hf
  set ψ := unitsHom g hg
  have hφ (u : Fˣ) : Multiplicative.toAdd (φ u) = f u := rfl
  have hψ (u : Fˣ) : Multiplicative.toAdd (ψ u) = g u := rfl
  have h' (u : Fˣ) : 0 ≤ Multiplicative.toAdd (φ u) ↔ 0 ≤ Multiplicative.toAdd (ψ u) :=
    h u u.ne_zero
  -- `φ u = 0 ↔ ψ u = 0`
  have hzero (u : Fˣ) : Multiplicative.toAdd (φ u) = 0 → Multiplicative.toAdd (ψ u) = 0 := by
    intro hu
    have h1 := (h' u).mp hu.ge
    have h2 := (h' u⁻¹).mp (by rw [map_inv, toAdd_inv, hu, neg_zero])
    rw [map_inv, toAdd_inv] at h2
    omega
  have hzero' (u : Fˣ) : Multiplicative.toAdd (ψ u) = 0 → Multiplicative.toAdd (φ u) = 0 := by
    intro hu
    have h1 := (h' u).mpr hu.ge
    have h2 := (h' u⁻¹).mpr (by rw [map_inv, toAdd_inv, hu, neg_zero])
    rw [map_inv, toAdd_inv] at h2
    omega
  -- `ψ = (ψ α) • φ` and `φ = (φ β) • ψ`
  set α := Units.mk0 a ha
  set β := Units.mk0 b hb
  have hα : Multiplicative.toAdd (φ α) = 1 := hfa
  have hβ : Multiplicative.toAdd (ψ β) = 1 := hgb
  have key1 (u : Fˣ) :
      Multiplicative.toAdd (ψ u) = Multiplicative.toAdd (φ u) * Multiplicative.toAdd (ψ α) := by
    have := hzero (u * α ^ (-Multiplicative.toAdd (φ u)))
      (by rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, smul_eq_mul, hα]; ring)
    rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, smul_eq_mul] at this
    linarith
  have key2 (u : Fˣ) :
      Multiplicative.toAdd (φ u) = Multiplicative.toAdd (ψ u) * Multiplicative.toAdd (φ β) := by
    have := hzero' (u * β ^ (-Multiplicative.toAdd (ψ u)))
      (by rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, smul_eq_mul, hβ]; ring)
    rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, smul_eq_mul] at this
    linarith
  have hc : Multiplicative.toAdd (ψ α) = 1 := by
    have h1 := key2 α
    rw [key1 α, hα] at h1
    have hnn : 0 ≤ Multiplicative.toAdd (ψ α) := (h' α).mp (by rw [hα]; norm_num)
    have : Multiplicative.toAdd (ψ α) * Multiplicative.toAdd (φ β) = 1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one this with h | h <;> omega
  have := key1 (Units.mk0 x hx)
  rw [hc, mul_one] at this
  exact this.symm

end OrdUnique

variable {K F : Type} [Field K] [Field F] [Algebra K F]

namespace Place

/-! ### Basic properties of `ord` -/

variable (P : Place K F)

theorem ord_one : P.ord 1 = 0 := by
  have h := P.ord_mul (one_ne_zero (α := F)) one_ne_zero
  rw [mul_one] at h
  omega

theorem ord_inv {x : F} (hx : x ≠ 0) : P.ord x⁻¹ = -P.ord x := by
  have h := P.ord_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, ord_one] at h
  omega

theorem ord_neg (x : F) : P.ord (-x) = P.ord x := by
  have h1 : P.ord (-1) = 0 := by
    have h := P.ord_mul (neg_ne_zero.mpr (one_ne_zero (α := F)))
      (neg_ne_zero.mpr (one_ne_zero (α := F)))
    rw [neg_mul_neg, mul_one, ord_one] at h
    omega
  rcases eq_or_ne x 0 with rfl | hx
  · rw [neg_zero]
  rw [neg_eq_neg_one_mul, P.ord_mul (neg_ne_zero.mpr one_ne_zero) hx, h1, zero_add]

theorem exists_ord_one_ne_zero : ∃ z : F, z ≠ 0 ∧ P.ord z = 1 := by
  obtain ⟨z, hz⟩ := P.exists_ord_one
  refine ⟨z, ?_, hz⟩
  rintro rfl
  rw [P.ord_zero] at hz
  exact zero_ne_one hz

/-! ### Places as valuation subrings -/

/-- The valuation subring `O_P = {x | x = 0 ∨ ord_P x ≥ 0}` of a place. -/
def valuationSubring : ValuationSubring F where
  carrier := {x | x = 0 ∨ 0 ≤ P.ord x}
  zero_mem' := .inl rfl
  one_mem' := .inr (by rw [ord_one])
  add_mem' := by
    intro x y hx hy
    by_cases h : x + y = 0
    · exact .inl h
    refine .inr ?_
    rcases hx with rfl | hx
    · simpa using hy.resolve_left (by simpa using h)
    rcases hy with rfl | hy
    · simpa using hx
    exact (le_min hx hy).trans (P.min_ord_le h)
  mul_mem' := by
    intro x y hx hy
    rcases hx with rfl | hx
    · exact .inl (zero_mul _)
    rcases hy with rfl | hy
    · exact .inl (mul_zero _)
    by_cases hx0 : x = 0
    · exact .inl (by rw [hx0, zero_mul])
    by_cases hy0 : y = 0
    · exact .inl (by rw [hy0, mul_zero])
    exact .inr (by rw [P.ord_mul hx0 hy0]; omega)
  neg_mem' := by
    intro x hx
    rcases hx with rfl | hx
    · exact .inl neg_zero
    exact .inr (by rw [ord_neg]; exact hx)
  mem_or_inv_mem' := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · exact .inl (.inl rfl)
    rcases le_total 0 (P.ord x) with h | h
    · exact .inl (.inr h)
    · exact .inr (.inr (by rw [P.ord_inv hx]; omega))

theorem mem_valuationSubring {x : F} : x ∈ P.valuationSubring ↔ x = 0 ∨ 0 ≤ P.ord x :=
  Iff.rfl

/-- The place of `WeilCurves` attached to a place. -/
def toWC : WeilCurves.FunctionField.Place K F :=
  ⟨P.valuationSubring, by
    obtain ⟨z, hz0, hz⟩ := P.exists_ord_one_ne_zero
    intro htop
    have : z⁻¹ ∈ P.valuationSubring := htop ▸ trivial
    rcases this with h | h
    · exact inv_ne_zero hz0 h
    · rw [P.ord_inv hz0, hz] at h
      omega,
    fun c ↦ .inr (by rw [P.ord_algebraMap])⟩

theorem toWC_val : (P.toWC).1 = P.valuationSubring := rfl

variable [PerfectField K] [WeilCurves.FunctionField.IsFunctionField K F]

/-- The valuation of `WeilCurves` at `P.toWC` is `P.ord`. -/
@[simp]
theorem ord_toWC (x : F) : (P.toWC).ord x = P.ord x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [WeilCurves.FunctionField.Place.ord_zero, P.ord_zero]
  obtain ⟨a, ha⟩ := (P.toWC).exists_ord_eq_one
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [WeilCurves.FunctionField.Place.ord_zero] at ha
    exact zero_ne_one ha
  obtain ⟨b, hb0, hb⟩ := P.exists_ord_one_ne_zero
  refine ord_eq_of_nonneg_iff (fun hx hy ↦ (P.toWC).ord_mul hx hy) P.ord_mul ha0 ha hb0 hb
    (fun y hy ↦ ?_) hx
  have h1 := (P.toWC).mem_iff_ord_nonneg (f := y)
  have h2 : y ∈ (P.toWC).1 ↔ y = 0 ∨ 0 ≤ P.ord y := Iff.rfl
  rw [h2, or_iff_right hy, or_iff_right hy] at h1
  exact h1.symm

end Place

end SectionConjecture
