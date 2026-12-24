import SectionConjecture.Curves.BranchPlaces
import SectionConjecture.Phase2.HorizontalInertia

/-!
# Finiteness of the places below the branch locus

For §3 of *The p-adic section conjecture* we choose parameters at
closed points before extending the constants. Each such parameter
works at all geometric points above its place.
-/

namespace SectionConjecture.Phase2

open _root_.ValuationSubring Filter

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- A base place below the branch locus in §3 (`prop:patching`) of
*The p-adic section conjecture*. Some prolongation has inertia moving an element of `E`. -/
def RamifiesOver (E : IntermediateField K₀ (Ω F)) (P : Place k F) : Prop :=
  ∃ V : ValuationSubring (Ω F), LiesOver k F V P ∧
    ∃ τ ∈ inertiaSubgroup F V, ∃ x ∈ E, (τ : Gal(Ω F / F)) x ≠ x

/-- A parameter of order one, as used in §3 (`lem:local-normal-form`) of
*The p-adic section conjecture*, remains nonconstant over the algebraic constants. -/
theorem algebraMap_notMem_Kbar_of_ord_eq_one (hF : IsCurveFunctionField k F)
    {P : Place k F} {t : F} (ht : P.ord t = 1) : algebraMap F (Ω F) t ∉ Kbar k F := by
  intro h
  obtain ⟨a, rfl⟩ := hF.algClosed t
    ((isAlgebraic_algebraMap_iff (algebraMap F (Ω F)).injective).mp
      (mem_algebraicClosure_iff.mp h))
  rw [P.ord_algebraMap] at ht
  exact zero_ne_one ht

private theorem eventually_mem_of_liesOver [CharZero k] (hF : IsCurveFunctionField k F)
    (x : Ω F) : ∀ᶠ P : Place k F in cofinite, ∀ V : ValuationSubring (Ω F),
      LiesOver k F V P → x ∈ V :=
  SectionConjecture.eventually_mem_of_liesOver hF x

private theorem eventually_inertia_fixes [CharZero k] (hF : IsCurveFunctionField k F)
    (x : Ω F) : ∀ᶠ P : Place k F in cofinite, ∀ V : ValuationSubring (Ω F),
      LiesOver k F V P → ∀ τ ∈ inertiaSubgroup F V, (τ : Gal(Ω F / F)) x = x :=
  SectionConjecture.eventually_inertia_fixes hF x

/-- Only finitely many base places lie below the branch points used in §3
(`prop:patching`) and §4 (`prop:first-stage`) of *The p-adic section conjecture*.
It suffices to control inertia on a finite set of generators over the geometric base. -/
theorem finite_ramifiesOver [CharZero k] (hF : IsCurveFunctionField k F)
    (E : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ E] :
    {P : Place k F | RamifiesOver E P}.Finite := by
  obtain ⟨S, hS⟩ : E.FG := IntermediateField.essFiniteType_iff.mp inferInstance
  have hfix : ∀ᶠ P : Place k F in cofinite, ∀ x ∈ S, ∀ V : ValuationSubring (Ω F),
      LiesOver k F V P → ∀ τ ∈ inertiaSubgroup F V, (τ : Gal(Ω F / F)) x = x :=
    S.eventually_all.mpr fun x _ ↦ eventually_inertia_fixes hF x
  refine (eventually_cofinite.mp hfix).subset ?_
  rintro P ⟨V, hV, τ, hτ, x, hx, hne⟩ hP
  have hr := res_eq_one_of_mem_inertiaSubgroup hV τ hτ
  let D : IntermediateField K₀ (Ω F) :=
    (τ.val.toRingHom.eqLocusField (RingHom.id _)).toIntermediateField
      fun a ↦ apply_eq_of_mem_geometricBase hr a.property
  have hle : E ≤ D := by
    rw [← hS]
    exact IntermediateField.adjoin_le_iff.mpr fun y hy ↦ hP y hy V hV τ hτ
  exact hne (hle hx)

end SectionConjecture.Phase2
