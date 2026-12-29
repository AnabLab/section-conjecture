import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.BaseChangeTower
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.InvariantMap

/-!
# Local invariants on a given field model

An isomorphism from L to a nonarchimedean local field V gives an injective
invariant on the Brauer group of L. No topology on L has to be chosen.
-/

noncomputable section

namespace SectionConjecture.Standard

open TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory

variable (L V : Type) [Field L] [Field V]

/-- Base change to the same field acts as the identity on Brauer classes. -/
theorem brBaseChange_self (x : Br L) : brBaseChange L L x = x := by
  let τ := AlgHom.id L (SeparableClosure L)
  have h (g : AbsoluteGaloisGroup L) : absoluteGaloisGroupMap τ g = g :=
    (absoluteGaloisGroupMap_eq_iff τ).mpr (fun _ ↦ rfl)
  rw [brBaseChange_apply L L τ, ← AddEquiv.eq_symm_apply]
  generalize (unitsRepH2Equiv L).symm x = y
  induction y using QuotientAddGroup.induction_on with
  | _ z =>
    refine congrArg _ (Subtype.ext (funext fun ⟨g, g'⟩ ↦ ?_))
    simp only [cocyclesMap2_apply, h]
    rfl

variable {L V}

/-- A retraction of the field extension makes base change on Brauer groups injective. -/
theorem injective_brBaseChange [Algebra L V] (r : V →ₐ[L] L) :
    Function.Injective (brBaseChange L V) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  exact (brBaseChange_self L x).symm.trans (brBaseChange_eq_zero_of_algHom r hx)

variable [ValuativeRel V] [TopologicalSpace V] [IsNonarchimedeanLocalField V]

/-- The invariant on the given model of the completion. -/
def completionInvariant (e : L ≃+* V) : Br L →+ AddCircle (1 : ℚ) :=
  letI := e.toRingHom.toAlgebra
  (invMap V).toAddMonoidHom.comp (brBaseChange L V)

/-- The invariant transported to L is injective. -/
theorem completionInvariant_injective (e : L ≃+* V) :
    Function.Injective (completionInvariant e) := by
  let := e.toRingHom.toAlgebra
  let r : V →ₐ[L] L := { e.symm.toRingHom with commutes' := e.symm_apply_apply }
  exact (invMap V).injective.comp (injective_brBaseChange r)

end SectionConjecture.Standard
