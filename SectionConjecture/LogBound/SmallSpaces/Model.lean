import SectionConjecture.LogBound.SmallSpaces.Lattice

/-!
# The receiving component as a small CAT(0) space

Sections 15–16. Compare in the universe of sample spaces while
keeping the whole CAT(0) component. Every permutation or gate on
the original register thus acts on the comparison space.
-/

namespace SectionConjecture.LogBound.SmallSpaces

noncomputable section
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry
open OAI.Analysis Schanuel.ShiftedLattice
open Matrix Filter
open scoped Classical ValuedScan

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
    {d : Bulk ι} {Y : Frame ι} [ValuedLatticeLaws]

/-- A single change of universe for all the references and gates. -/
theorem model (W : ValuedEnvironment ι) (R : Reg ι) :
    ∃ (X : Type) (_ : MetricSpace X),
      CAT.Space X ∧ Nonempty (ValuedOriginComponent W R ≃ᵢ X) := by
  have := component W R
  let e := equivShrink.{0} (ValuedOriginComponent W R)
  let := MetricSpace.induced e.symm e.symm.injective inferInstance
  have he : Isometry e.symm := fun _ _ => rfl
  refine ⟨_, inferInstance, ?_, ⟨(IsometryEquiv.mk e.symm he).symm⟩⟩
  apply CAT.Geoconvex.of_range _ he
  rw [e.symm.surjective.range_eq]
  exact fun _ _ _ _ _ => Set.mem_univ _

end
end SectionConjecture.LogBound.SmallSpaces
