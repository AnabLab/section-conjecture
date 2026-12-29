import SectionConjecture.LogBound.PlaneAnchor.CylinderSweep
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Affine coordinates on the total space of the plane family

The inclusion of the affine family over an open parameter set and the
inclusion in the full zero locus are open embeddings with the same domain.
Their composite chart reads the original coordinates at every affine point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior

open Node Set Topology

variable {S G X : Type} [TopologicalSpace S] [TopologicalSpace G] [TopologicalSpace X]
    {F : Pencil S G} {U : Set (S × G × ℂ)}

/-- Use the given affine part of the total space as a chart into the full
zero locus, even when the parameter set is a proper open subset. -/
theorem affine_domain (j : C(F.locus U, X)) (hj : IsOpenEmbedding j)
    (hu : IsOpen U) (t : F.locus U) :
    ∃ a : OpenPartialHomeomorph X {z // F.equation z = 0},
      a.source = range j ∧ ∀ w : F.locus U, (a (j w)).val = w.val := by
  let Z := {z // F.equation z = 0}
  let k : F.locus U → Z := fun w => ⟨w.val, w.property.2⟩
  have hk : IsOpenEmbedding k := by
    constructor
    · have hv : IsEmbedding (Subtype.val : Z → _) := IsEmbedding.subtypeVal
      apply (hv.of_comp_iff (f := k)).mp
      change IsEmbedding (Subtype.val : F.locus U → _)
      exact IsEmbedding.subtypeVal
    · have hr : range k = (fun z : Z => z.val.1) ⁻¹' U := by
        ext z
        constructor
        · rintro ⟨w, rfl⟩
          exact w.property.1
        · intro h
          exact ⟨⟨z.val, h, z.property⟩, rfl⟩
      rw [hr]
      exact hu.preimage (continuous_fst.comp continuous_subtype_val)
  let : Nonempty (F.locus U) := ⟨t⟩
  refine ⟨(hj.toOpenPartialHomeomorph j).symm.trans' (hk.toOpenPartialHomeomorph k) rfl,
    ?_, fun w => ?_⟩
  · change j '' (univ : Set (F.locus U)) = range j
    exact image_univ
  · change ((hj.toOpenPartialHomeomorph j).symm (j w)).val = w.val
    rw [hj.toOpenPartialHomeomorph_left_inv]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Exterior
