import SectionConjecture.LogBound.AffinePackets.Basis

/-!
# Marked points over the sample algebra

The division and the full basis are defined over one ring. Their
identities over the ambient field descend by separatedness.
-/

open SAV IntermediateField
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.AffinePackets.Graph

open Marking Fibres

noncomputable section

variable {F K ι : Type} [Field F] [Field K] [Algebra F K]
  {A : AbVar F} {L E : IntermediateField F K} {h N : ℕ}
  {x : ι → K} {G : Graph E x L}
  {D : Generic A L h N} {B : D.Charts}

/-- The marked algebra considered over the field defining the variety. -/
abbrev down (G : Graph E x L) (B : D.Charts) := (G.model B).restrictScalars F

/-- Ring-valued points on the affine marked graph. -/
structure Points (G : Graph E x L) (B : D.Charts) where
  r : A.Point (G.down B)
  b : Records h N → A.Point (G.down B)
  division : A.map (G.down B).val r = D.r
  basis : ∀ z, A.map (G.down B).val (b z) = D.b.map z

namespace Points

private theorem contains (G : Graph E x L) (B : D.Charts) :
    B.entries ⊆ G.down B := by
  change B.entries ⊆ Algebra.adjoin E (G.generators ∪ B.entries)
  exact Set.subset_union_right.trans Algebra.subset_adjoin

theorem exists_for (G : Graph E x L) (B : D.Charts) : Nonempty (Points G B) := by
  obtain ⟨r, hr⟩ := B.division.on_ring (S := G.down B)
    (fun _ hz => contains G B (Or.inl (Or.inl hz)))
  choose b hb using fun z => (B.basis z).on_ring (S := G.down B)
    (fun _ hz => contains G B (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨z, hz⟩))))
  exact ⟨⟨r, b, hr, hb⟩⟩

variable (P : Points G B)

/-- The record group acts by these translations even over the model. -/
def translations : Records h N →+ A.Point (G.down B) where
  toFun := P.b
  map_zero' := Equations.injective A (G.down B) (by rw [P.basis, map_zero, map_zero])
  map_add' z w := Equations.injective A (G.down B) (by
    rw [P.basis, map_add, map_add, P.basis, P.basis])

theorem full_basis [CharZero F] [IsAlgClosed K] [NeZero N] (t : G.down B →ₐ[F] K) :
    ∃ b : Basis h N (A.Point K), ∀ z, A.map t (P.b z) = b.map z :=
  D.b.specialize B.basis
    (fun z _ hz => contains G B (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨z, hz⟩))))
    P.b P.basis t

end Points

end
end SectionConjecture.LogBound.AffinePackets.Graph
