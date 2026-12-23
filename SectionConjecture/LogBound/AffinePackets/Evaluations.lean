import SectionConjecture.LogBound.AffinePackets.Identity

/-!
# Records on residue field embeddings in (12.4)

Use the original inclusion of the fixed coefficient field into the
completed closure. On every labelled lift we recover that inclusion.
The full division and the torsion points come from the sample itself.
-/

open SAV
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.AffinePackets.Graph

open Marking Fibres

noncomputable section

variable {F K ι : Type} [Field F] [Field K] [Algebra F K]
  {A : AbVar F} {L E : IntermediateField F K} {h N : ℕ} [NeZero N]
  {x : ι → K} {G : Graph E x L}
  {D : Generic A L h N} {B : D.Charts} {Y : Auxiliary G B}
  {s : Sample E (G.model B)} {disk : Set (ι → K)}
  {R : Representatives s disk (G.coord B) E.val.toRingHom}

namespace Extensions

variable (X : Extensions Y R)

/-- Unmarked and conjugate evaluations on the same model. -/
def atBase (i : R.reps) : G.down B →ₐ[F] K :=
  ((X.eval i).restrictScalars F).comp Y.original

def atLabel (i : R.reps) (g : D.H) : G.down B →ₐ[F] K :=
  ((X.eval i).restrictScalars F).comp (Y.marked g)

theorem extends_place (i : R.reps) (g : D.H) :
    (X.lifts.embedding (i,g)).comp (algebraMap E s.L) = E.val.toRingHom := by
  ext z
  rw [RingHom.comp_apply, ← s.point.commutes, X.evaluates]
  exact ((X.eval i).comp (Y.labels.branch g)).commutes z

variable [Algebra F s.L] [IsScalarTower F E s.L]

/-- Algebraic version of the embedding labelled by g. -/
def hom (i : R.reps) (g : D.H) : s.L →ₐ[F] K where
  __ := X.lifts.embedding (i,g)
  commutes' z := by
    rw [IsScalarTower.algebraMap_apply F E s.L]
    exact DFunLike.congr_fun (X.extends_place i g) (algebraMap F E z)

/-- Map into the actual residue field. -/
def specialization (s : Sample E (G.model B)) [Algebra F s.L] [IsScalarTower F E s.L] :
    G.down B →ₐ[F] s.L := s.point.restrictScalars F

theorem specialize_eq (i : R.reps) (g : D.H) :
    (X.hom i g).comp (specialization s) = X.atLabel i g :=
  AlgHom.ext fun y => X.evaluates i g y

variable (P : Points G B)

/-- The conjugate in a labelled embedding relative to any division
record chosen over the same base value. -/
theorem record (i : R.reps) (g : D.H) (z : Records h N) :
    A.map (X.hom i g) (A.map (specialization s) P.r) =
      A.map (X.atBase i) (P.r - P.b z) +
      A.map (X.hom i g) (A.map (specialization s) (P.b (g • z))) := by
  rw [← A.map_comp, ← A.map_comp, X.specialize_eq]
  exact Y.specialization P ((X.eval i).restrictScalars F) g z

variable [CharZero F] [IsAlgClosed K]

theorem basis (i : R.reps) (g : D.H) :
    ∃ b : Basis h N (A.Point K), ∀ z,
      A.map (X.hom i g) (A.map (specialization s) (P.b z)) = b.map z := by
  obtain ⟨b, hb⟩ := P.full_basis (X.atLabel i g)
  exact ⟨b, fun z => by rw [← A.map_comp, X.specialize_eq, hb]⟩

omit [Algebra F s.L] [IsScalarTower F E s.L] in
/-- Choose the initial records for arbitrary local comparison roots.
The comparison roots need not be algebraic over the residue field. -/
theorem seeds (r₀ : R.reps → A.Point K)
    (hr : ∀ i, N • r₀ i = N • A.map (X.atBase i) P.r) :
    ∃ seed : R.reps → Records h N, ∀ i,
      A.map (X.atBase i) (P.r - P.b (seed i)) = r₀ i := by
  suffices ∀ i : R.reps, ∃ z : Records h N, A.map (X.atBase i) (P.r - P.b z) = r₀ i by
    choose seed hs using this
    exact ⟨seed, hs⟩
  intro i
  obtain ⟨b, hb⟩ := P.full_basis (X.atBase i)
  obtain ⟨z, hz⟩ := b.onto (A.map (X.atBase i) P.r - r₀ i)
    (by rw [smul_sub, hr, sub_self])
  exact ⟨z, by rw [map_sub, hb, hz, sub_sub_cancel]⟩

end Extensions

end
end SectionConjecture.LogBound.AffinePackets.Graph
