import SectionConjecture.LogBound.AffinePackets.Points
import SectionConjecture.LogBound.Fibres.Translations

/-!
# The same record transition at the specialized points

Equality in the auxiliary algebra allows the generic permutation
formula to be evaluated on every retained fibre, even when the
comparison division is chosen separately on each fibre.
-/

open SAV IntermediateField
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.AffinePackets.Graph

open Marking Fibres

noncomputable section

variable {F K ι : Type} [Field F] [Field K] [Algebra F K]
  {A : AbVar F} {L E : IntermediateField F K} {h N : ℕ} [NeZero N]
  {x : ι → K} {G : Graph E x L}
  {D : Generic A L h N} {B : D.Charts}

namespace Auxiliary

variable (Y : Auxiliary G B) (P : Points G B)

/-- The same auxiliary algebra over the field defining A. -/
abbrev down := Y.V.restrictScalars F

/-- The original marking in the auxiliary algebra. -/
def original : G.down B →ₐ[F] Y.down := Subalgebra.inclusion Y.reference

/-- The conjugate marking for a label g. -/
def marked (g : D.H) : G.down B →ₐ[F] Y.down :=
  (Y.labels.branch g).restrictScalars F

private theorem ambient (g : D.H) :
    Y.down.val.comp (Y.marked g) =
      (D.onto g).choose.val.symm.toAlgHom.comp (G.down B).val := rfl

/-- Identity of the two records before specialization. -/
theorem relative (g : D.H) (z : Records h N) :
    A.map (Y.marked g) P.r = A.map Y.original (P.r - P.b z) +
      A.map (Y.marked g) (P.b (g • z)) := by
  have h₀ : Y.down.val.comp Y.original = (G.down B).val := rfl
  apply Equations.injective _ Y.down
  rw [map_add, ← A.map_comp, ← A.map_comp, ← A.map_comp, h₀, Y.ambient,
    A.map_comp, A.map_comp _ _ (P.b _), map_sub, P.division, P.basis, P.basis]
  have he := D.relative (D.onto g).choose z
  rw [(D.onto g).choose_spec] at he
  exact he

/-- Apply the same homomorphism to the reference point and to the
conjugate marking. -/
theorem specialization (v : Y.down →ₐ[F] K) (g : D.H) (z : Records h N) :
    A.map (v.comp (Y.marked g)) P.r =
      A.map (v.comp Y.original) (P.r - P.b z) +
      A.map (v.comp (Y.marked g)) (P.b (g • z)) := by
  rw [A.map_comp, A.map_comp, A.map_comp, Y.relative P, map_add]

end Auxiliary

end
end SectionConjecture.LogBound.AffinePackets.Graph
