import SectionConjecture.LogBound.SeedEstimates.SameSquare
import SectionConjecture.LogBound.SeedEstimates.TupleCaps

/-!
# The face of the ordered projection

Trmark 155–174 and 189–211. At any root order, the projection of the
disk has the same square as the arm issued by the tuple formula.
Its face on the whole localized chart is the original base map.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open CuspLine GeneratingLine

variable {J : Hall} {C : Cage J} (hc : C.cusp) (d : ℕ+)

/-- The root only changes the transverse parameter. -/
theorem rooted_passive (z : J.A) :
    (rooted C hc d).base (passive C hc d z) = z := by
  have : Nonempty (J.A →+* ℂ) := ⟨J.a.toRingHom⟩
  have eq := RingHom.congr_fun ((edge C hc).drop d).onFace
    (algebraMap J.A (filled C hc).B z)
  exact eq.symm.trans ((filled C hc).retraction_base z)

variable {O : VariationTuple} {F : IntermediateField ℚ ℂ} {c : TupleIndex O → F}
    {Q : Formula c (tupleJet O F)} {b : TupleIndex O → J.A}
    {f : ∀ j, Pass C.W (O.U j)}

/-- Use the same pass at the same occurrence. No smallness assumption
on a particular ray or choice of point is required. -/
theorem TupleLine.arm_face (L : TupleLine C Q b f) (hF : F ≤ J.E)
    (zero : ∀ j, b ⟨j, none⟩ = 0)
    (leg : ∀ j, Hom J (O.B j).D)
    (coord : ∀ j i, (leg j).ψ ((O.B j).face.X i) = b ⟨j, some i⟩)
    (j : O.J) (A : Arm (rooted C hc d) (O.B j) d)
    (op : (projection C hc d).comp (f j).ψ = A.sq.openMap) :
    A.sq.face = (leg j).ψ := by
  have start (s : J.Pt) (t : O.J) :
      (fun i => s (b ⟨t, some i⟩)) ∈ (O.B t).face.good := by
    have co : (O.B t).face.coord ((leg t).pt s) = fun i => s (b ⟨t, some i⟩) :=
      funext fun i => congrArg s (coord t i)
    exact co ▸ (O.B t).face.good_coord _
  obtain ⟨A', hop, X, scalar, _⟩ := L.issued hF (passive C hc d) (projection C hc d) d
    (projection_base C hc d) (projection_root C hc d) zero start j
  rw [A.sq_eq A' (op.symm.trans hop.symm), A'.face]
  apply (O.B j).face.ext_ring
  · intro x
    rw [RingHom.comp_apply, scalar, rooted_passive, (leg j).comm]
    rfl
  · intro i
    rw [RingHom.comp_apply, X, rooted_passive, coord]

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
