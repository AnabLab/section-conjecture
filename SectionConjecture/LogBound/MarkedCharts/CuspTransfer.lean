import SectionConjecture.LogBound.MarkedCharts.RoomRange
import SectionConjecture.LogBound.LocalSplitting.TwoCentres

/-!
# Specialization on a full punctured room

Extend the matching on the root and the original frame to arbitrary
functions in the punctured room. Only the arc needs a convergence test.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux Arith MovingGates Specialize PadicMatch

variable {D G : Type} [CommRing D] [Group G] {C : PuncturedLineData D} {c : D}
  {e : ℕ+} {F : Torsor C.B G} {r : Room c F e}
  {A B W : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [NormedField W] [CompleteSpace W]

/-- At a cusp, transfer specializes through the full normalization.
The auxiliary nonzero point can vary with the room. -/
theorem FullRoom.cusp_transfer (full : FullRoom r) (reads : FullRoom.Reads r)
    (hc : c ∈ C.holes) (σ : qbar →+* W) (a : A → W) {b : B → W} (hb : ∀ j, b j ≠ 0)
    (x : r.M →+* Puiseux (A ⊕ B) qbar) (y : r.M →+* Puiseux B qbar)
    (root : Absolute σ (Sum.elim a b) (x (algebraMap r.E r.M (r.rail Polynomial.X))) ∧
      spec σ a (x (algebraMap r.E r.M (r.rail Polynomial.X))) =
        up σ (y (algebraMap r.E r.M (r.rail Polynomial.X))))
    (frame : ∀ f, Absolute σ (Sum.elim a b) (x (r.take f)) ∧
      spec σ a (x (r.take f)) = up σ (y (r.take f))) :
    ∀ z, Absolute σ (Sum.elim a b) (x z) ∧ spec σ a (x z) = up σ (y z) := by
  have conv := full.subring_of_root reads hc (absoluteRing σ (Sum.elim a b)) x
    root.1 (fun f => (frame f).1)
  let left : r.M →+* Puiseux B W := (specHom σ a hb).comp (x.codRestrict _ conv)
  let right : r.M →+* Puiseux B W := (up σ).comp y
  have agree := full.subring_of_root reads hc (left.eqLocus right) (RingHom.id r.M)
    root.2 (fun f => (frame f).2)
  exact fun z => ⟨conv z, agree z⟩

end SectionConjecture.LogBound.TraceCharts
