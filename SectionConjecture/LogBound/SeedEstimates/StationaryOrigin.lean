import SectionConjecture.LogBound.SeedEstimates.TupleDisk
import SectionConjecture.LogBound.SeedEstimates.CapWalk
import SectionConjecture.LogBound.SeedEstimates.SameSquare

/-!
# Read a corrected stationary end at the mark of the passive lift

Trmark 194–212 and 426–433. Choose one ray at the expansion point.
Its two projections can be read at any lift of its open point. In
particular we can use the mark reached by following the prescribed
stationary source backwards along the passive path.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open RootedSweep GeneratingLine CuspLine Polynomial

variable {O : VariationTuple} {J : Hall} {C : Cage J} {hc : C.cusp}
    {b : TupleIndex O → J.A} {ports : ∀ j, Pass C.W (O.U j)}
    {R : Type} [CommRing R] [Algebra R[X] J.A] {ev : J.A →+* R}
    {K : Set (TupleIndex O → ℂ)} {r δ : ℝ} {d : ℕ+}
    {χ : R →+* ℂ} {α : ∀ j, Arc (O.B j)}
    (A : TupleDisk (O := withArcs O α) b ports hc ev K r δ d)
    (hr : 0 < r) (hδ : 0 < δ) (B : DiskLift ev C b χ K δ)
    (fixed : (χ.comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ)
    (base slope : ∀ j, (O.t j).ι → R)
    (hb : ∀ j i, b ⟨j,some i⟩ = algebraMap R[X] J.A
      (Polynomial.C (base j i) + X * Polynomial.C (slope j i)))
    (hbase : ∀ j i, χ (base j i) = (α j).b i)
    (hslope : ∀ j i, χ (slope j i) = (α j).slope i)
    (arms : ∀ j, Arm (rooted C hc d) (O.B j) d)
    (maps : ∀ j, (projection C hc d).comp (ports j).ψ = (arms j).sq.openMap)

/-- A disk at one point of a passive segment. It gives an origin over
any prescribed lift, with the fixed projections on each arm. -/
def StationaryAt (x : J.A →+* ℂ) (α : ∀ j, Arc (O.B j))
    (ports : ∀ j, Pass C.W (O.U j)) (arms : ∀ j, Arm (rooted C hc d) (O.B j) d) : Prop :=
    ∃ (a : Ray (rooted C hc d).A) (u : (edge C hc).Deck d →+* ℂ) (τ : ℂ),
      (rooted C hc d).Runs a x u ∧
      (∀ t i, a.point t (passive C hc d i) = x i) ∧
      (∀ t, a.z t = rayLog τ t / (d.val : ℂ)) ∧
      (∀ j, x.comp (arms j).sq.face = (α j).base.toRingHom) ∧
      ∀ p : C.W.Mark, u.comp (projection C hc d) = (C.W.loc p).toRingHom →
        ∃ o : Origin (withArcs O α),
          AtOrigin (O := O) (fun j => (arms j).sq) x a (α := α) o ∧ o.mark = projected O ports p

include A hr hδ B fixed hb hbase hslope maps in
/-- Keep the actual ordered squares and the constant passive coordinates.
The logarithm is chosen before the mark on the punctured line. -/
theorem stationary_origin :
    StationaryAt (O := O) (χ.comp ev) α ports arms := by
  obtain ⟨τ, ht, ⟨g⟩⟩ := stationary_lifts (withArcs O α) (lt_min hr hδ)
  obtain ⟨hz, hτ⟩ := le_min_iff.mp ht
  have hs : ‖(0 : ℂ)‖ ≤ δ := by simpa using hδ.le
  let c := B.path hc d hs hτ
  have same : (fun j => (A.A j).sq) = (fun j => (arms j).sq) :=
    funext fun j => (A.A j).sq_eq (arms j) ((A.maps j).symm.trans (maps j))
  obtain ⟨clear, cap, mark⟩ := A.read B g hs hτ hz fixed base slope hb hbase hslope
  rw [same] at cap
  refine ⟨c.ray, c.u, τ, ?_, ?_, fun _ => rfl, ?_, ?_⟩
  · rw [← B.path_start hc d hs hτ]
    exact c.runs
  · intro t i
    refine (B.path_base hc d hs hτ t i).trans ?_
    rw [mul_zero, B.zero]
  · intro j
    rw [← B.path_start hc d hs hτ]
    exact (cap.face j).trans (g j).via.symm
  · intro p hp
    obtain ⟨o, ho⟩ := mark p hp
    refine ⟨o.origin, ?_, ho⟩
    rw [← B.path_start hc d hs hτ]
    exact at_origin (O := O) (α := α) _ o c.runs clear hz cap

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts
