import SectionConjecture.LogBound.SeedEstimates.TupleMatched
import SectionConjecture.LogBound.SeedEstimates.StationaryOrigin

/-!
# One opening over the issued row for all later stationary squares

Trmark 194–212 and 370–395. Fix a corrected prefix and the lift at
its tip using only the opening row. At later measurements the arms
may come from other disks, but their open maps must be the issued
projections.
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

/-- The lift and prefix precede every later choice of arms. -/
theorem opening_at (A : TupleDisk (O := withArcs O α) b ports hc ev K r δ d)
    (hr : 0 < r) (hδ : 0 < δ) (B : DiskLift ev C b χ K δ)
    (fixed : (χ.comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ)
    (read : ReadsTuple (J := J) (withArcs O α) b χ) :
    ∃ (a : Ray (rooted C hc d).A) (u : (edge C hc).Deck d →+* ℂ)
      (x : C.W.Mark) (s : Origin (withArcs O α)),
      (rooted C hc d).Runs a (χ.comp ev) u ∧
      u.comp (projection C hc d) = (C.W.loc x).toRingHom ∧
      s.mark = projected O ports x ∧
      ∀ arms : ∀ j, Arm (rooted C hc d) (O.B j) d,
        (∀ j, (projection C hc d).comp (ports j).ψ = (arms j).sq.openMap) →
        AtOrigin (O := O) (fun j => (arms j).sq) (χ.comp ev) a (α := α) s := by
  obtain ⟨base, slope, eq, hb, hm⟩ := read
  obtain ⟨τ, g, hs, hτ, size, clear, cap, x, p, hx, hp⟩ :=
    A.start hr hδ B fixed base slope eq hb hm
  let c := B.path hc d hs hτ
  refine ⟨c.ray, c.u, x, p.origin, ?_, hx, hp, ?_⟩
  · rw [← B.path_start hc d hs hτ]
    exact c.runs
  · intro arms maps
    have same : (fun j => (A.A j).sq) = (fun j => (arms j).sq) :=
      funext fun j => (A.A j).sq_eq (arms j) ((A.maps j).symm.trans (maps j))
    rw [← same, ← B.path_start hc d hs hτ]
    exact at_origin (O := O) (α := α) _ p c.runs clear size cap

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts
