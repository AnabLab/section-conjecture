import SectionConjecture.LogBound.ScheduleFields.Net

/-!
# A common bound for the realized net

[M, lines 8021–8047 and 8298–8313] and erratum A-1,
steps 3–4. The energy tests enter the same intersection
as the other replica tests. The estimate is pointwise over
the finite net at the retained replica.
-/

namespace SectionConjecture.LogBound.ScheduleFields

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds Vec SurfaceMetric LimitStates Schanuel.MovingFlags
open Filter Topology
open scoped UpperHalfPlane
open Flags RetainedTests Variation

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable [Digit] {w : Survey} {r : w.Schedule} {N d : ℕ}

open HodgeBounds HodgeBounds.Lift Amplitude
open Schanuel ShiftedLattice
local instance : Rebate := Rebate.holds

namespace Frame.Budget.Net

variable {F : Frame r N} {b : F.Budget d} {a c : ℝ}
  {h : b.Radii c} {ha : 0 ≤ a} {L : b.ListAt a c}
  {g : Calibration r} {A : g.Amplitudes} {keep : ℕ → ℕ → Prop} {s : ℕ → ℕ}
  (P : Net h a)

/-- All the original tests are still present. -/
theorem prior {m : ℕ → ℕ} {i n : ℕ} (hs : ∀ j, (P.checks m).ready i j n)
    (j : P.T.I i) : P.T.ready i j n :=
  hs (some j)

/-- One energy condition on the same scale and replica
as all other tests. -/
theorem checked_at {m : ℕ → ℕ} {i n : ℕ} (hs : ∀ j, (P.checks m).ready i j n)
    (hi : P.T.valid i) (j : P.I i) :
    let y := P.trial i hi j
    b.checked h.D y.loc y.values (m i) n (y.J n) :=
  hs none hi j

/-- On every eligible sequence, the normalized leakage tends
uniformly to zero over all the realized experiments that
pass the tests, including arbitrary later replica numbers. -/
theorem late (sq : Sequence A (h.fields ha L).ok keep s) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ (hi : P.T.valid (s k)) (n : ℕ),
      (∀ j, (P.checks A.m).ready (s k) j n) →
      ∀ (j : P.I (s k)) (u ℓ : ℝ),
      Receipt h.M (F.Z.K.height (s k)) (dyadic (A.m (s k))) n u ℓ
        ((P.trial (s k) hi j).J n) →
        |ℓ / signal (F.Z.K.height (s k)) n| < δ := by
  filter_upwards [signals sq hδ] with k hk hi n hs j u ℓ p
  let y := P.trial (s k) hi j
  exact hk y.loc y.values n u ℓ (y.J n) p (P.checked_at hs hi j)

end Frame.Budget.Net

end
end SectionConjecture.LogBound.ScheduleFields
