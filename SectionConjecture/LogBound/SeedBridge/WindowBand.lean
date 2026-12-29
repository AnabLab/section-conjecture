import SectionConjecture.LogBound.SeedBridge.SectorDisplay
import SectionConjecture.LogBound.SeedEstimates.StagedRegister
import SectionConjecture.LogBound.SeedEstimates.CanonicalDegrees

/-!
# Size the band from the issued windows

Trperiod 1233–1256 and trrank 109–116. Take the original window and
the windows for all the selected references. Their actual caps and
degrees determine a single band before any local model. The number
`q` bounds both scalar list lengths and coefficients on the tail.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedBridge

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags DigitWindows
open SeedEstimates.CircleSeed.GeometricTree Ordinary PeriodFlags SeedCategory
open JointPlan.Centres MarkedWires FlagRealization Transport
open scoped Alphabet

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {D : Desk K} {h d R : ℕ}
    {N : Generators (initialDesk D)} {B : Tests N} {S : MarkedSource D h}

namespace SectorDisplay

variable (A : SectorDisplay B S d R)

/-- The cold window, with its own fee cap and its original reference pass. -/
structure IssuedWindow (r : PreparedTilt.Reference A.plan) (tests : Set A.Ed.1.A) where
  W : Set A.Ed.1.Mark
  window : let s := r.prepared.cols.cold.live;
    (s.table A.π A.onto).Window s.plan
  cap : ℕ
  mref : ℕ
  base : S.Z.X.H.A
  paid : mref ≤ cap
  inlet : (S.home.comp (Desk.arrow (show D ≤ A.Ed.1 from A.le))).Inlet base
  home : HomeOn S.Z base
  compact : IsCompact W
  marks : window.W = {v | v.y ∈ W}
  basis : window.b = 1
  specializes : window.Specializes
  source : window.SourceGoal
  issued : LivePlan.IssuedOn.{0,0,0} (B := B) (Z := S.Z) r.prepared.cols.cold.live
    W window r.prepared.wt cap mref (S.home.comp (Desk.arrow (show D ≤ A.Ed.1 from A.le)))
    base tests

/-- Reserve a common open for the original chart. A compact on this
open may be supplied later, including the actual origin and path legs. -/
theorem original_windows (tests : Set A.Ed.1.A) (fin : tests.Finite) :
    ∃ x : A.Ed.1.A, x ≠ 0 ∧ ∀ W : Set A.Ed.1.Mark, W.Nonempty → IsCompact W →
      (∀ t ∈ W, A.Ed.1.eval t x ≠ 0) →
      ∃ u : A.IssuedWindow ⟨_, A.plan, A.prepared⟩ tests, u.W = W := by
  obtain ⟨cap, mref, base, x, paid, inlet, home, hx, _, _, _, _, all⟩ := A.identity tests fin
  refine ⟨x, hx, fun W hw hc reg => ?_⟩
  obtain ⟨win, _, marks, basis, _, sp, goal, issued⟩ := all W hw hc reg
  exact ⟨⟨W, win, cap, mref, base, paid, inlet, home, hc, marks, basis, sp, goal, issued⟩, rfl⟩

variable {ι : Type} [Finite ι] (refs : ι → PreparedTilt.Reference A.plan)
    {tests : Set A.Ed.1.A}
    (win : ∀ i, A.IssuedWindow (A.prepared.withOriginal refs i) tests)

/-- The parameter of the shift, with a strict unit of slack above
twice the polynomial exponent. -/
def shiftEnergy (q : ℕ) : ℝ := 2 * (q : ℝ) + 2

/-- Numerical fields of the prefix, tied to both the actual columns and
their indexing by the base and the two flag blocks. -/
structure BandAt (height : ℕ) (q : ℕ) (room : ℝ) where
  base : FI
  P : ℕ
  bound : ℝ
  extra : ℝ
  index : ∀ i, (base.α ⊕ PeriodFlags.Ix height d R) ≃
    (A.prepared.withOriginal refs i).prepared.cols.W.α
  markers : ∀ i j, |(A.prepared.withOriginal refs i).prepared.cols.marker j| ≤ bound
  charges : let band := displayBand R P (shiftEnergy q) bound extra;
    |200 * (R : ℝ) + shiftEnergy q| ≤ (band.radius : ℝ) ∧
    (OrientationData.margin band.radius : ℝ) ≤ band.reach ∧ room ≤ band.reach ∧
    ∀ i, (OrientationData.margin (win i).cap : ℝ) ≤ band.reach ∧
      FitsReference band R ((win i).window.degreeBound R) (shiftEnergy q)
        (W := (A.prepared.withOriginal refs i).prepared.cols.W)
        (A.prepared.withOriginal refs i).prepared.cols.marker ∧
      FitsReference band R ((win i).window.degreeBound R) (shiftEnergy q)
        (W := FI.of (base.α ⊕ PeriodFlags.Ix height d R))
        ((A.prepared.withOriginal refs i).prepared.cols.marker ∘ index i)

/-- First fix all actual windows, then size one register for them. -/
theorem band_at {height : ℕ} (dim : h = height) (q : ℕ) (room : ℝ) :
    Nonempty (A.BandAt refs win height q room) := by
  obtain ⟨base, index, P, bound, L, marks, fit⟩ :=
    A.prepared.stage_register refs dim (fun i => (win i).window.degreeBound R)
      (fun i => (win i).cap)
  exact ⟨⟨base, P, bound, max L room, index, marks, (fit (shiftEnergy q) room).2⟩⟩

end SectorDisplay
end SectionConjecture.LogBound.SeedBridge
