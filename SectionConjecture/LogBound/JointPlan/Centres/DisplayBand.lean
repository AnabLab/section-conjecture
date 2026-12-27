import SectionConjecture.LogBound.JointPlan.Centres.AdaptedDisplays

/-!
# One band for both adapted displays

Trperiod 1240–1260, trmark 7–45 and Proof-Bands §§5–6,11. Fix the
moving marker bound and the range of the original block degrees
before time and accuracy. The scalar markers, including the second
copy of D, then fit at every lift in a band with the prescribed
Tate shift. Neither the output labelling nor the choice of adapted
bases enters the width.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open FlagInterpolation MarkedWires Restriction MeasuredFlags
open scoped Alphabet

/-- Reserve the larger of the raw flag range and the full shifted
marker range. The extra cuts include the original seed requests. -/
def displayBand (R P : ℕ) (energy B extra : ℝ) : CentralBand where
  radius := max P ⌈Basis.markerBound R energy B⌉₊
  extra := extra
  twist := 200 * (R : ℝ) + energy - R

variable {R P : ℕ} {energy B : ℝ}

/-- Use the same shift on the preimage band and on every moving
coordinate, including the forgotten kernel. -/
theorem displayBand_twist {ι : Type} (μ : ι → ℝ) (j : ι) (extra : ℝ) :
    twistMarker R energy μ j = μ j + (displayBand R P energy B extra).twist :=
  rfl

theorem displayBand_radius (R P : ℕ) (energy B extra : ℝ) :
    P ≤ (displayBand R P energy B extra).radius ∧
      Basis.markerBound R energy B ≤ ((displayBand R P energy B extra).radius : ℝ) :=
  ⟨le_max_left _ _, (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))⟩

namespace WireSide.BlockBases

/-- Test the four original blocks on the whole list, before restriction
to the graph and before selecting the bases that exhibit the rows. -/
structure Degrees {Z : Systems} (Q : BlockBases Z) (P : ℕ) : Prop where
  moving : InScale P Q.moving.degree
  scalar : InScale P Q.scalar.degree
  dormantMoving : InScale P Q.dormantMoving.degree
  dormantScalar : InScale P Q.dormantScalar.degree

variable {W I X O : FI} {h d : ℕ} {H : Ranks.Hodge h d R}
  {A : HodgeData (systems W h d R I X O).shape H} {μ : W.α → ℝ}
  {Q : BlockBases (systems W h d R I X O)}

/-- The three range tests in the frame criterion on one side. -/
structure Ranges (Q : BlockBases (systems W h d R I X O))
    (A : HodgeData (systems W h d R I X O).shape H) (μ : W.α → ℝ)
    (energy : ℝ) (P : ℕ) : Prop where
  marker : ∀ j, |Basis.listMarker A energy μ j| ≤ P
  active : Fits P Q.first.tape
  dormant : Fits P Q.second.tape

/-- A bound on the original moving markers suffices on every
labelling of the scalar and output slots. -/
theorem Degrees.ranges (q : Q.Degrees P) (hμ : ∀ j, |μ j| ≤ B)
    (A : HodgeData (systems W h d R I X O).shape H) (energy extra : ℝ) :
    Q.Ranges A μ energy (displayBand R P energy B extra).radius := by
  obtain ⟨hp, hb⟩ := displayBand_radius R P energy B extra
  refine ⟨fun j => (Basis.listMarker_le A energy hμ j).trans hb, ?_, ?_⟩
  · exact ((blockMatrix_range _ _ _ P).mpr ⟨q.moving, q.scalar⟩).mono hp
  · exact ((blockMatrix_range _ _ _ P).mpr ⟨q.dormantMoving, q.dormantScalar⟩).mono hp

/-- Choose the band first. The common and arc bases and their
moving markers can then vary independently at every lift. -/
theorem paired_ranges (R P : ℕ) (energy B extra : ℝ) :
    let b := displayBand R P energy B extra
    ∀ {W I X O : FI} {h d : ℕ} {H : Ranks.Hodge h d R}
      (A : HodgeData (systems W h d R I X O).shape H)
      {Q Q' : BlockBases (systems W h d R I X O)} {μ ν : W.α → ℝ},
      Q.Degrees P → Q'.Degrees P → (∀ j, |μ j| ≤ B) → (∀ j, |ν j| ≤ B) →
      Q.Ranges A μ energy b.radius ∧ Q'.Ranges A ν energy b.radius := by
  intro b W I X O h d H A Q Q' μ ν q q' hμ hν
  exact ⟨q.ranges hμ A energy extra, q'.ranges hν A energy extra⟩

/-- Complete the frame criterion with the moving cut, conversion
and simultaneous basis estimates at the selected size. -/
theorem Ranges.frames {b : CentralBand} {c : WireSide W h d R b}
    {w k n : ℕ} {s C allowance : ℝ} {arc : Bool}
    (q : Q.Ranges A μ energy b.radius) (cuts : c.basis.MovingCuts μ c.forgotten)
    (ha : allowance ≤ Real.exp (C * (k : ℝ) ^ s))
    (hu : Simultaneous (c.presentation I X O w) arc Q.first.tape (Real.exp (C * (k : ℝ) ^ s)))
    (hv : Simultaneous (c.presentation I X O w) arc Q.second.tape ((k : ℝ) ^ n)) :
    Q.Frames c w A arc μ energy allowance k s C n :=
  ⟨cuts, q.marker, q.active, q.dormant, ha, hu, hv⟩

end WireSide.BlockBases

end
end SectionConjecture.LogBound.JointPlan.Centres
