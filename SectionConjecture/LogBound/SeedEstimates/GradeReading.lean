import SectionConjecture.LogBound.SeedEstimates.PlacedSpin
import SectionConjecture.LogBound.SeedEstimates.ArrivalNote

/-!
# The geometric note in its assigned grade

Keep the slot comparison outside the angle quantifier. The chart and
the allocation then read the same marked note at every selected spin.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Filter Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows LimitStates
open CircleSeed MarkedWires Grid Groups JointPlan.DiskCentre
open Nonstandard Wire Wire.Register HodgeState ArchSlice Transport.PeriodCalibration Active
open Active.Stage
open scoped Grid Alphabet

open Availability Matrix PadCalculus ValuedLattice ScalarCopy.Labels
open JointPlan.ProbeProducts JointPlan.Centres
open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation hiding ht Maps
open MarkedSystems FormalFlags
open OrdinaryTree LeafSeat

open GeometricTree FlagGeneration GeometricDetection
open scoped LaurentSeries

variable [Tangent.Current]
universe z v
variable {R P : Type} [CommRing R]
  {n : FI} {H : HodgeEstimate n} {j : P → EmbeddingReturn H.B.D}
  {W V : ∀ (K : Type) [Field K], (R →+* K) → FormalTransport K n}
  {Ctr : Type z} {L : Ctr → Type v}

variable {B : Type} {n₀ : B → Type} [∀ b, Fintype (n₀ b)] [∀ b, DecidableEq (n₀ b)]
    {R₀ : B → ℕ → Type} {N : ℕ → Type}
    (g : ∀ i, N i → ∀ b (K : Region), R₀ b K.len → Displaced.Grade (n₀ b))
    (ℓ : ℕ → PrescribedBranch ℂ)

theorem grade_note {Tag : Type} (tag : Tag) (q : ℕ)
    {band : ℕ → Region} {m : FI} (p : LeafSeat (fun b => FI.of (n₀ b × n₀ b)) R₀ band m) :
    ∀ᵂ M, ∀ [IndexWorld M] [AutWorld M] [BandRules M]
      {S : Transport.Scale} {u : GeometricTree.Stage R P S} {k : Ix} [Finite k.E]
      {X : EstimateFamily k} {pk : Ctr → S.Pick} {measured : Set S.Pick}
      (r : PairLift u measured X H j W V) (t : PairChart r pk L) (c : Ctr) (l : L c)
      (hj : ixOf (k.E × k.E) = ☆m) (i : ★ℕ) (ν : ★(N i)),
      ☆(ReturnSlot.mk k X ⬡(t.step c l) ⬡(t.a c l) ⬡(t.b c l) =
        returnSlot (g i ν p.block (band i) (p.grade i))) →
      ∀ {β : ★ℝ} {b : ★Arena} {d : ℕ} (_o : OrientationData S.k β b d),
      Limited S.C → 2 * ((d + 3 : ℕ) : ★ℝ) ≤ S.C → r.cost + r.cost ≤ q →
      let data := LeafData.pair r t
      let leaf := data.node tag
      leaf.Genuine → ∀ (Φ : LeafFrame Ctr leaf) (w : β ∈ Set.Icc S.b₀ S.b₁)
        (θ : ★Spin) (h : S.Phase β),
      h.s = ☆(swirl ((ℓ i).S true) θ) →
      h.sector = ☆((g i ν p.block (band i) (p.grade i)).phase ⬡(h.s) (rootAngle (ℓ i) θ)) →
      h.turn = ☆((g i ν p.block (band i) (p.grade i)).turn ⬡(h.s) (rootAngle (ℓ i) θ)) →
      Φ c h.s = data.flag c h.s →
      NoteAt pk leaf Φ d q c w h (placed hj p i ☆(spinFlags g ℓ i ν θ)) 1 := by
  eventually M =>
  intro _ _ _ S u k _ X pk measured r t c l hj i ν matchSlot β b d o limited depth large
    data leaf gen Φ w θ h hs sector turn flag
  apply ‡(PairChart.selected_note (H := H) (j := j) (W := W) (V := V) (L := L) tag q)
    r t c l h o limited depth large w gen Φ _ flag
  exact ‡(placed_spinFlags g ℓ p) hj i ν (t.step c l) (t.a c l) (t.b c l) matchSlot θ h hs sector turn

end SectionConjecture.LogBound.SeedEstimates.M5
