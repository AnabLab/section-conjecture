import SectionConjecture.LogBound.JointPlan.Tables
import SectionConjecture.LogBound.MarkedWires.Family
import SectionConjecture.LogBound.SignalReadings.Lifts

/-!
# The two central registers and their measured lifts

Lemma 17.1 and §23.8. The lift population carries the two points
at infinity and all their references, in signal units. The anchor
comes from the marked presentation before selection of a good lift.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy MeasuredFlags Active Active.Stage Realization Construction

variable {S : MarkedWires.Shape} {w u v : ℕ → ℕ} {h d R t c : ℕ}
  {width ε : ℝ} {b : Scales.Band} {U : Ultrafilter (Active.Stage u v c)}

namespace Centres

open FlagInterpolation

/-- Both flags on the full marked list in ordinary complex
coordinates. The six uncharged readings depend on the band
endpoint and the active length, before the jet charges. -/
structure Display (S : MarkedWires.Shape) where
  active : Tape ℂ (S.extra.α ⊕ S.shared.α)
  dormant : Tape ℂ (S.extra.α ⊕ S.shared.α)
  marker : S.extra.α ⊕ S.shared.α → ℝ
  lengths : ℝ → ℝ → RankProfiles.Data
  activeBound : ℝ
  dormantBound : ℝ

/-- The selected algebraic embedding of the common centre.
The same place reads every equation and every ordinary minor. -/
structure Place where
  K : Type
  [field : Field K]
  embedding : K →+* ℂ
  algebraic : ∀ x, IsAlgebraic ℚ (embedding x)

end Centres

/-- Both points and all the reference rays on each lift. Distances
are already in signal units. The common and arc presentations and
the arithmetic sequence are fixed before sampling. -/
structure Frame (S : MarkedWires.Shape) (h d : ℕ) where
  common : MarkedWires.Family S h d
  arc : MarkedWires.Family S h d
  Γ : ℕ → Type
  [finite : ∀ i, Fintype (Γ i)]
  law : Population Γ
  good : ∀ i, Set (Γ i)
  place : ∀ i, Γ i → Centres.Place
  mainFlags : ∀ i, Γ i → Centres.Display S
  arcFlags : ∀ i, Γ i → Centres.Display S
  space : ∀ i, Γ i → Type
  [metric : ∀ i j, PseudoMetricSpace (space i j)]
  base : ∀ i j, space i j
  alongArc : ∀ i j, space i j
  ray : ∀ i j, MeasuredFlags.Reference h d → space i j

attribute [local instance] Frame.finite Frame.metric Lifts.finite
  Wires.mainA Wires.mainB Wires.arcA Wires.arcB

namespace Frame

variable (f : Frame S h d) (w : ℕ → ℕ) (width ε : ℝ) (t : ℕ)

/-- Apply the same levels to both marked families. -/
abbrev wires := f.common.wires w width ε f.arc

/-- The arithmetic presentation before translating the origin
to any of the other requests. -/
def presentation (i : ℕ) : Flags.Presentation :=
  (f.common.data (w i)).presentation ((S.format width).levels ε) (origin h d)

/-- Only the H probe is based at the arc. -/
def distance (i : ℕ) (a : f.Γ i) (j : MeasuredFlags.Reference h d) : ℝ :=
  dist (match j with | .H => f.alongArc i a | _ => f.base i a) (f.ray i a j)

/-- Read both coordinates of every probe before dropping bad labels. -/
def lifts : Lifts h d :=
  SignalReadings.lifts (f.presentation w width ε) w t f.law f.good f.distance

/-- The anchor is the one recorded on the original diagram. -/
theorem recorded (i : ℕ) (a : f.Γ i) (ν : Request h d) (j : Test) :
    (f.lifts w width ε t).x i a (MeasuredFlags.Reference.probe ν j, .anchor) =
      RaySizes.cost ((f.presentation w width ε i).registers.reference j)
        (2 * ((f.presentation w width ε i).s + 4)) (w i) t :=
  SignalReadings.recorded _ _ _ _ _ _ ν j a

/-- Even labels of weight zero have the same anchor. -/
theorem anchor_eq (i : ℕ) (a a' : f.Γ i) (j : MeasuredFlags.Reference h d) :
    (f.lifts w width ε t).x i a (j, .anchor) =
      (f.lifts w width ε t).x i a' (j, .anchor) := rfl

/-- At each slot the distance comes from that very lift of the frame. -/
theorem distance_sq (i : ℕ) (a : f.Γ i) (j : MeasuredFlags.Reference h d) :
    (f.lifts w width ε t).x i a (j, .distance) = f.distance i a j ^ 2 := rfl

/-- The selected slot still reads the original presentation, even
when another sample selects a different lift in the same slot. -/
theorem slot_anchor (z : (f.lifts w width ε t).Sample) (q : Active.Stage u v c)
    (j : Fin (Fintype.card (MeasuredFlags.Coordinates h d) + 1)) (ν : Request h d)
    (a : Test) :
    slots z (f.lifts w width ε t).x q j (MeasuredFlags.Reference.probe ν a, .anchor) =
      q.read (fun i => RaySizes.cost ((f.presentation w width ε i).registers.reference a)
        (2 * ((f.presentation w width ε i).s + 4)) (w i) t) := by
  unfold slots
  exact congrArg q.read (funext fun i => f.recorded w width ε t i ((z i).index j) ν a)

/-- The squared geometric reading is taken before the standard part
and the averaging over the selected slots. -/
theorem slot_distance (z : (f.lifts w width ε t).Sample) (q : Active.Stage u v c)
    (j : Fin (Fintype.card (MeasuredFlags.Coordinates h d) + 1))
    (a : MeasuredFlags.Reference h d) :
    slots z (f.lifts w width ε t).x q j (a, .distance) =
      q.read (fun i => f.distance i ((z i).index j) a ^ 2) := rfl

end Frame

variable {F : Bands} {K : Wires F ε h d w} {D : Lifts h d} {z : D.Sample}

/-- The profiles, including all their grids, and the probes before
any rank calculation. The two profiles use exactly the weights and
the points used by the probes. -/
structure AtCentres (K : Wires F ε h d w) (D : Lifts h d)
    (b : Scales.Band) (U : Ultrafilter (Active.Stage u v c)) (R t : ℕ) (z : D.Sample) where
  X : Points (F.diagram ε K.P).r w u v c
  Y : Points K.a w u v c
  H : Ranks.Hodge h d R
  y : Active.Stage u v c → RankProfiles.Data
  bounded : ∃ B : ℝ, ∀ᶠ q in U.toFilter, ∀ i, y q i ∈ Set.Icc (-B) B
  main : Profile b U y K.b (paired (F.diagram ε K.P).r z X)
  arc : Profile b U y K.e (paired K.a z Y)
  probes : Probes (F.diagram ε K.P) z X Y U t (slots z D.x)

/-- The ten conclusions of the central calculation in Lemma 17.1.
Only the five common upper tests require ordinary quotients. -/
structure RankChecks (p : AtCentres K D b U R t z) : Prop where
  PI : p.main.Full .lower .PI p.H (fun k => ((F.diagram ε K.P).r k).U 0)
  equations : Full p.main .equations p.H
    (fun k => ((F.diagram ε K.P).r k).U ((F.diagram ε K.P).s + 1))
  pc : Full p.main .pc p.H (fun k =>
    let p := F.diagram ε K.P
    (p.r k).present (p.layout k).pc ⊥)
  pcC : p.main.Full .lower .pcC p.H (fun k =>
    let p := F.diagram ε K.P
    (p.r k).present (p.layout k).pc (p.r k).c)
  top : Full p.main .top p.H (fun k => ((F.diagram ε K.P).r k).full)
  G : p.arc.Full .lower .G p.H (fun k => (K.a k).G)
  CX : Scalars p.main .CX p.H (fun k => ((F.diagram ε K.P).r k).cx)
  C : Scalars p.main .C p.H (fun k => ((F.diagram ε K.P).r k).c)
  CXO : p.main.Scalars .lower .CXO p.H (fun k => ((F.diagram ε K.P).r k).cxo)
  CN : p.arc.Scalars .lower .CN p.H (fun k => (K.a k).cn)

/-- Attach the tests to the measured profiles, preserving the
original probe observations definitionally. -/
def AtCentres.tests (p : AtCentres K D b U R t z) (r : RankChecks p) :
    TestsAt K D b U R t z :=
  ⟨p.X, p.Y, p.H, p.y, p.bounded, p.main, p.arc, r.PI, r.equations, r.pc, r.pcC,
    r.top, r.G, r.CX, r.C, r.CXO, r.CN, p.probes⟩

end
end SectionConjecture.LogBound.JointPlan
