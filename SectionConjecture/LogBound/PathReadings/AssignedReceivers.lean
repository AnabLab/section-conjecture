import SectionConjecture.LogBound.EndpointFlags.ScalarToward
import SectionConjecture.LogBound.PathReadings.ReceiverMarkings
import SectionConjecture.LogBound.EndpointFlags.Internal

/-!
# Paired paths on the receiver of a retained address

Trmark 386–425. Make the long assignments before sampling. On the
actual retained representative, use the common and arc ends of the
same scalar calculation, and factor through any two internal charts
without changing the receiver or the representative.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PathReadings

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]

variable {d : ℕ} {R : Roof qbar Set.univ}

open RowAssembly RowLaws VolumeComparison.PriceSelection
open PadicSchanuel.LocalWeights Construction

variable {F : Prescription D} {e : Level r E B t d R F i}
  {sel : ℕ → ℕ} {u : (e.stage.T.retain sel).experiment.Outcome}
open AffinePackets.Graph.Extensions

open MarkedLimits MarkedCentres PathCoordinates
attribute [local instance] PathReadings.base
variable {M j : ℕ} {ν : Request (2 * f.π.a) d}
  (C : ∀ a, Centre e.pkt a H)
  (T₀ : l.φ.W.family.B k)
  (v : ∀ a, Full (C a) T₀ j)

open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Flags DigitBlocks ScalarCopy Ranks Realization MarkedWires ShortTranslations
open FlagChanges PolyAction PolynomialFrames RegisterMatch JointFlags NominatedFrames
open OAI.NumberTheory.Transcendence.PadicSchanuel
open TerminalFrames EndpointFlags

attribute [local instance] Paths.group TorusCovariance.Run.fin TorusCovariance.Run.dec

variable {Z : Systems} {S : Polylogarithm.Shape} {band : Region}
  {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ} [HasFullValueGroup]
  {layout : RegisterMatch.Layout Z S I d₀} {a : S.Q} {code : layout.shape.Code}
  (q₀ : Shared layout band code a) (G : Ingress Z band (2 * f.π.a) d)

/-- Split the long calculation and read both permutations using the
two supplied torus endpoints. Nothing is restricted to a tap. -/
def Resolves (w : Paths q₀ (2 * f.π.a) d) (n : ℕ)
    (common arc : TorusActions.Endpoint (2 ^ band.len) q₀.final.start) : Prop :=
  (w.R = G ∧ w.s = n ∧ w.c.path.root = w.r.path.root) ∧
  ∀ a b : Chart Z band (2 * f.π.a) S w.target q₀.final.start,
    let left := w.a.moving.symm.trans a.moving
    let mid := a.raw b
    let right := b.moving.symm.trans w.c.moving
    q₀.indices.move right * q₀.indices.move mid * q₀.indices.move left = w.input ∧
    q₀.indices.bridge b.torus arc right * q₀.indices.bridge a.torus b.torus mid *
      q₀.indices.bridge common a.torus left = w.output

/-- Take the endpoint equations from `Table.receiver_projected` at the
chosen mode register. The cycle basis and the paired division marks
are the actual ones used by `actualCloud`. -/
theorem receiver_internal
    (P₁ U₁ V₁ : AddAut (Columns Z.moving.α band))
    (hm : Odd M) (ht : M • T₀ = 0)
    (h₀ : ∀ a, Assigned (C a) T₀ M (v a))
    {j₀ : e.pkt.point.C.sample.R.reps} (h : AtIndex e sel u ν j₀)
    (n : ℕ) (hl : band.len ≤ j + r.level i) (hb : band.len ≤ (n + 1) * r.level i)
    {common arc : TorusActions.Endpoint (2 ^ band.len) q₀.final.start}
    (ends : q₀.common = common ∧ q₀.final.reference.left = arc) :
    let fr := Paths.Frames.ofBasis q₀ P₁ U₁ V₁ (arcBasis j) hl
    Resolves q₀ G (receiverPaths C T₀ v q₀ G fr hm ht h₀ h n hl hb) n common arc := by
  intro fr
  refine ⟨receiverPaths_split C T₀ v q₀ G fr hm ht h₀ h n hl hb, ?_⟩
  intro a b
  exact Paths.ofPaired_internal q₀ G _ _ ν (at_index C T₀ v hm ht h₀ h)
    n hl hb fr ends.1 ends.2 a b


/-- Fix the long division data simultaneously on every alternative.
For any retained address apply the endpoint equations of the very
same ordered run, with any register and either internal marking. -/
theorem assigned_receivers [Algebra.IsAlgebraic ℚ k] (hm : Odd M) (ht : M • T₀ = 0) (j : ℕ) :
    ∃ (w : ∀ a, Full (C a) T₀ j) (hw : ∀ a, Assigned (C a) T₀ M (w a)),
    ∀ {sel : ℕ → ℕ} {u : (e.stage.T.retain sel).experiment.Outcome}
      {ν : Request (2 * f.π.a) d} {j₀ : e.pkt.point.C.sample.R.reps}
      (h : AtIndex e sel u ν j₀)
      {Z : Systems} {S : Polylogarithm.Shape} {band : Region}
      {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}
      {layout : RegisterMatch.Layout Z S I d₀} {a : S.Q} {code : layout.shape.Code}
      (run : ScalarRun.Toward layout band code a)
      {common arc : TorusActions.Endpoint (2 ^ band.len) run.final.start},
      (∀ J : FI, let r₀ := run.run.shared J
        r₀.common = common ∧ r₀.final.reference.left = arc) →
      ∀ (J : FI) (G : Ingress Z band (2 * f.π.a) d)
        (P₁ U₁ V₁ : AddAut (Columns Z.moving.α band))
        (n : ℕ) (hl : band.len ≤ j + r.level i) (hb : band.len ≤ (n + 1) * r.level i),
        let q₀ := run.run.shared J
        let fr := Paths.Frames.ofBasis q₀ P₁ U₁ V₁ (arcBasis j) hl
        Resolves q₀ G (receiverPaths C T₀ w q₀ G fr hm ht hw h n hl hb) n common arc := by
  obtain ⟨w, hw⟩ := assign_all C T₀ hm ht j
  refine ⟨w, hw, ?_⟩
  intro sel u ν j₀ h Z S band I _ _ d₀ layout a code run common arc ends J G P₁ U₁ V₁ n hl hb
  exact receiver_internal C T₀ w (run.run.shared J) G P₁ U₁ V₁ hm ht hw h n hl hb (ends J)

end
end SectionConjecture.LogBound.PathReadings
