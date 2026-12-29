import SectionConjecture.LogBound.EndpointFlags.Cloud
import SectionConjecture.LogBound.EndpointFlags.PairedPaths
import SectionConjecture.LogBound.PathReadings.Pick

/-!
# Nominated receiver paths on the retained sample

In Lemma `lem:nominated` (`trmark.tex`, lines 374–419), use the preassigned marking of the
selected alternative, the embedding of the chosen request and the arc root for its actual
representative. The endpoint flags can then use `Paths.exists_change` for all four references.
-/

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
  (F₀ : Paths.Frames q₀ (2 * f.π.a) (f.π.A.Point ℂ_[p]) (j + r.level i))

/-- Apply the paired reading at the chosen index. The prescribed scalar endpoints,
moving frames, receiver embedding and representative are kept throughout. -/
def receiverPaths (hm : Odd M) (ht : M • T₀ = 0)
    (h₀ : ∀ a, Assigned (C a) T₀ M (v a))
    {j₀ : e.pkt.point.C.sample.R.reps} (h : AtIndex e sel u ν j₀)
    (n : ℕ) (hl : band.len ≤ j + r.level i) (hb : band.len ≤ (n + 1) * r.level i) :
    Paths q₀ (2 * f.π.a) d :=
  Paths.ofPaired q₀ G _ _ ν (at_index C T₀ v hm ht h₀ h) n hl hb F₀

/-- The common ingress and number of levels and the split root required by
`MarkedWindows.LeafRows.split`. -/
theorem receiverPaths_split (hm : Odd M) (ht : M • T₀ = 0)
    (h₀ : ∀ a, Assigned (C a) T₀ M (v a))
    {j₀ : e.pkt.point.C.sample.R.reps} (h : AtIndex e sel u ν j₀)
    (n : ℕ) (hl : band.len ≤ j + r.level i) (hb : band.len ≤ (n + 1) * r.level i) :
    let z := receiverPaths C T₀ v q₀ G F₀ hm ht h₀ h n hl hb
    z.R = G ∧ z.s = n ∧ z.c.path.root = z.r.path.root :=
  Paths.ofPaired_split q₀ G _ _ ν (at_index C T₀ v hm ht h₀ h) n hl hb F₀

section Cloud

variable {ι : Type} (Q : EndpointFlags.Cloud layout band code a ι)
  (P₁ U₁ V₁ : AddAut (Columns Z.moving.α band))
  (A : Marking.Basis (2 * f.π.a) (2 ^ (j + r.level i)) (f.π.A.Point ℂ_[p]))
  (B₀ : Marking.Basis (2 * f.π.a) (2 ^ band.len) (f.π.A.Point ℂ_[p]))
  (τ : ∀ z, TorusActions.Endpoint (2 ^ band.len) (Q.data z).final.start)

/-- Make the paths for a whole row. The common, arc and reference moving frames and the
cycle bases are fixed across the cloud. The reference torus marking is evaluated at the
scalar starting point of each run. -/
def receiverCloud (hm : Odd M) (ht : M • T₀ = 0)
    (h₀ : ∀ a, Assigned (C a) T₀ M (v a))
    {j₀ : e.pkt.point.C.sample.R.reps} (h : AtIndex e sel u ν j₀)
    (n : ℕ) (hl : band.len ≤ j + r.level i) (hb : band.len ≤ (n + 1) * r.level i) :
    ∀ z, Paths (Q.data z) (2 * f.π.a) d :=
  fun z => receiverPaths C T₀ v (Q.data z) G ⟨P₁, U₁, V₁, A, B₀, τ z⟩ hm ht h₀ h n hl hb

/-- At every cloud index the paths split at the prescribed ingress with the same number
of digit levels. The same raw moving change induces the input permutation everywhere. -/
theorem receiverCloud_spec (hm : Odd M) (ht : M • T₀ = 0)
    (h₀ : ∀ a, Assigned (C a) T₀ M (v a))
    {j₀ : e.pkt.point.C.sample.R.reps} (h : AtIndex e sel u ν j₀)
    (n : ℕ) (hl : band.len ≤ j + r.level i) (hb : band.len ≤ (n + 1) * r.level i) (z : ι) :
    let y := receiverCloud C T₀ v G Q P₁ U₁ V₁ A B₀ τ hm ht h₀ h n hl hb z
    (y.R = G ∧ y.s = n ∧ y.c.path.root = y.r.path.root) ∧
      y.input = (Q.data z).indices.move (P₁.symm.trans U₁) :=
  ⟨receiverPaths_split C T₀ v (Q.data z) G ⟨P₁, U₁, V₁, A, B₀, τ z⟩ hm ht h₀ h n hl hb,
    rfl⟩

end Cloud

end
end SectionConjecture.LogBound.PathReadings
