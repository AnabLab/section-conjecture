import SectionConjecture.LogBound.PathReadings.ReceiverPaths
import SectionConjecture.LogBound.MarkedWindows.LeafAssembly
import SectionConjecture.LogBound.Markings.Transport

/-!
# The receiver markings on the actual data

Row F2 of #2098 (part of #2101): the frames of `EndpointFlags.Paths.Frames`, the receiver
paths of `PathReadings.receiverCloud` and the paths of a `MarkedWindows.LeafMarking`, with
all the choices of Lemma `lem:nominated` (`trmark.tex`, lines 338–419) made.

* The nominated moving frames are free choices at finitely many points ("Choose nominated
  frames on the unreduced moving wires at these finitely many points"); they stay parameters.
* "For both lists choose bases of cycles": the arc basis is a basis of the torsion of the
  abelian variety at the long level (`Marking.Basis.exists_for`), and the reference basis is
  its restriction to the band, so that both lists use the same cycles.
* "Always use the same root for the same coordinate appearing in `D_M` and `D_S`, and the same
  generator": the reference torus marking is the common one of the shared scalar calculation.
* The paired reading is `PathReadings.at_index`, on the marks of `assign_all` and an index of
  `MarkedLimits.realized`.

Main declarations:

* `EndpointFlags.Paths.Frames.ofBasis`, `Frames.exists_actual`: frames at the receiver.
* `PathReadings.arcBasis`, `PathReadings.actualCloud`: the receiver paths of a whole row.
* `PathReadings.leafMarking`: a leaf marking whose paths are the receiver paths.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.EndpointFlags.Paths

noncomputable section

open SAV OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Flags DigitBlocks ScalarCopy Ranks Realization MarkedWires ShortTranslations
open FlagChanges PolyAction PolynomialFrames RegisterMatch JointFlags NominatedFrames
open OAI.NumberTheory.Transcendence.PadicSchanuel
open TerminalFrames LocalWeights

variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}
  {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ} [HasFullValueGroup]
  {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}
  {h l : ℕ} {A : Type} [AddCommGroup A]

omit [HasFullValueGroup] in
/-- The band divides the long level. -/
theorem band_dvd (hl : K.len ≤ l) : 2 ^ l = 2 ^ (l - K.len) * 2 ^ K.len := by
  rw [← pow_add, Nat.sub_add_cancel hl]

/-- **Frames at the receiver** (`lem:nominated`) from the nominated moving frames and one
cycle basis at the long level: the reference basis is its restriction to the band, and the
reference torus marking is the common one of the shared scalar calculation. -/
def Frames.ofBasis (q : Shared b K C i) (P₁ U₁ V₁ : AddAut (Columns Z.moving.α K))
    (B : Marking.Basis h (2 ^ l) A) (hl : K.len ≤ l) : Frames q h A l where
  common := P₁
  arc := U₁
  reference := V₁
  arcBasis := B
  referenceBasis := B.restrict (band_dvd hl) (by positivity) (by positivity)
  torus := q.common

/-- **Frames at the receiver exist on the actual data**: for the points of an abelian variety
over any algebraically closed field, with cycles of rank twice the dimension, and for any
nominated moving frames. -/
theorem Frames.exists_actual (q : Shared b K C i) (P₁ U₁ V₁ : AddAut (Columns Z.moving.α K))
    {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k] (G : AbVar k) (F : Type)
    [Field F] [Algebra k F] [IsAlgClosed F] {a : ℕ}
    (ha : topologicalKrullDim G.sch.left = (a : WithBot ℕ∞)) (hl : K.len ≤ l) :
    ∃ Fr : Frames q (2 * a) (G.Point F) l, Fr.common = P₁ ∧ Fr.arc = U₁ ∧
      Fr.reference = V₁ ∧ Fr.torus = q.common ∧
      Fr.referenceBasis = Fr.arcBasis.restrict (band_dvd hl) (by positivity) (by positivity) := by
  obtain ⟨B⟩ := Marking.Basis.exists_for G F ha (n := 2 ^ l) (by positivity)
  exact ⟨Frames.ofBasis q P₁ U₁ V₁ B hl, rfl, rfl, rfl, rfl, rfl⟩

end

end SectionConjecture.LogBound.EndpointFlags.Paths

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

/-- **The cycle basis of the receiver** at the long level: a basis of the `2 ^ (j + l_i)`-torsion
of `f.π.A` over `ℂ_[p]` ("For both lists choose bases of cycles", `trmark.tex` 385–387). -/
def arcBasis (j : ℕ) : Marking.Basis (2 * f.π.a) (2 ^ (j + r.level i)) (f.π.A.Point ℂ_[p]) :=
  (Marking.Basis.exists_for f.π.A ℂ_[p] f.π.dim (by positivity)).some

section Cloud

variable {ι : Type} (Q : EndpointFlags.Cloud layout band code a ι)
  (P₁ U₁ V₁ : AddAut (Columns Z.moving.α band))

/-- **The receiver paths of a row on the actual data** (F2 of #2098): `receiverCloud` with the
cycle basis `arcBasis`, its restriction to the band as reference basis, and the common torus
marking of each run as reference torus marking (`trmark.tex` 385–394). -/
def actualCloud (hm : Odd M) (ht : M • T₀ = 0)
    (h₀ : ∀ a, Assigned (C a) T₀ M (v a))
    {j₀ : e.pkt.point.C.sample.R.reps} (h : AtIndex e sel u ν j₀)
    (n : ℕ) (hl : band.len ≤ j + r.level i) (hb : band.len ≤ (n + 1) * r.level i) :
    ∀ z, Paths (Q.data z) (2 * f.π.a) d :=
  receiverCloud C T₀ v G Q P₁ U₁ V₁ (arcBasis j)
    ((arcBasis j).restrict (Paths.band_dvd hl) (by positivity) (by positivity))
    (fun z => (Q.data z).common) hm ht h₀ h n hl hb

/-- The receiver paths at each index are the paired paths in the frames `Frames.ofBasis`. -/
theorem actualCloud_eq (hm : Odd M) (ht : M • T₀ = 0)
    (h₀ : ∀ a, Assigned (C a) T₀ M (v a))
    {j₀ : e.pkt.point.C.sample.R.reps} (h : AtIndex e sel u ν j₀)
    (n : ℕ) (hl : band.len ≤ j + r.level i) (hb : band.len ≤ (n + 1) * r.level i) (z : ι) :
    actualCloud C T₀ v G Q P₁ U₁ V₁ hm ht h₀ h n hl hb z =
      receiverPaths C T₀ v (Q.data z) G
        (Paths.Frames.ofBasis (Q.data z) P₁ U₁ V₁ (arcBasis j) hl) hm ht h₀ h n hl hb :=
  rfl

/-- The receiver paths split at the ingress `G` with `n` digit levels and one root at every
index, and the input permutation is the same raw moving change everywhere. -/
theorem actualCloud_spec (hm : Odd M) (ht : M • T₀ = 0)
    (h₀ : ∀ a, Assigned (C a) T₀ M (v a))
    {j₀ : e.pkt.point.C.sample.R.reps} (h : AtIndex e sel u ν j₀)
    (n : ℕ) (hl : band.len ≤ j + r.level i) (hb : band.len ≤ (n + 1) * r.level i) (z : ι) :
    let y := actualCloud C T₀ v G Q P₁ U₁ V₁ hm ht h₀ h n hl hb z
    (y.R = G ∧ y.s = n ∧ y.c.path.root = y.r.path.root) ∧
      y.input = (Q.data z).indices.move (P₁.symm.trans U₁) :=
  receiverCloud_spec C T₀ v G Q P₁ U₁ V₁ _ _ _ hm ht h₀ h n hl hb z

end Cloud

section Leaf

open MarkedWindows TorusActions FourierFrames OrderedBounds
open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice
open PadicSchanuel.LatticeGeometry OAI.Analysis FrequencySlots
open scoped ValuedScan
open Schanuel.Window (belt)
open Schanuel.Circuit ValuedAction PhysicalWindows Schanuel.Pairing

local instance : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

/-- **A leaf marking with the receiver paths** (F2 of #2098, for `LeafRows.ofMarkings`): the
paths at every index of the cloud of the scalar runs are `actualCloud`, so `split` holds at the
ingress `G` with `n` digit levels at every index. The scalar runs, cutoffs, cost bound,
frequency, common reset, leaf gates and points are not path data and stay inputs. -/
def leafMarking {Pw : ℕ} [NeZero Pw] {β : ChargeScale ℕ} {sd : ℕ → Side}
    {pr : ∀ j, NonarchimedeanPrice ℂ (β.t j)} {lv : ℕ} {τc : ℕ → ℕ} {L : Type}
    (runs : ℕ → ScalarRun layout band code a) (first second : ℕ → ℕ+)
    (P₁ U₁ V₁ : AddAut (Columns Z.moving.α band))
    (hm : Odd M) (ht : M • T₀ = 0) (h₀ : ∀ a, Assigned (C a) T₀ M (v a))
    {j₀ : e.pkt.point.C.sample.R.reps} (h : AtIndex e sel u ν j₀)
    (n : ℕ) (hl : band.len ≤ j + r.level i) (hb : band.len ≤ (n + 1) * r.level i)
    (cost : OrderedBounds.Fits (β.envₚ sd pr) (ScalarRun.cloud runs τc lv first second).cost)
    (freq : ℕ → ℕ) [∀ k, NeZero (freq k)]
    (reset : Gate (β.envₚ sd pr) (active (ScalarRun.cloud runs τc lv first second)))
    (gates : L → Gate (β.envₚ sd pr)
      ((belt Pw freq).prod (active (ScalarRun.cloud runs τc lv first second))))
    (point : L → ValuedOriginComponent (β.envₚ sd pr)
      ((belt Pw freq).prod (active (ScalarRun.cloud runs τc lv first second)))) :
    LeafMarking layout band code a Pw β sd pr G n lv τc L where
  runs := runs
  first := first
  second := second
  paths := actualCloud C T₀ v G (ScalarRun.cloud runs τc lv first second) P₁ U₁ V₁
    hm ht h₀ h n hl hb
  split := .of_forall fun k =>
    (actualCloud_spec C T₀ v G (ScalarRun.cloud runs τc lv first second) P₁ U₁ V₁
      hm ht h₀ h n hl hb k).1
  cost := cost
  m := freq
  reset := reset
  U := gates
  point := point

end Leaf

end
end SectionConjecture.LogBound.PathReadings
