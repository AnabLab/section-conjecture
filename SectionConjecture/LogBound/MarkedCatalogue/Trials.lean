import SectionConjecture.LogBound.MarkedCatalogue.Display
import SectionConjecture.LogBound.MarkedCatalogue.Addresses

/-!
# Match the arithmetic observations to every threshold

Section 23.8 and Theorem 19.1. Use the original sequence and joint cloud.
-/

namespace SectionConjecture.LogBound.MarkedCatalogue

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  (P : Packet r E D B W t i w.q)
  (d : ℕ) (v : RowLaws.Parameters) (R : Roof qbar Set.univ)

attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PriceRows
attribute [local instance] Observation.space JointPlan.Source.finite

variable {n j : ℕ}

open TraceRows
open PadicSchanuel.LocalWeights VolumeComparison.PriceSelection CostedLists Volume
open Flags SignedSamples RowAssembly
variable [HasFullValueGroup] {pool : Fountain p} {D₀ : ℕ}

open Scales RowExtension

variable {w P d v R} {e : Envelope} {M : ℝ}

variable {N h : ℕ} {a : Cloud w P d v R N} {T : Series w P d v R pool D₀}

open Construction Planning OperandTests
variable (V : Table a T)
  {k₀ : LogBound.Test} {Rp Rc W₀ σ : ℝ}
  {I : Type} {F : I → Decay} {τ : Thresholds F σ} {sel : ℕ → ℕ}
  {u : ((augmented a T).batch.stage.T.retain sel).experiment.Outcome}
  {j₀ : ℕ} {S : Signed.Trials h τ}

/-- At a successful point a report is identified by its stated
parameters and the actual value of the original reading. -/
def Table.Sees {z : v.Point p P.Label (Request (2 * f.π.a) d) n}
    (hz : Success a T j z) (k₀ : LogBound.Test) (q Rp Rc W₀ A : ℝ)
    (b : Signed.Block h) : Prop :=
  ∃ x : V.I j n, ∃ hl : V.len j n x = h,
    let s := V.data j n x
    s.test = k₀ ∧ s.strike = q ∧ s.Rp = Rp ∧ s.Rc = Rc ∧
      s.weight = W₀ ∧ s.allowance ≤ A ∧ (hl ▸ s.see z hz) = b

/-- Turn the raw equality into an actual entry with the
correct test and length in the joint catalogue. -/
theorem Table.entry {z : v.Point p P.Label (Request (2 * f.π.a) d) n}
    {hz : Success a T j z} {q A : ℝ} {b : Signed.Block h}
    (hs : V.Sees hz k₀ q Rp Rc W₀ A b) :
    ∃ y : Probe (augmented a T).batch.stage.setup j n h,
      ⟨h, y⟩ ∈ V.reports.book.entries j n ∧ y.a = k₀ ∧ y.q = q ∧
      y.Rp = Rp ∧ y.Rc = Rc ∧ y.weight = W₀ ∧ y.allowance ≤ A ∧ y.read z = b := by
  obtain ⟨x, hl, ht, hq, hp, hc, hw, ha, he⟩ := hs
  subst h
  exact ⟨(V.data j n x).observation.report.probe, ⟨x, rfl⟩, ht, hq, hp, hc, hw, ha,
    ((V.data j n x).report_eq hz).trans he⟩

/-- Retained rotations are successful on this very cloud. -/
theorem success {l : ℕ} (ho : u.ok j l j₀) :
    Success a T j (n := sel (u.index l))
      (sample (augmented a T).batch.stage.setup sel u l j₀) :=
  (augmented a T).accepted sel u ho

/-- Only those cloud indices which are actually used have to
match the observations at the selected rotation. -/
def Table.Displays (sel : ℕ → ℕ)
    (u : ((augmented a T).batch.stage.T.retain sel).experiment.Outcome)
    (j j₀ : ℕ) (k₀ : LogBound.Test) (Rp Rc : ℝ) (S : Signed.Trials h τ) : Prop :=
  ∀ᶠ l in u.cloud, ∀ ho : u.ok j l j₀, ∀ q : τ.mesh.Q,
    V.Sees (success ho) k₀ q.val Rp Rc (S.weight q) τ.allowance (S.block q l)

/-- All the charges of the resulting trials are registered on
the original marked rotations. -/
theorem Table.uses (hs : V.Displays sel u j j₀ k₀ Rp Rc S) :
    Uses V.reports.book sel u j j₀ k₀ Rp Rc S := by
  filter_upwards [hs] with l hl ho q
  exact V.entry (hl ho q)

/-- Addresses and exact trial values on one tail, before
any choice of specializations. -/
theorem Table.lookup (hs : V.Displays sel u j j₀ k₀ Rp Rc S)
    (hw : ∀ q, S.weight q = W₀) :
    ∃ f : Lookup V.reports sel u j j₀ k₀ h Rp Rc W₀ τ, ∀ᶠ l in u.cloud,
      u.ok j l j₀ → ∀ q, f.block q l = S.block q l :=
  addresses hw (V.uses hs)

end
end SectionConjecture.LogBound.MarkedCatalogue
