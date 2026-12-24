import SectionConjecture.LogBound.MarkedCatalogue.Fees

/-!
# Install the selected arithmetic tests on the same cloud

Section 23.8. Extend a list on one packet and prove membership for every comparison.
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

variable {N h : ℕ} (a : Cloud w P d v R N) (T : Series w P d v R pool D₀)

/-- Put the signed programs on the original draw. This fixes
all the test slots before any label, embedding or price is chosen. -/
def augmented : Cloud w P d v R (N + D₀) :=
  append a (fun n j => (T n j).rows)

/-- The previous costs and geometry remain on this same cloud. -/
theorem budget (ha : Checks a pool e) (hf : ∀ j, ∃ M, ∀ᶠ n in atTop, (T n j).Fits e M) :
    Checks (augmented a T) pool e :=
  checks a _ ha (additional T hf)

/-- Correspondences at a single point. A four- or five-term
program is selected from the prescribed finite family. -/
def Reads (T : Programs w P d v R pool D₀ n j)
    (z : v.Point p P.Label (Request (2 * f.π.a) d) n)
    (k : LogBound.Test) (Rp Rc W₀ A : ℝ) (b : Signed.Block h) : Prop :=
  if k = .H then ∃ y, (T.arc y).Reads z Rp Rc W₀ A b
  else ∃ x, (T.common x).Reads R z Rp Rc W₀ A b

/-- Find the full collection of charges, without requiring
a common ordering of the four or five slots. -/
theorem listed {k₀ : LogBound.Test} {Rp Rc W₀ A : ℝ} {b : Signed.Block h}
    {z : v.Point p P.Label (Request (2 * f.π.a) d) n}
    (hr : Reads (T n j) z k₀ Rp Rc W₀ A b) :
    Listed w P d v R ((augmented a T).rows n j) z pool j k₀ Rp Rc W₀ A b := by
  have ins (x : Fin D₀) :
      (augmented a T).rows n j (Fin.natAdd N x) = (T n j).rows x :=
    right a (fun n j => (T n j).rows) n j x
  simp only [Reads, Listed] at hr ⊢
  split_ifs at hr ⊢
  · obtain ⟨y, hy⟩ := hr
    refine ⟨_, _, (T n j).arc y, ?_, hy⟩
    intro q
    obtain ⟨x, hx⟩ := (T n j).has_arc y q
    exact ⟨_, (ins x).trans hx⟩
  · obtain ⟨x, hx⟩ := hr
    refine ⟨(T n j).common x, ?_, hx⟩
    intro q
    obtain ⟨y, hy⟩ := (T n j).has_common x q
    exact ⟨_, (ins y).trans hy⟩

end
end SectionConjecture.LogBound.MarkedCatalogue
