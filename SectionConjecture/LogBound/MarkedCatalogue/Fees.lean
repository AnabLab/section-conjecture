import SectionConjecture.LogBound.MarkedCatalogue.Programs
import SectionConjecture.LogBound.RowExtension.Append

/-!
# Uniform costs of the appended signed rows

Section 23.8. Impose every numerical estimate before drawing the marked label.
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

namespace Programs

variable (T : Programs w P d v R pool D₀ n j)

/-- Bounds required on the original programs. The choice of
exponents can vary from one comparison to another. -/
def Fits (e : Envelope) (M : ℝ) : Prop :=
  (∀ x, ∃ α σ, r.window.admits α σ ∧ (T.common x).Fits e M α σ) ∧
    ∀ y, r.window.admits (T.α y) (T.σ y) ∧ (T.arc y).Fits e M

/-- Convert the original program bounds to prices at every
slot, including in the case of no active programs. -/
theorem priced (hf : T.Fits e M) (q : Fin D₀) :
    ∃ α σ : ℝ, r.window.admits α σ ∧
      CostedLists.Priced w P d v R pool e M α σ n j (T.rows q) := by
  rcases T.portion.cases (pad w P d v R n) q with h | h
  · change T.rows q ∈ Set.range T.test at h
    obtain ⟨a, ha⟩ := h
    rw [← ha]
    rcases a with ⟨x, b⟩ | ⟨y, b⟩
    · obtain ⟨α, σ, h₁, h₂⟩ := hf.1 x
      exact ⟨α, σ, h₁, (T.common x).priced R h₂ b⟩
    · exact ⟨_, _, (hf.2 y).1, (T.arc y).priced (hf.2 y).2 b⟩
  · change T.rows q = pad w P d v R n at h
    rw [h]
    have hu : 0 < r.window.upper := div_pos r.window.gamma.1 (by norm_num)
    have hd : 0 < r.window.δ := div_pos r.window.positive (by norm_num)
    refine ⟨r.window.upper, 1 - r.window.δ, ?_, pad_priced w P d v R pool e M _ _ n j⟩
    exact ⟨⟨by unfold Band.lower; linarith, le_rfl⟩, ⟨le_rfl, by linarith⟩⟩

end Programs

/-- A fixed number of slots for all mesh indices and replicas.
The number of marks inside a program can vary freely. -/
abbrev Series (w : Box f.π.A (2 * f.π.a) U₀) (P : Packet r E D B W t i w.q)
    (d : ℕ) (v : Parameters) (R : Roof qbar Set.univ) (pool : Fountain p) (D₀ : ℕ) :=
  ∀ n j, Programs w P d v R pool D₀ n j

/-- A single eventual bound per replica suffices to append the
tests. It is uniform across the finite list. -/
theorem additional (T : Series w P d v R pool D₀)
    (hf : ∀ j, ∃ M, ∀ᶠ n in atTop, (T n j).Fits e M) :
    Additional (fun n j => (T n j).rows) pool e := by
  intro j q
  obtain ⟨M, hM⟩ := hf j
  exact ⟨M, hM.mono fun n hn => (T n j).priced hn q⟩

end
end SectionConjecture.LogBound.MarkedCatalogue
