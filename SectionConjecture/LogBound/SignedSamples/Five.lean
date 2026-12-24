import SectionConjecture.LogBound.SignedSamples.Lead
import SectionConjecture.LogBound.SignedSamples.Loss

/-!
# The five payments for the H comparison

Lemma 22.4, (23.1)–(23.3) and §23.8 on one marked sample.
-/

namespace SectionConjecture.LogBound.SignedSamples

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
open Flags
variable {N h : ℕ} (rows : Fin N → Entry (P.draw w d v R n))
  (z : v.Point p P.Label (Request (2 * f.π.a) d) n) {W₀ A : ℝ}

variable [HasFullValueGroup] (pool : Fountain p)

/-- The same test is used for both negative matched volumes.
The extra loss compares its complex value to the arc value. -/
structure Five (n j : ℕ) (α σ : ℝ) where
  lead : Lead w P v n j α σ
  loss : Loss w P v R n
  internal : Match w P d v pool n j

namespace Five

variable {w P d v R pool} {α σ : ℝ} (T : Five w P d v R pool n j α σ)

/-- Registration in the exact order of the five terms of H. -/
def tests : Fin 5 → Entry (P.draw w d v R n) :=
  ![T.lead.upper d R, T.lead.complex d R, T.loss.row d,
    T.internal.complex R, T.internal.localRow R]

/-- The five tests need one height bound on each presentation,
one specialized charge and a trace bound at the fixed region. -/
def Fits (e : Envelope) (M : ℝ) : Prop :=
  ComplexArc w P e M α σ T.lead.forms ∧
  PriceBounds.Size (r.round.k i) σ e.F e.C e.degree T.lead.count T.lead.Z T.lead.rate ∧
  T.loss.Fits e σ ∧ Common w P e M σ T.internal.forms ∧
  v.weight T.internal.u ≤ (r.round.k i : ℝ) ^ α

/-- Each entry belongs to the permitted list on the same
packet, with the same offset and choice of exponents. -/
theorem priced {e : Envelope} {M : ℝ} (hf : T.Fits e M) (q : Fin 5) :
    CostedLists.Priced w P d v R pool e M α σ n j (T.tests q) := by
  obtain ⟨hc, hu, hl, hm, hw⟩ := hf
  obtain ⟨hp, ha⟩ := T.lead.priced d R pool hc hu
  obtain ⟨hs, ht⟩ := T.internal.priced R hm hw
  fin_cases q
  · exact hp
  · exact ha
  · exact T.loss.priced d pool M α j hl
  · exact hs
  · exact ht

/-- Only the two full-list identifications are needed for the
negative arc term. The common internal list is shared by the
trace and the matched test. -/
def Reads (Rp Rc W₀ A : ℝ) (b : Signed.Block h) : Prop :=
  T.lead.Reads d R z Rp Rc b.receiver.plus b.source.plus b.E ∧
  T.loss.Reads d z Rc b.source.minus b.internal ∧
  T.internal.Reads R z Rp Rc b.receiver.minus b.internal b.F ∧
  0 < W₀ ∧ 5 * W₀ ≤ A * T.lead.Z ∧
  5 * W₀ ≤ A * (T.lead.forms z.1.1.2.1).Z ∧
  5 * W₀ ≤ A * T.loss.Z ∧
  5 * W₀ ≤ A * (T.internal.forms z.1.1.2.1).Z

/-- Complete registration for H. Both one-sided terms have
the required direction, including the subtracted row. -/
theorem paid {Rp Rc : ℝ} {b : Signed.Block h}
    (hs : ∀ q, ∃ i, rows i = T.tests q) (hr : T.Reads z Rp Rc W₀ A b) :
    Planning.Entries b Rp Rc .H (Paid rows z W₀ A) := by
  obtain ⟨ip, hp⟩ := hs 0
  obtain ⟨ic, hc⟩ := hs 1
  obtain ⟨it, ht⟩ := hs 2
  obtain ⟨im, hm⟩ := hs 3
  obtain ⟨iz, hz⟩ := hs 4
  obtain ⟨r₁, r₂, r₃, w₀, w₁, w₂, w₃, w₄⟩ := hr
  obtain ⟨h₁, h₂⟩ := T.lead.paid d R rows z r₁ ip ic hp hc w₀ w₁ w₂
  have h₃ := T.loss.paid d rows z r₂ it ht w₀ w₃
  obtain ⟨h₅, h₄⟩ := T.internal.paid R rows z r₃ iz im hz hm w₄
  simp only [Planning.Entries, ite_true]
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

end Five

end
end SectionConjecture.LogBound.SignedSamples
