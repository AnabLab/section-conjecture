import SectionConjecture.LogBound.SignedSamples.Pair

/-!
# Four payments for a common comparison

Section 23.8, (22.2) and (23.1). Each target is shared across places.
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

/-- The two matched programs for a single threshold in one
order of the operands. Either sign can use its own request. -/
structure Four (n j : ℕ) where
  plus : Match w P d v pool n j
  minus : Match w P d v pool n j

namespace Four

variable {w P d v pool} (T : Four w P d v pool n j)

/-- The actual four comparisons, two for each sign. -/
def tests : Fin 4 → Entry (P.draw w d v R n) :=
  ![T.plus.localRow R, T.plus.complex R, T.minus.localRow R, T.minus.complex R]

/-- The two forms and temperatures meet the common budget. -/
def Fits (e : Envelope) (M α σ : ℝ) : Prop :=
  Common w P e M σ T.plus.forms ∧ v.weight T.plus.u ≤ (r.round.k i : ℝ) ^ α ∧
  Common w P e M σ T.minus.forms ∧ v.weight T.minus.u ≤ (r.round.k i : ℝ) ^ α

/-- Each of the four comparisons has a price on the original
packet without imposing any success condition. -/
theorem priced {e : Envelope} {M α σ : ℝ} (hf : T.Fits e M α σ) (q : Fin 4) :
    CostedLists.Priced w P d v R pool e M α σ n j (T.tests R q) := by
  obtain ⟨hp, hv, hm, hu⟩ := hf
  obtain ⟨hc, hl⟩ := T.plus.priced R hp hv
  obtain ⟨hc', hl'⟩ := T.minus.priced R hm hu
  fin_cases q
  · exact hl
  · exact hc
  · exact hl'
  · exact hc'

/-- Match raw volumes at the actual split point and restore
the row weights for a common test. -/
def Reads (Rp Rc W₀ A : ℝ) (b : Signed.Block h) : Prop :=
  T.plus.Reads R z Rp Rc b.receiver.plus b.source.plus b.E ∧
  T.minus.Reads R z Rp Rc b.receiver.minus b.source.minus b.F ∧
  5 * W₀ ≤ A * (T.plus.forms z.1.1.2.1).Z ∧
  5 * W₀ ≤ A * (T.minus.forms z.1.1.2.1).Z

/-- Complete registration for all tests other than H, in any
larger list containing these four rows. -/
theorem paid {a : LogBound.Test} (ha : a ≠ .H) {Rp Rc : ℝ} {b : Signed.Block h}
    (hs : ∀ q, ∃ i, rows i = T.tests R q) (hr : T.Reads R z Rp Rc W₀ A b) :
    Planning.Entries b Rp Rc a (Paid rows z W₀ A) := by
  obtain ⟨ip, hp⟩ := hs 0
  obtain ⟨ic, hc⟩ := hs 1
  obtain ⟨im, hm⟩ := hs 2
  obtain ⟨iz, hz⟩ := hs 3
  obtain ⟨r₁, r₂, w₁, w₂⟩ := hr
  obtain ⟨h₁, h₂⟩ := T.plus.paid R rows z r₁ ip ic hp hc w₁
  obtain ⟨h₃, h₄⟩ := T.minus.paid R rows z r₂ im iz hm hz w₂
  simp only [Planning.Entries, ite_eq_right ha]
  exact ⟨h₁, h₂, h₃, h₄⟩

end Four

end
end SectionConjecture.LogBound.SignedSamples
