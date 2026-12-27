import SectionConjecture.LogBound.TorusLevels.WitnessAxes
import SectionConjecture.LogBound.TorusLevels.MarkedLabels

/-!
# Time, errors and common axes on a collected pair

Trchoice 407–425. Use the two coordinate lists of one allocation even
when each entry already contains its Fourier pump. The complement of
the time and error variables is exactly the ordinary summand. Identify
it with the same slots on the internal bank.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section


open OAI.NumberTheory.Transcendence
open PeriodBounds ExactCosts Arith VolumeComparison
open PadicSchanuel.LocalWeights Schanuel.Presentation
open scoped EmbeddingLaw OAI.Analysis.Harmonic
open Flags Flags.PhaseTests PeriodBoxes Sampling

namespace MarkedCatalogue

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

variable [Algebra f.π.F ℂ]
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
attribute [local instance] MarkedRows.field MarkedRows.number MarkedRows.fintype

variable {w P d v R} [HasFullValueGroup]
  {z : v.Point p P.Label (Request (2 * f.π.a) d) n}
  {M H : ℕ} {q A : ℝ}

open PriceBounds MarkedRows
attribute [local instance] Suite.field Suite.number Suite.finite Suite.rows Suite.cols
  Suite.inhabited
variable {env : Envelope} {δ C : ℝ} {Q : Finset ℚ}

open Construction Planning OperandTests

open VolumeComparison.Puiseux FullRows
open scoped Classical

variable {h len N : ℕ}

variable (g : FiveData w P v R n j h q A)
    (ν : Request (2 * f.π.a) d) (hb : 3 ≤ n) (pool : Fountain p)
    (block : MarkedRows (P.two w) n j len q (v.ordinary + v.privateDim))
    (ρ : LocalSplitting.RootData p)
    (hw : v.weight g.u = (r.round.k i : ℝ) ^ g.α)
    (gates : block.LeadGates r.window.toBand g.σ g.rate g.count ⟨p, Fact.out⟩ Q C (z.1.1.2.2.2 ν))
    (cover : Hubs.RootCover p (v.ordinary + v.privateDim) N)
    (u : UnitGrid.Torus p N) (value : Fin len → ℝ)


open LocalSplitting OperandSheets OperandSheets.HSlots

variable {Λ : Type} [Fintype Λ] {m₀ : ℕ} {K α' charge : ℝ}
  {al : Allocation (v.ordinary + v.privateDim) 1 Λ m₀ K α' charge} {θ : ℂ_[p]}

omit [HasFullValueGroup] [Fintype Λ] in
/-- Every shared coordinate of the marked gate comes from a unique
ordinary coordinate of the original allocation. -/
theorem FiveData.shared_index {J : Type} (ι : (Option Λ ⊕ J) ≃ block.L)
    (ht : gates.time = ι (.inl none))
    (herr : gates.errors = Set.range fun e => ι (.inl (some e))) (x : gates.Shared) :
    ∃! a, ι (.inr a) = x.1 := by
  obtain ⟨((_ | e) | y), h⟩ := ι.surjective x.1
  · exact (x.2.1 (h.symm.trans ht.symm)).elim
  · exact (x.2.2 ((Set.ext_iff.mp herr _).mpr ⟨e, h⟩)).elim
  · exact ⟨y, h, fun b hb => Sum.inr.inj (ι.injective (hb.trans h.symm))⟩

omit [HasFullValueGroup] in
/-- The axis conditions use the rule time and the same unmodified errors
at every label of the issued instruction. The two orderings can differ. -/
theorem FiveData.collected_axes
    (labels : al.MarkedLabels block (g.internal z.1.1.2.1))
    (ht : gates.time = labels.arc.order (.inl none))
    (herr : gates.errors = Set.range fun e => labels.arc.order (.inl (some e)))
    (hK : K = r.round.k i) (hα : α' = g.α) (hk : 0 < K)
    (hne : θ ≠ 0) (hlo : charge < -Real.log ‖θ‖)
    (hhi : -Real.log ‖θ‖ ≤ charge + 1) (hr : 1 ≤ g.rate)
    {ε bound : ℝ} (hbound : bound ≤ (r.round.k i : ℝ) ^ ε) (ha : 0 ≤ g.α)
    (he : ∀ e, al.axes.S (some e) ≤ bound * K)
    (Bc : Type) [Fintype Bc] [DecidableEq Bc] [DecidableEq Λ] (σ : qbar →+* ℂ_[p])
    (actual trunc : Λ → ℂ_[p]) (z' : Option Λ → ℂ_[p])
    (htime : z' none ^ (al.axes.e none : ℕ) = θ)
    (hroot : ∀ e, z' (some e) ^ (al.axes.e (some e) : ℕ) = actual e - trunc e)
    (hdeep : ∀ e, ‖actual e - trunc e‖ ≤ Real.exp (-((r.round.k i : ℝ) ^ (1 + ε)))) :
    ∃ axis : gates.Shared → (g.internal z.1.1.2.1).L,
      (∀ x, ∃ i, labels.arc.order (.inr i) = x.1 ∧ labels.internal.order i = axis x) ∧
      g.WitnessAxes ν block (RootData.ofArc Bc σ θ al.axes.e actual trunc z' htime hroot) gates
        ⟨fun a => labels.arc.order (.inl a),
          fun _ _ h => Sum.inl.inj (labels.arc.order.injective h)⟩ axis ε bound := by
  subst hK hα
  have time : block.S gates.time / (r.round.k i : ℝ) ^ g.α = charge := by
    rw [ht, labels.arc.depth, Sum.elim_inl, al.time,
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hk _).ne']
  choose f₀ hf using fun x => (g.shared_index ν block gates labels.arc.order ht herr x).exists
  refine ⟨fun x => labels.internal.order (f₀ x), fun x => ⟨f₀ x, hf x, rfl⟩, ht.symm, ?_,
    fun a => labels.arc.degree (.inl a), ?_, ?_, hne, time.trans_le hlo.le,
    ?_, hbound, ha, ?_, ?_⟩
  · rw [herr]
    ext x
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨some e, Option.some_ne_none e, rfl⟩
    · rintro ⟨(_ | e), h, rfl⟩
      · exact (h rfl).elim
      · exact ⟨e, rfl⟩
  · intro x
    exact (labels.internal.degree _).trans
      ((labels.arc.degree (.inr (f₀ x))).symm.trans (congrArg block.e (hf x)))
  · intro x
    exact (labels.internal.depth _).trans
      ((labels.arc.depth (.inr (f₀ x))).symm.trans (congrArg block.S (hf x)))
  · rw [time]
    exact hhi.trans (add_le_add_right hr _)
  · intro x hx
    rw [herr] at hx
    obtain ⟨e, rfl⟩ := hx
    exact (labels.arc.depth (.inl (some e))).trans_le (he e)
  · rintro (_ | e) h
    · exact (h rfl).elim
    · exact hdeep e

end MarkedCatalogue
end
end SectionConjecture.LogBound
