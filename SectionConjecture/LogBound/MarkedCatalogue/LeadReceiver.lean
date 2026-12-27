import SectionConjecture.LogBound.FullRows.PositiveAt
import SectionConjecture.LogBound.MarkedCatalogue.Trials
import SectionConjecture.LogBound.SignedSamples.LeadPrice

/-!
# The specialized H bound at an issued position

Equation (23.3), Lemma 22.4 and §23.8. The embedding, price at the selected
level, and label all come from one successful draw. Compare the actual tuple
to the positive part of the report at that very position. Both renumbering
and change of scale are those of the marked table.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds ExactCosts Arith VolumeComparison
open PadicSchanuel.LocalWeights Schanuel.Presentation
open scoped EmbeddingLaw OAI.Analysis.Harmonic
open Flags Flags.PhaseTests PeriodBoxes Sampling

namespace RowLaws.Parameters

variable {p : ℕ} [Fact p.Prime] {r : Roof qbar Set.univ} {θ θ' : ℝ}

/-- Rewrite the temperature of the already sampled price. -/
def atCharge (π : NonarchimedeanPrice ℂ_[p] θ) (he : θ = θ') :
    NonarchimedeanPrice ℂ_[p] θ' := he ▸ π

theorem atCharge_bounds {τ : qbar →+* ℂ_[p]} {π : NonarchimedeanPrice ℂ_[p] θ}
    (h : ExactCosts.PriceBounds r.bench (JointSampling.prime p) τ π) (he : θ = θ') :
    ExactCosts.PriceBounds r.bench (JointSampling.prime p) τ (atCharge π he) := by
  subst θ'
  exact h

end RowLaws.Parameters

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
attribute [local instance] MarkedRows.field MarkedRows.number MarkedRows.fintype

variable {w P d v R} [HasFullValueGroup] {pool : Fountain p}
  {z : v.Point p P.Label (Request (2 * f.π.a) d) n}
  {box : DenseValueField} {L : LocalPriceExtension p} {M H : ℕ} {q A : ℝ}

namespace FiveData

/-- Specialization of a lead block at the chosen receiver of the request.
The estimates refer to the selected label and its actual embedding. -/
structure Receiver (g : FiveData w P v R n j H q A) (ν : Request (2 * f.π.a) d)
    (z : v.Point p P.Label (Request (2 * f.π.a) d) n) (box : DenseValueField)
    (L : LocalPriceExtension p) (M : ℕ) where
  level : v.Λ
  charge : v.charge n level = (r.round.k i : ℝ) ^ g.α * tick n
  cost : (g.lead z.1.1.2.1).LeadPrice (p := ⟨p, Fact.out⟩) r.window.toBand
    g.α g.σ g.rate g.count g.Z (z.1.1.2.2.2 ν)
  values : cost.Tuple box L M

namespace Receiver

variable {g : FiveData w P v R n j H q A} {ν : Request (2 * f.π.a) d}
  (X : g.Receiver ν z box L M)

/-- Hub limits at the chosen units, using the charge at the registered level. -/
def actual (u : UnitGrid.Torus p M) (l : Fin H) : ℝ :=
  X.values.actual (Parameters.atCharge (decode _ (z.1.2.2 ν X.level)) X.charge) u l

omit [NumberField f.π.F] in
/-- The cap of the original positive reading bounds all these hub limits.
Here the prescribed receiver scale is the scale at which the cap was formed. -/
theorem upper [CompleteSpace SpreadDescent] (hg : v.Good R n (P.Valid w d) z)
    (hb : 3 ≤ n) (pool : Fountain p) (u : UnitGrid.Torus p M) (l : Fin H) :
    X.actual u l ≤
      ((g.five d pool ν hb).see z (h := H) (fun _ => rfl) (fun _ => rfl)
        g.loss_len (units (P.two w) n j).R (units (P.two w) n j).R).receiver.plus l := by
  have hπ := Parameters.atCharge_bounds ((v.bounds R n (P.Valid w d) hg).2 ν X.level) X.charge
  have hu := X.values.actual_le _ hπ u l
  have hR := (units (P.two w) n j).R_pos
  change _ ≤ (units (P.two w) n j).R * (_ / (units (P.two w) n j).R)
  rw [mul_div_cancel₀ _ hR.ne']
  exact hu

end Receiver
end FiveData

namespace Prescribed

variable {D₀ N : ℕ} {ρ : Prescribed w P d v R D₀} {a : RowAssembly.Cloud w P d v R N}
  {hr : ρ.LossReads pool a}

/-- At a successful index, every strike and either order of H use the lead
of the report at their own key. The tuple may be chosen after the report. -/
theorem upper_at_key [CompleteSpace SpreadDescent]
    {e : {_e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // ρ.start j ≤ n}}
    (he : e.1.test = .H) (hz : Success a (ρ.series pool) j z)
    (X : (ρ.five n j e.2 e.1 he).Receiver e.1.ν z box L M)
    (u : UnitGrid.Torus p M) (l : Fin (ρ.len n j e.1.ν)) :
    X.actual u l ≤
      ((((ρ.table pool a hr).data j n e).observation.report.probe.read z).receiver.plus l) := by
  rw [Reading.report_eq _ hz, table_data_of_eq ρ hr e he]
  exact X.upper hz.1 ((ρ.three j).trans e.2) pool u l

open Construction Planning OperandTests

/-- Identification of one of the positive readings with its registered
entry and its compiled receiver at the tuple. The first equality uses the
issued report. The second is the row identity of
`FullRows.compiled_plus_eq_marked`, with the same renumbering as the first.
This condition contains no inequality on the value of either row. -/
def AtLead (ρ : Prescribed w P d v R D₀) (hr : ρ.LossReads pool a)
    (j : ℕ) (z : v.Point p P.Label (Request (2 * f.π.a) d) n) (ν : Request (2 * f.π.a) d)
    (strike : ℝ) (b₀ : Signed.Block H) (y : Terms H) (u : UnitGrid.Torus p M) : Prop :=
  ∃ (e : {_e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // ρ.start j ≤ n}) (he : e.1.test = .H),
    e.1.ν = ν ∧ (e.1.strike : ℝ) = strike ∧
    ∃ (hl : ρ.len n j e.1.ν = H) (box : DenseValueField) (L : LocalPriceExtension p)
      (X : (ρ.five n j e.2 e.1 he).Receiver e.1.ν z box L M),
      b₀ = hl ▸ ((ρ.table pool a hr).data j n e).observation.report.probe.read z ∧
      ∀ l, y.plus (finCongr hl l) = X.actual u l

/-- Recover the receiver identification at a given key from the positive
compiled windows. Each window may have its own bank, scores and flag. They
all evaluate at one tuple, using the same physical depth and charge.
Use `FullRows.compiled_positiveAt` for the window hypothesis. -/
theorem AtLead.of_compiled
    (e : {_e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // ρ.start j ≤ n}) (he : e.1.test = .H)
    (hl : ρ.len n j e.1.ν = H) {b₀ : Signed.Block H} {y : Terms H} (u : UnitGrid.Torus p M)
    (hb : b₀ = hl ▸ ((ρ.table pool a hr).data j n e).observation.report.probe.read z)
    (level : v.Λ) :
    let g := ρ.five n j e.2 e.1 he
    let m := g.lead z.1.1.2.1
    let τ := z.1.1.2.2.2 e.1.ν
    ∀ (hc : v.charge n level = (r.round.k i : ℝ) ^ g.α * tick n)
      (c : m.LeadPrice (p := ⟨p, Fact.out⟩) r.window.toBand g.α g.σ g.rate g.count g.Z τ)
      (x : m.L → ℂ_[p]) (_hx : ∀ l, ‖x l‖ = Puiseux.rad m.e c.depthsAt l)
      (wind : m.L → ℕ) (slot : m.L → Fin M),
      (∀ l, (m.rows l).PositiveAt ((units (P.two w) n j).R * e.1.strike) box L
        (τ.comp m.ι) x wind slot (Parameters.atCharge (decode _ (z.1.2.2 e.1.ν level)) hc)
        u (y.plus (finCongr hl l))) →
      ρ.AtLead hr j z e.1.ν e.1.strike b₀ y u := by
  intro g m τ hc cost x hx wind slot hrow
  unfold FullRows.RowData.PositiveAt at hrow
  choose flag w₀ hn hw using hrow
  let vals : cost.Tuple box L M :=
    ⟨x, hx, wind, slot, flag, w₀, hn, fun l => (hw l).1⟩
  exact ⟨e, he, rfl, rfl, hl, box, L, ⟨level, hc, cost, vals⟩, hb, fun l => (hw l).2⟩

/-- Eliminate the length transport at the level of entire blocks. -/
theorem AtLead.le [CompleteSpace SpreadDescent] {ν : Request (2 * f.π.a) d}
    {strike : ℝ} {b₀ : Signed.Block H} {y : Terms H} {u : UnitGrid.Torus p M}
    (h : ρ.AtLead hr j z ν strike b₀ y u) (hz : Success a (ρ.series pool) j z) (l : Fin H) :
    y.plus l ≤ b₀.receiver.plus l := by
  obtain ⟨e, he, _, _, hl, box, L, X, rfl, hX⟩ := h
  subst H
  exact (hX l).le.trans (upper_at_key (hr := hr) he hz X u l)

variable {sel : ℕ → ℕ}
  {O : ((augmented a (ρ.series pool)).batch.stage.T.retain sel).experiment.Outcome}

/-- Equation (23.3) at every strike of a fixed order, on a single retained
cloud. The hypothesis records the actual positive row identifications
at success. `success` supplies the bench bounds there. No estimate on the
complement is required by `ValuedWindow.Rows.upper`. -/
theorem upper_cloud [CompleteSpace SpreadDescent]
    {I : Type} {strike : I → ℝ} {ν : Request (2 * f.π.a) d} {j₀ : ℕ}
    {b₀ : I → ℕ → Signed.Block H} {actual : I → ℕ → Terms H}
    {m₀ : ℕ → ℕ} (u : ∀ i, UnitGrid.Torus p (m₀ i))
    (h : ∀ᶠ i in O.cloud, O.ok j i j₀ → ∀ q, ρ.AtLead hr j
      (sample (augmented a (ρ.series pool)).batch.stage.setup sel O i j₀)
      ν (strike q) (b₀ q i) (actual q i) (u i)) :
    ∀ᶠ i in O.cloud, O.ok j i j₀ → ∀ q l, (actual q i).plus l ≤ (b₀ q i).receiver.plus l := by
  filter_upwards [h] with i hi ho q l
  exact (hi ho q).le (success ho) l

end Prescribed
end MarkedCatalogue
end
end SectionConjecture.LogBound
