import SectionConjecture.LogBound.CatalogueLevels.Offsets
import SectionConjecture.LogBound.MarkedCatalogue.LeadReceiver
import SectionConjecture.LogBound.SignedSamples.ArcTuple
import SectionConjecture.LogBound.SignedSamples.InsideLead

/-!
# Prices and tuples at the retained receiver keys

Sections 23.4–5 and 23.8, equation (23.3). The moving arc estimate
of the finite list already pays for the size of the pointwise estimate.
Recover that bound at all the keys on a single set of the cloud.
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


open PriceBounds MarkedRows
attribute [local instance] Suite.field Suite.number Suite.finite Suite.rows Suite.cols Suite.inhabited
variable {env : Envelope} {δ C : ℝ} {Q : Finset ℚ}

omit [NumberField f.π.F] [Algebra f.π.F ℂ] [HasFullValueGroup] in
/-- Impose the size cutoff for the local calculation at the same time
as the other conditions delaying this finite list. -/
theorem lead_delay (r : Stages f C₁) (env : Envelope) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n, ∀ i ≥ n, env.Ready r.window.toBand (r.round.k i) δ :=
  eventually_atTop.mp (env.ready r.window.toBand
    (tendsto_natCast_atTop_atTop.comp r.round.increasing.tendsto_atTop) hδ)

namespace FiveData

/-- The numerical part of the receiver bound, before specializing any
of the label-dependent gates. -/
structure Ready (g : FiveData w P v R n j H q A) (env : Envelope)
    (δ : ℝ) (Q : Finset ℚ) (C : ℝ) : Prop where
  large : env.Ready r.window.toBand (r.round.k i) δ
  admits : r.window.admits g.α g.σ
  size : Size (r.round.k i) g.σ env.F env.C env.degree g.count g.Z g.rate
  cheap : Cheap ⟨p, Fact.out⟩ Q C (r.round.k i) n
  square : IsSquare (n + 1)

variable {g : FiveData w P v R n j H q A}

omit [NumberField f.π.F] in
/-- Bound the actual specialized receiver against the positive cap of
the original entry. The tuple has the prescribed powers at time and the
error variables. The common and arc orders agree at the shared radii.
The bench estimate comes from the successful draw. -/
theorem Ready.upper [CompleteSpace SpreadDescent] (hr : g.Ready env δ Q C) (pool : Fountain p)
    (ν : Request (2 * f.π.a) d) (z : v.Point p P.Label (Request (2 * f.π.a) d) n)
    (hg : v.Good R n (P.Valid w d) z)
    (level : v.Λ) (he : v.weight level = (r.round.k i : ℝ) ^ g.α)
    (G : (g.lead z.1.1.2.1).LeadGates r.window.toBand g.σ g.rate g.count ⟨p, Fact.out⟩ Q C
      (z.1.1.2.2.2 ν))
    (excess : ℝ) (hx : excess ∈ Set.Icc 0 g.rate)
    {θ : ℂ_[p]} {corr x : (g.lead z.1.1.2.1).L → ℂ_[p]} (h : G.Roots g.α θ corr x)
    (ht : ‖θ‖ = Real.exp (-((g.lead z.1.1.2.1).S G.time / (r.round.k i : ℝ) ^ g.α + excess)))
    (herr : ∀ l ∈ G.errors,
      ‖corr l‖ ≤ Real.exp (-((g.lead z.1.1.2.1).S l / (r.round.k i : ℝ) ^ g.α)))
    (wind : (g.lead z.1.1.2.1).L → ℕ) (slot : (g.lead z.1.1.2.1).L → Fin M)
    (u : UnitGrid.Torus p M) (l : Fin H) {value : ℝ} (hb : 3 ≤ n)
    (hy : ((g.lead z.1.1.2.1).rows l).PositiveAt q box L
      ((z.1.1.2.2.2 ν).comp (g.lead z.1.1.2.1).ι) x wind slot
      (Parameters.atCharge (decode _ (z.1.2.2 ν level)) (congrArg (· * tick n) he)) u value) :
    value ≤ ((g.five d pool ν hb).see z (h := H) (fun _ => rfl) (fun _ => rfl)
      g.loss_len (units (P.two w) n j).R (units (P.two w) n j).R).receiver.plus l := by
  have hπ := Parameters.atCharge_bounds ((v.bounds R n (P.Valid w d) hg).2 ν level)
    (congrArg (· * tick n) he)
  let A := G.price hr.large hr.admits hr.size hr.cheap excess hx
  have hin := G.inside hr.large hr.admits hr.size hr.cheap hx h ht herr
  have hv := A.positive_inside hin wind slot u hπ l hy
  change value ≤ (units (P.two w) n j).R * (_ / (units (P.two w) n j).R)
  rw [mul_div_cancel₀ _ (units (P.two w) n j).R_pos.ne']
  exact hv

end FiveData

namespace Prescribed

variable {D₀ N : ℕ} (ρ : Prescribed w P d v R D₀) {a : RowAssembly.Cloud w P d v R N}
  {sel : ℕ → ℕ} (O : ((augmented a (ρ.series pool)).batch.stage.T.retain sel).experiment.Outcome)

/-- The arc bound required by the original list, before adding scalar costs. -/
def ArcBound (pool : Fountain p) (env : Envelope) (j : ℕ) : Prop :=
  ∀ u : ℕ → ℕ, StrictMono u → ∀ y : ∀ m, (ρ.series pool (u m) j).J,
    ∃ L : ℝ, ∃ᶠ m in atTop,
      r.window.admits ((ρ.series pool (u m) j).α (y m)) ((ρ.series pool (u m) j).σ (y m)) ∧
        ((ρ.series pool (u m) j).arc (y m)).Fits env L

/-- A single cloud event for every alternative, strike and order of H.
The constants needed for the rational charges may depend on the replica. -/
theorem ready_on_cloud (hr : env.Ready r.window.toBand (r.round.k i) δ)
    (ha : ρ.ArcBound pool env j) (hs : StrictMono sel)
    (hb : ∀ᶠ l in O.cloud, IsSquare (sel (O.index l) + 1)) (Q : Finset ℚ) (C : ℝ) :
    ∀ᶠ l in O.cloud, ∀ hn : ρ.start j ≤ sel (O.index l),
      ∀ (e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d) (he : e.test = .H),
        (ρ.five (sel (O.index l)) j hn e he).Ready env δ Q C := by
  obtain ⟨_, h⟩ := CatalogueLevels.offsets (I := fun n => (ρ.series pool n j).J)
    (B := fun n y L => r.window.admits ((ρ.series pool n j).α y) ((ρ.series pool n j).σ y) ∧
      ((ρ.series pool n j).arc y).Fits env L) ha
  have ht : Tendsto (fun l => sel (O.index l)) O.cloud.toFilter atTop :=
    (hs.comp O.asc).tendsto_atTop.mono_left O.free
  filter_upwards [hb, ht.eventually h, ht.eventually
    (eventually_cheap ⟨p, Fact.out⟩ Q C (P.two w))] with l hsq hp hc hn e he
  obtain ⟨_, _, hadm, hfit⟩ := hp ⟨e, hn, he⟩
  exact ⟨hr, hadm, hfit.2.1, hc, hsq⟩


open Construction Planning OperandTests

variable {ρ O} {hr : ρ.LossReads pool a}

/-- The chosen H key, its original report, and the actual specialized
windows at the same label, roots and charge. This records identities of
the compiled programs, with no comparison of their values. -/
def AtRoots (ρ : Prescribed w P d v R D₀) (hr : ρ.LossReads pool a)
    (j : ℕ) (z : v.Point p P.Label (Request (2 * f.π.a) d) n) (ν : Request (2 * f.π.a) d)
    (strike : ℝ) (b₀ : Signed.Block H) (y : Terms H) (u : UnitGrid.Torus p M)
    (Q : Finset ℚ) (C : ℝ) : Prop :=
  ∃ (e : {_e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d // ρ.start j ≤ n}) (he : e.1.test = .H),
    e.1.ν = ν ∧ (e.1.strike : ℝ) = strike ∧
    ∃ hl : ρ.len n j e.1.ν = H,
      b₀ = hl ▸ ((ρ.table pool a hr).data j n e).observation.report.probe.read z ∧
      let g := ρ.five n j e.2 e.1 he
      let m := g.lead z.1.1.2.1
      let τ := z.1.1.2.2.2 e.1.ν
      ∃ (level : v.Λ) (hw : v.weight level = (r.round.k i : ℝ) ^ g.α)
        (G : m.LeadGates r.window.toBand g.σ g.rate g.count ⟨p, Fact.out⟩ Q C τ)
        (excess : ℝ), excess ∈ Set.Icc 0 g.rate ∧
        ∃ (θ : ℂ_[p]) (corr x : m.L → ℂ_[p]), G.Roots g.α θ corr x ∧
          ‖θ‖ = Real.exp (-(m.S G.time / (r.round.k i : ℝ) ^ g.α + excess)) ∧
          (∀ l ∈ G.errors, ‖corr l‖ ≤ Real.exp (-(m.S l / (r.round.k i : ℝ) ^ g.α))) ∧
          ∃ (wind : m.L → ℕ) (slot : m.L → Fin M)
            (box : DenseValueField) (L : LocalPriceExtension p),
            ∀ l, (m.rows l).PositiveAt ((units (P.two w) n j).R * e.1.strike) box L
              (τ.comp m.ι) x wind slot
              (Parameters.atCharge (decode _ (z.1.2.2 e.1.ν level)) (congrArg (· * tick n) hw))
              u (y.plus (finCongr hl l))

/-- The comparison at a fixed key including the renumbering in the
actual table. -/
theorem AtRoots.le [CompleteSpace SpreadDescent] {ν : Request (2 * f.π.a) d}
    {strike : ℝ} {b₀ : Signed.Block H} {y : Terms H} {u : UnitGrid.Torus p M}
    (h : ρ.AtRoots hr j z ν strike b₀ y u Q C) (hz : Success a (ρ.series pool) j z)
    (hprice : ∀ hn : ρ.start j ≤ n, ∀ (e : Presc (ρ.A j) (ρ.Q j) (2 * f.π.a) d)
      (he : e.test = .H), (ρ.five n j hn e he).Ready env δ Q C)
    (l : Fin H) : y.plus l ≤ b₀.receiver.plus l := by
  obtain ⟨e, he, -, -, hl, rfl, level, hw, G, excess, hx, θ, corr, x, h, ht, herr,
    wind, slot, box, L, hy⟩ := h
  subst H
  rw [Reading.report_eq _ hz, table_data_of_eq ρ hr e he]
  exact (hprice e.2 e.1 he).upper pool e.1.ν z hz.1 level hw G excess hx h ht herr wind slot u l
    ((ρ.three j).trans e.2) (hy l)

/-- The upper inequality for all the strikes of the order at once,
including when any of the actual corrections vanish. -/
theorem upper_on_cloud [CompleteSpace SpreadDescent]
    {I : Type} {strike : I → ℝ} {ν : Request (2 * f.π.a) d} {j₀ : ℕ}
    {b₀ : I → ℕ → Signed.Block H} {actual : I → ℕ → Terms H}
    {m₀ : ℕ → ℕ} (u : ∀ i, UnitGrid.Torus p (m₀ i))
    (hlarge : env.Ready r.window.toBand (r.round.k i) δ)
    (ha : ρ.ArcBound pool env j) (hs : StrictMono sel)
    (hb : ∀ᶠ l in O.cloud, IsSquare (sel (O.index l) + 1))
    (h : ∀ᶠ i in O.cloud, O.ok j i j₀ → ∀ q, ρ.AtRoots hr j
      (sample (augmented a (ρ.series pool)).batch.stage.setup sel O i j₀)
      ν (strike q) (b₀ q i) (actual q i) (u i) Q C) :
    ∀ᶠ i in O.cloud, O.ok j i j₀ → ∀ q l, (actual q i).plus l ≤ (b₀ q i).receiver.plus l := by
  filter_upwards [h, ρ.ready_on_cloud O hlarge ha hs hb Q C] with i hi hp ho q l
  exact (hi ho q).le (success ho) hp l

end Prescribed
end MarkedCatalogue
end
end SectionConjecture.LogBound
