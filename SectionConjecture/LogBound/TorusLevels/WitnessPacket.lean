import SectionConjecture.LogBound.MarkedCatalogue.WitnessRoots
import SectionConjecture.LogBound.TorusLevels.PacketReceiver
import SectionConjecture.LogBound.TorusLevels.TrialComparison

/-!
# The H reading on the selected packet at the roots of the matching

Trchoice 407–425, Proof-PrescribedRows §§7–9 and Proof-InternalSpecialization §§1, 6–8.
Fix the time and error roots before the direction and strike. The shared variables
are those of the internal row, evaluated on its lower image of the selected tuple.
The packet supplies the lead gates and their price bounds. It suffices to identify
the physical windows at those arguments, before copying the positive observations.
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

/-- The physical window identity at one H key. The time and error axes
are named by the matching witness. The other axes use the actual internal
receiver and its given projection. Check the positive price only where the
two coordinate identities and all the gate convergences hold. -/
def FiveData.WitnessWindows : Prop :=
  let internal := g.internal z.1.1.2.1
  ∃ (ψ : ρ.A ↪ block.L) (axis : gates.Shared → internal.L) (ε C' : ℝ),
    ψ ρ.time = gates.time ∧ gates.errors = ψ '' {a | a ≠ ρ.time} ∧
    (∀ a, block.e (ψ a) = ρ.order a) ∧
    (∀ x, internal.e (axis x) = block.e x) ∧
    (∀ x, internal.S (axis x) = block.S x) ∧
    ρ.θ ≠ 0 ∧
    block.S gates.time / (r.round.k i : ℝ) ^ g.α ≤ -Real.log ‖ρ.θ‖ ∧
    -Real.log ‖ρ.θ‖ ≤ block.S gates.time / (r.round.k i : ℝ) ^ g.α + g.rate ∧
    C' ≤ (r.round.k i : ℝ) ^ ε ∧ 0 ≤ g.α ∧
    (∀ x ∈ gates.errors, block.S x ≤ C' * r.round.k i) ∧
    (∀ a, a ≠ ρ.time →
      ‖ρ.actual a - ρ.trunc a‖ ≤ Real.exp (-((r.round.k i : ℝ) ^ (1 + ε)))) ∧
    ∀ (x : block.L → ℂ_[p]) (wind : block.L → ℕ) (slot : block.L → Fin N),
      let y := fun j => x j * ReceiverRows.restrict slot u j ^ wind j
      let F := (g.five d pool ν hb).internal.receiver z.1.1.2.1
      (∀ a, y (ψ a) = ρ.a a) →
      (∀ l : gates.Shared, y l = F.x (axis l) *
        ReceiverRows.restrict internal.slot (cover.lower u) (axis l) ^ (F.wind (axis l) : ℕ)) →
      (∀ c,
        let row := (block.rows c).mark true q
        let σ := ρ.σ.comp block.ι
        let ok := fun A : (Block row.M block.L block.K)ˣ =>
          AbsoluteM σ y A.val ∧ AbsoluteM σ y A.inv
        (∀ l, ok (row.gate l)) ∧ ok row.L₁ ∧ ok row.L₂) →
      ∃ (box : DenseValueField) (L : LocalPriceExtension p),
        ∀ c, (block.rows c).PositiveAt q box L (ρ.σ.comp block.ι) x wind slot
          (Parameters.atCharge (decode _ (z.1.2.2 ν g.u)) (congrArg (· * tick n) hw))
          u (value c)

variable {g ν hb pool block ρ hw gates cover u value}

set_option maxHeartbeats 400000 in
/-- Pass from the physical readings to all issued copies. The time slot
of the lead itself witnesses positivity of the lower dimension. -/
theorem FiveData.WitnessWindows.specialization
    (read : g.WitnessWindows (z := z) ν hb pool block ρ hw gates cover u value)
    (ready : g.Ready env δ Q C) (hσ : ρ.σ = z.1.1.2.2.2 ν)
    (copies : WindowCopies h len) (written : g.lead z.1.1.2.1 = block.pad copies)
    (hl : h = H) (terms : Terms H)
    (hterm : ∀ l, terms.plus (finCongr hl l) = value (copies.index l)) :
    Nonempty (Specialization g z ν hl terms u Q C) := by
  obtain ⟨ψ, axis, ε, C', ht, herr, ho, he, hS, hne, hlo, hhi, hC, ha, hdepth, hdeep, windows⟩ :=
    read
  have : NeZero (v.ordinary + v.privateDim) := ⟨(Nat.zero_lt_of_lt (block.slot gates.time).isLt).ne'⟩
  obtain ⟨x, wind, slot, -, coord⟩ := g.receiver_at_witness (z := z) (H := H) ready hb ν
    copies block written hw gates ρ hσ ψ ht herr ho axis he hS (g.internal z.1.1.2.1).slot
    cover hne hlo hhi hC ha hdepth hdeep pool
  obtain ⟨roots, shared, conv, spec⟩ := coord u
  obtain ⟨box, L, values⟩ := windows x wind slot roots shared conv
  refine spec hl terms box L (fun c => ?_)
  rw [hterm]
  exact values _

end MarkedCatalogue
end
end SectionConjecture.LogBound

namespace SectionConjecture.LogBound.TorusLevels

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite
open MeasureTheory VolumeComparison ReceiverCost
open scoped EmbeddingLaw
open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
variable {d : ℕ} {Y : Roof qbar Set.univ}
open RowAssembly.Lists

private theorem issued_plus {A : Type} [Fintype A] {N : ℕ} {len L : A → ℕ}
    (hl : len = L) (hp : ∀ a, 0 < len a) (hp' : ∀ a, 0 < L a)
    (hm : WindowCopies.length len = N) (hm' : WindowCopies.length L = N) (a : A)
    (terms : Volume.Terms (L a)) (c : Fin (WindowCopies.length len)) :
    ((WindowCopies.issued hp' hm' a).terms terms).plus (finCongr hm c) =
      terms.plus (Fin.cast (congrFun hl a) ((WindowCopies.common hp a).index c)) := by
  subst L
  subst N
  rfl

namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

open Construction ProgramModes

variable (hi : g.threshold ≤ i) {z : Regime}
  (V : Calendars r.window.toBand g.depth (r.round.k i) z)
  (T : ProgramTerms (2 * f.π.a) d g.Active)

open SignedSamples VolumeComparison.Puiseux FullRows
open Scales RowExtension RecoveredTables
open scoped Classical
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number
  MarkedRows.field MarkedRows.number MarkedRows.fintype

namespace PacketBlocks
attribute [local instance] Counts.finite WindowPrograms.finite

variable {g P hi V T} (b : g.PacketBlocks P hi V T)
  {C₀ δ : ℝ} {b₀ : TraceBounds f.π.a}
  (h : b.Covers Y b₀) (hp : (b.gates h).Prices)
  (ht : b₀.Ready w.w r E D B U.W t i C₀) (hc : C₀ ≤ g.env.C)

local notation "book₀" => Counts.Gates.programs (PacketBlocks.gates b h) ht hc hp
local notation "count₀" => PricePlan.packetCounts g P hi V T
local notation "params₀" => PricePlan.params g i P

set_option maxHeartbeats 400000 in
/-- Both orders of the positive H reading use one assignment of roots and one
cover at each live sample. The only window identifications required are at
the original physical positions. The time and error roots are prescribed,
and all shared variables are read at the indicated internal slots. -/
theorem positive_at_witness [HasFullValueGroup]
    (hr : g.env.Ready r.window.toBand (r.round.k i) δ) (F₁ F₂ : ℝ) {pool : Fountain p}
    {N j j₀ c₀ : ℕ} {η : ℝ} {a : RowAssembly.Cloud w.w P d params₀ Y N}
    {sel : ℕ → ℕ}
    {O : ((augmented a ((book₀).rows.series pool)).batch.stage.T.retain sel).experiment.Outcome}
    {s₀ : (book₀).rows.Strikes j η}
    {hr' : (book₀).rows.LossReads pool a}
    {hsel : StrictMono sel} {hok : ∀ᶠ l in O.cloud, O.ok j l j₀}
    {hsq : ∀ᶠ l in O.cloud, IsSquare (sel (O.index l) + 1)}
    {hfit : ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ hn : (book₀).rows.start j ≤ n,
      ∀ z, Success a ((book₀).rows.series pool) j (n := n) z → s₀.Fits hr' c₀ n hn}
    (e : (s₀.menu hr' hsel hok hsq hfit).Cell) (ν : Request (2 * f.π.a) d)
    {L₀ : Request (2 * f.π.a) d → g.Active → ℕ}
    (hpos : ∀ μ y, 0 < L₀ μ y)
    (hL : ∀ᶠ l in O.cloud, (book₀).len (sel (O.index l)) j = L₀)
    (G₀ : Hubs.Lists p (2 * f.π.a) d O.cloud (O.ok j))
    (w₀ : ∀ i μ, UnitGrid.Torus p (G₀.dim i μ))
    (cover : ∀ l, l ∈ e.S →
      Hubs.RootCover p ((params₀).ordinary + (params₀).privateDim) (G₀.dim l ν))
    (actual : Bool → (s₀.mesh ν .H).mesh.Q → ℕ → Volume.Terms (L₀ ν (s₀.alt ν .H)))
    (read : ∀ᶠ l in O.cloud, ∀ (hl : l ∈ e.S) (hfix : (book₀).len (sel (O.index l)) j = L₀),
      let n := sel (O.index l)
      let hn : (book₀).rows.start j ≤ n := (e.live hl).2.choose
      let z := sample (augmented a ((book₀).rows.series pool)).batch.stage.setup sel O l j₀
      ∃ ρ : LocalSplitting.RootData p, ρ.σ = z.1.1.2.2.2 ν ∧
      ∀ (dir : Bool) (t : (s₀.mesh ν .H).mesh.Q),
        let k := s₀.presc ν .H dir t
        let q := (book₀).rows.five n j hn k rfl
        let W := ((count₀).price n j k.ν k.alt k.test : ℝ)
        let m := (b.arc hn k rfl).lead W z.1.1.2.1
        ∃ lc : (b.main n j hn k z.1.1.2.1).block.LocalCosts r.window.toBand k.alt.1.exponent
            b.growth F₁ F₂ (orders hn k) ⟨p, Fact.out⟩ (z.1.1.2.2.2 ν),
        ∀ (hw : (params₀).weight q.u = (r.round.k i : ℝ) ^ q.α)
          (G : m.LeadGates r.window.toBand q.σ q.rate q.count ⟨p, Fact.out⟩ g.env.pivots
            (F₁ + F₂) (z.1.1.2.2.2 ν)),
          G.time = lc.time → G.errors = lc.errors →
          q.WitnessWindows (z := z) ν (((count₀).three j).trans hn) pool m ρ hw G
            (cover l hl) (w₀ l ν)
            (fun c => (actual dir t l).plus (Fin.cast (congrFun (congrFun hfix ν) k.alt) c))) :
    ∀ dir, WindowPrograms.PositiveReadings (a := book₀) e hpos hL ν G₀ w₀ dir .H (actual dir) := by
  have hn' : Tendsto (fun l => sel (O.index l)) O.cloud.toFilter atTop :=
    (hsel.comp O.asc).tendsto_atTop.mono_left O.free
  refine fun dir => ⟨δ, F₁ + F₂, hr, ?_⟩
  filter_upwards [hn'.eventually (b.receiver h hp ht hc hr F₁ F₂), hsq, hL, read]
    with l hrec hs hfix live hl t
  let n := sel (O.index l)
  let hn : (book₀).rows.start j ≤ n := (e.live hl).2.choose
  let z := sample (augmented a ((book₀).rows.series pool)).batch.stage.setup sel O l j₀
  let k := s₀.presc ν .H dir t
  obtain ⟨ρ, hσ, all⟩ := live hl hfix
  obtain ⟨lc, paid⟩ := all dir t
  have hrec' := hrec hs j hn k rfl z.1.1.2.1 (z.1.1.2.2.2 ν) lc
  dsimp only at hrec'
  obtain ⟨G, hGt, hGe⟩ := hrec'.2.2.2
  exact (paid hrec'.2.1 G hGt hGe).specialization hrec'.1 hσ _ hrec'.2.2.1
    (e.length l hl ν) ((WindowPrograms.copies (a := book₀) e hpos hL ν .H).terms (actual dir t l))
    (issued_plus (congrFun hfix ν) ((count₀).positive n j hn ν) (hpos ν) (e.length l hl ν)
      (WindowPrograms.issued_length e hL ν) k.alt (actual dir t l))

end PacketBlocks
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
