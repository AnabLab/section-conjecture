import SectionConjecture.LogBound.TorusLevels.PacketEvaluated
import SectionConjecture.LogBound.TorusLevels.IssuedCopies

set_option autoImplicit false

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

/-- If `Q` holds for every physical window together with the term at its transported index,
then it holds for every copy, with the window taken from the common numbering and the term
from the issued numbering. -/
private theorem forall_issued {A : Type} {_ : Fintype A} {N : ℕ} {len L : A → ℕ}
    (hl : len = L) (hp : ∀ a, 0 < len a) (hp' : ∀ a, 0 < L a)
    (hm : WindowCopies.length len = N) (hm' : WindowCopies.length L = N) (a : A)
    (terms : Volume.Terms (L a)) (Q : Fin (len a) → ℝ → Prop)
    (hQ : ∀ c, Q c (terms.plus (Fin.cast (congrFun hl a) c)))
    (c : Fin (WindowCopies.length len)) :
    Q ((WindowCopies.common hp a).index c)
      (((WindowCopies.issued hp' hm' a).terms terms).plus (finCongr hm c)) := by
  subst L
  subst N
  exact hQ _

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
attribute [local instance] Counts.finite

variable {g P hi V T} (b : g.PacketBlocks P hi V T)
  {C₀ δ : ℝ} {b₀ : TraceBounds f.π.a}
  (h : b.Covers Y b₀) (hp : (b.gates h).Prices)
  (ht : b₀.Ready w.w r E D B U.W t i C₀) (hc : C₀ ≤ g.env.C)

set_option maxHeartbeats 400000 in
/-- At each retained H sample use its own positive receiver dimension.
Choose roots and slots before the units. A positive evaluation at each
physical position then gives the evaluation on the issued copies. -/
theorem evaluated_varying [HasFullValueGroup] (M : ℕ → ℕ) (hM : ∀ l, 0 < M l)
    (hr : g.env.Ready r.window.toBand (r.round.k i) δ) (F₁ F₂ : ℝ) {pool : Fountain p}
    {N j j₀ c₀ : ℕ} {η : ℝ} {a : RowAssembly.Cloud w.w P d (g.params i P) Y N}
    {sel : ℕ → ℕ}
    {O : ((augmented a (((b.gates h).programs ht hc hp).rows.series pool)).batch.stage.T.retain
      sel).experiment.Outcome}
    {s₀ : ((b.gates h).programs ht hc hp).rows.Strikes j η}
    {hr' : ((b.gates h).programs ht hc hp).rows.LossReads pool a}
    {hsel : StrictMono sel} {hok : ∀ᶠ l in O.cloud, O.ok j l j₀}
    {hsq : ∀ᶠ l in O.cloud, IsSquare (sel (O.index l) + 1)}
    {hfit : ∀ᶠ n in atTop, IsSquare (n + 1) →
      ∀ hn : ((b.gates h).programs ht hc hp).rows.start j ≤ n,
      ∀ z, Success a (((b.gates h).programs ht hc hp).rows.series pool) j (n := n) z →
        s₀.Fits hr' c₀ n hn}
    (e : (s₀.menu hr' hsel hok hsq hfit).Cell) (ν : Request (2 * f.π.a) d) (dir : Bool)
    {L₀ : Request (2 * f.π.a) d → g.Active → ℕ}
    (hpos : ∀ μ y, 0 < L₀ μ y)
    (hL : ∀ᶠ l in O.cloud, ((b.gates h).programs ht hc hp).len (sel (O.index l)) j = L₀) :
    ∀ᶠ l in O.cloud,
      ∃ hfix : ((b.gates h).programs ht hc hp).len (sel (O.index l)) j = L₀,
      ∀ (hl : l ∈ e.S) (t : (s₀.mesh ν .H).mesh.Q),
      let n := sel (O.index l)
      let k := s₀.presc ν .H dir t
      let hn : ((b.gates h).programs ht hc hp).rows.start j ≤ n :=
        (e.live hl).2.choose
      let z := sample
        (augmented a (((b.gates h).programs ht hc hp).rows.series pool)).batch.stage.setup
        sel O l j₀
      ∀ (lc : (b.main n j hn k z.1.1.2.1).block.LocalCosts r.window.toBand k.alt.1.exponent
          b.growth F₁ F₂ (orders hn k) ⟨p, Fact.out⟩ (z.1.1.2.2.2 ν))
        (q : FiveData w.w P (g.params i P) Y n j
          (((b.gates h).programs ht hc hp).rows.len n j k.ν) ((units (P.two w.w) n j).R * k.strike)
          (((b.gates h).programs ht hc hp).rows.weight n j k.ν k.alt k.test))
        (_ : ((b.gates h).programs ht hc hp).rows.five n j hn k rfl = q),
      let W := ((g.packetCounts P hi V T).price n j k.ν k.alt k.test : ℝ)
      let m := (b.arc hn k rfl).lead W z.1.1.2.1
      let copies := WindowCopies.common ((g.packetCounts P hi V T).positive n j hn k.ν) k.alt
      q.lead z.1.1.2.1 = m.pad copies ∧
      ∃ (hw : (g.params i P).weight q.u = (r.round.k i : ℝ) ^ q.α)
        (G : m.LeadGates r.window.toBand q.σ q.rate q.count ⟨p, Fact.out⟩ g.env.pivots (F₁ + F₂)
          (z.1.1.2.2.2 ν)),
        G.time = lc.time ∧ G.errors = lc.errors ∧
        ∀ (axis : G.Shared → (q.internal z.1.1.2.1).L)
          (_ : ∀ x, (q.internal z.1.1.2.1).e (axis x) = m.e x)
          (_ : ∀ x, (q.internal z.1.1.2.1).S (axis x) = m.S x)
          (slot₀ : (q.internal z.1.1.2.1).L → Fin (M l))
          (ζ : G.Shared → ℂ_[p]) (_ : ∀ x, ζ x ^ (m.e x : ℕ) = 1)
          {m₀ : ℕ} (_ : m₀ ∣ (m.e G.time : ℕ)) {θ t₀ : ℂ_[p]} (_ : t₀ ^ m₀ = θ) (_ : θ ≠ 0)
          (_ : m.S G.time / (r.round.k i : ℝ) ^ q.α ≤ -Real.log ‖θ‖)
          (_ : -Real.log ‖θ‖ ≤ m.S G.time / (r.round.k i : ℝ) ^ q.α + q.rate)
          (actual trunc : m.L → ℂ_[p]) {ε C' : ℝ}
          (_ : C' ≤ (r.round.k i : ℝ) ^ ε) (_ : 0 ≤ q.α)
          (_ : ∀ x ∈ G.errors, m.S x ≤ C' * r.round.k i)
          (_ : ∀ x ∈ G.errors,
            ‖actual x - trunc x‖ ≤ Real.exp (-((r.round.k i : ℝ) ^ (1 + ε)))),
        ∃ (x : m.L → ℂ_[p]) (wind : m.L → ℕ) (slot : m.L → Fin (M l)),
          ∀ u : UnitGrid.Torus p (M l),
            let y := fun l => x l * ReceiverRows.restrict slot u l ^ wind l
            let F := (q.five d pool ν
              (((g.packetCounts P hi V T).three j).trans hn)).internal.receiver z.1.1.2.1
            G.Roots q.α θ (actual - trunc) y ∧
            (∀ c : ℕ, c ∣ m₀ → y G.time ^ ((m.e G.time : ℕ) / c) = t₀ ^ (m₀ / c)) ∧
            (∀ l ∈ G.errors, y l = x l) ∧
            (∀ l ∈ G.errors, y l ^ (m.e l : ℕ) + trunc l = actual l) ∧
            (∀ l : G.Shared, y l = ζ l * (F.x (axis l) *
              ReceiverRows.restrict slot₀ u (axis l) ^ (F.wind (axis l) : ℕ))) ∧
            (∀ l : G.Shared, y l ^ (m.e l : ℕ) =
              (F.x (axis l) * ReceiverRows.restrict slot₀ u (axis l) ^ (F.wind (axis l) : ℕ)) ^
                ((q.internal z.1.1.2.1).e (axis l) : ℕ)) ∧
            (∀ c,
              let row := (m.rows c).mark true ((units (P.two w.w) n j).R * k.strike)
              let σ := (z.1.1.2.2.2 ν).comp m.ι
              let ok := fun A : (Block row.M m.L m.K)ˣ =>
                AbsoluteM σ y A.val ∧ AbsoluteM σ y A.inv
              (∀ l, ok (row.gate l)) ∧ ok row.L₁ ∧ ok row.L₂) ∧
            ∀ (terms : Volume.Terms (L₀ ν (s₀.alt ν .H)))
              (box : DenseValueField) (L : LocalPriceExtension p),
              (∀ c, (m.rows c).PositiveAt
                ((units (P.two w.w) n j).R * k.strike) box L
                ((z.1.1.2.2.2 ν).comp m.ι) x wind slot
                (Parameters.atCharge (decode _ (z.1.2.2 ν q.u))
                  (congrArg (· * tick n) hw))
                u (terms.plus (Fin.cast (congrFun (congrFun hfix ν) k.alt) c))) →
              Prescribed.Strikes.Evaluated e ν dir hl t
                ((WindowPrograms.copies (a := (b.gates h).programs ht hc hp)
                  e hpos hL ν .H).terms terms) u g.env.pivots (F₁ + F₂) := by
  have hn' : Tendsto (fun l => sel (O.index l)) O.cloud.toFilter atTop :=
    (hsel.comp O.asc).tendsto_atTop.mono_left O.free
  filter_upwards [hn'.eventually (b.receiver h hp ht hc hr F₁ F₂), hsq, hL]
    with l hrec hsq' hfix
  refine ⟨hfix, fun hl t => ?_⟩
  intro n k hn z lc q hq W m copies
  subst hq
  have : NeZero (M l) := ⟨(hM l).ne'⟩
  have hrec' := hrec hsq' j hn k rfl z.1.1.2.1 (z.1.1.2.2.2 ν) lc
  dsimp only at hrec'
  refine hrec'.2.2.2.elim fun G hG => ⟨hrec'.2.2.1, hrec'.2.1, G, hG.1, hG.2,
    fun axis hax hS slot₀ ζ hζ m₀ hd θ t₀ ht₀ hne hlo hhi actual trunc ε C' hC ha hdepth hdeep =>
      ?_⟩
  have hx := FiveData.receiver_of_scores (M := M l) (H := e.n ν) (z := z)
    (((b.gates h).programs ht hc hp).rows.five n j hn k rfl) hrec'.1
    (((g.packetCounts P hi V T).three j).trans hn) ν _ _ hrec'.2.2.1 hrec'.2.1 G axis hax hS
    slot₀ ζ hζ hd ht₀ hne hlo hhi actual trunc hC ha hdepth hdeep pool
  refine hx.elim fun x hx => hx.elim fun wind hx => hx.elim fun slot hx =>
    ⟨x, wind, slot, fun u => ?_⟩
  have hxu := hx u
  refine ⟨hxu.1, hxu.2.1, hxu.2.2.1, hxu.2.2.2.1, hxu.2.2.2.2.1, hxu.2.2.2.2.2.1,
    hxu.2.2.2.2.2.2.1, fun terms box L hread => hxu.2.2.2.2.2.2.2 (e.length l hl ν) _ box L
      (forall_issued (congrFun hfix ν) _ (hpos ν) (e.length l hl ν)
        (WindowPrograms.issued_length e hL ν) k.alt terms
        (fun c v => (m.rows c).PositiveAt _ _ _ _ _ _ _ _ _ v) hread)⟩

end PacketBlocks
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
