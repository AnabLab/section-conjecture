import SectionConjecture.LogBound.TorusLevels.PacketReceiver
import SectionConjecture.LogBound.MarkedCatalogue.ReceiverSpecialization

/-!
# The receiver specialization on the packet's own blocks

Sections 23.4–5, addendum Prop. 44 and Proof-InternalSpecialization §§6–8.
At an H address of the packet, combine the price inputs of
`PacketBlocks.receiver` with the coordinates of
`FiveData.receiver_of_scores`. The result is stated for the five-term data
read by the prescribed table. The time and error axes are those of the
local costs of the main block.
-/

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

variable [Algebra f.π.F ℂ]
attribute [local instance] Model.space Model.prob Model.aux Model.markov
open RowLaws PadicSchanuel.LocalWeights VolumeComparison.PriceSelection
attribute [local instance] Observation.space JointPlan.Source.finite
open RowAssembly PriceBounds CostedLists MarkedSelection
open RowExtension ThermalSamples MarkedCatalogue CatalogueLevels
variable {d : ℕ} {Y : Roof qbar Set.univ}
open RowAssembly.Lists
namespace PricePlan

variable {U : Opens D} {w : Working U} (g : PricePlan r E B t w)
  (P : Packet r E D B U.W t i w.w.q)

open Construction ProgramModes

variable (hi : g.threshold ≤ i) {z : Regime}
  (V : Calendars r.window.toBand g.depth (r.round.k i) z)
  (T : ProgramTerms (2 * f.π.a) d g.Active)

open SignedSamples VolumeComparison.Puiseux FullRows
open scoped Classical
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number
  MarkedRows.field MarkedRows.number MarkedRows.fintype

namespace PacketBlocks
attribute [local instance] Counts.finite

variable {g P hi V T} (b : g.PacketBlocks P hi V T)
  {C₀ δ : ℝ} {b₀ : TraceBounds f.π.a}
  (h : b.Covers Y b₀) (hp : (b.gates h).Prices)
  (ht : b₀.Ready w.w r E D B U.W t i C₀) (hc : C₀ ≤ g.env.C)

/-- The internal rows read by the prescribed table are the internal
gates of the packet at the same label, padded by the common copies. -/
theorem internal_eq {n j : ℕ} (hn : (g.packetCounts P hi V T).start j ≤ n)
    (e : (g.packetCounts P hi V T).Key P j) (he : e.test = .H) (a : P.Label) :
    (((b.gates h).programs ht hc hp).rows.five n j hn e he).internal a =
      ((b.arc hn e he).internal ((g.packetCounts P hi V T).price n j e.ν e.alt e.test : ℝ)
        a).pad (WindowCopies.common ((g.packetCounts P hi V T).positive n j hn e.ν) e.alt) :=
  congrArg (fun f : P.Label → _ => (f a).pad
    (WindowCopies.common ((g.packetCounts P hi V T).positive n j hn e.ν) e.alt))
    ((b.gates h).five ht hc n j hn e he).internal

set_option maxHeartbeats 400000 in
/-- **The specialization on the packet's own blocks** (§§23.4–5,
Proof-InternalSpecialization §§6–8). At every H address of the packet,
the lead gates of `PacketBlocks.receiver` keep the time and error axes of
the given local costs. With them, `FiveData.receiver_of_scores` chooses
the roots, windings and slots once for all receiver units. The remaining
inputs are the shared axes into the internal rows, the time marking, the
deep corrections and the evaluated windows at those roots. -/
theorem specialization [HasFullValueGroup] {M H : ℕ} [NeZero M]
    (hr : g.env.Ready r.window.toBand (r.round.k i) δ) (F₁ F₂ : ℝ) (pool : Fountain p) :
    ∀ᶠ n in atTop, IsSquare (n + 1) → ∀ j (hn : (g.packetCounts P hi V T).start j ≤ n)
      (e : (g.packetCounts P hi V T).Key P j) (he : e.test = .H)
      (z : (g.params i P).Point p P.Label (Request (2 * f.π.a) d) n)
      (ν : Request (2 * f.π.a) d)
      (lc : (b.main n j hn e z.1.1.2.1).block.LocalCosts r.window.toBand e.alt.1.exponent
        b.growth F₁ F₂ (orders hn e) ⟨p, Fact.out⟩ (z.1.1.2.2.2 ν)),
      ∀ (q : FiveData w.w P (g.params i P) Y n j
          (((b.gates h).programs ht hc hp).rows.len n j e.ν) ((units (P.two w.w) n j).R * e.strike)
          (((b.gates h).programs ht hc hp).rows.weight n j e.ν e.alt e.test))
        (_ : ((b.gates h).programs ht hc hp).rows.five n j hn e he = q),
      let W := ((g.packetCounts P hi V T).price n j e.ν e.alt e.test : ℝ)
      let m := (b.arc hn e he).lead W z.1.1.2.1
      let copies := WindowCopies.common ((g.packetCounts P hi V T).positive n j hn e.ν) e.alt
      q.lead z.1.1.2.1 = m.pad copies ∧
      ∃ (hw : (g.params i P).weight q.u = (r.round.k i : ℝ) ^ q.α)
        (G : m.LeadGates r.window.toBand q.σ q.rate q.count ⟨p, Fact.out⟩ g.env.pivots (F₁ + F₂)
          (z.1.1.2.2.2 ν)),
        G.time = lc.time ∧ G.errors = lc.errors ∧
        ∀ (axis : G.Shared → (q.internal z.1.1.2.1).L)
          (_ : ∀ x, (q.internal z.1.1.2.1).e (axis x) = m.e x)
          (_ : ∀ x, (q.internal z.1.1.2.1).S (axis x) = m.S x)
          (slot₀ : (q.internal z.1.1.2.1).L → Fin M)
          (ζ : G.Shared → ℂ_[p]) (_ : ∀ x, ζ x ^ (m.e x : ℕ) = 1)
          {m₀ : ℕ} (_ : m₀ ∣ (m.e G.time : ℕ)) {θ t₀ : ℂ_[p]} (_ : t₀ ^ m₀ = θ) (_ : θ ≠ 0)
          (_ : m.S G.time / (r.round.k i : ℝ) ^ q.α ≤ -Real.log ‖θ‖)
          (_ : -Real.log ‖θ‖ ≤ m.S G.time / (r.round.k i : ℝ) ^ q.α + q.rate)
          (actual trunc : m.L → ℂ_[p]) {ε C' : ℝ}
          (_ : C' ≤ (r.round.k i : ℝ) ^ ε) (_ : 0 ≤ q.α)
          (_ : ∀ x ∈ G.errors, m.S x ≤ C' * r.round.k i)
          (_ : ∀ x ∈ G.errors,
            ‖actual x - trunc x‖ ≤ Real.exp (-((r.round.k i : ℝ) ^ (1 + ε)))),
        ∃ (x : m.L → ℂ_[p]) (wind : m.L → ℕ) (slot : m.L → Fin M),
          ∀ u : UnitGrid.Torus p M,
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
              let row := (m.rows c).mark true ((units (P.two w.w) n j).R * e.strike)
              let σ := (z.1.1.2.2.2 ν).comp m.ι
              let ok := fun A : (Block row.M m.L m.K)ˣ =>
                AbsoluteM σ y A.val ∧ AbsoluteM σ y A.inv
              (∀ l, ok (row.gate l)) ∧ ok row.L₁ ∧ ok row.L₂) ∧
            ∀ (hl : ((b.gates h).programs ht hc hp).rows.len n j e.ν = H)
              (terms : Volume.Terms H) (box : DenseValueField) (L : LocalPriceExtension p),
              (∀ c, (m.rows (copies.index c)).PositiveAt
                ((units (P.two w.w) n j).R * e.strike) box L
                ((z.1.1.2.2.2 ν).comp m.ι) x wind slot
                (Parameters.atCharge (decode _ (z.1.2.2 ν q.u))
                  (congrArg (· * tick n) hw))
                u (terms.plus (finCongr hl c))) →
              Nonempty (Specialization q z ν hl terms u g.env.pivots (F₁ + F₂)) := by
  filter_upwards [b.receiver h hp ht hc hr F₁ F₂] with n hrec hsq j hn e he z ν lc q hq
  have hrec' := hrec hsq j hn e he z.1.1.2.1 (z.1.1.2.2.2 ν) lc
  dsimp only at hrec'
  rw [hq] at hrec'
  obtain ⟨hready, hw, hlead, G, hGt, hGe⟩ := hrec'
  exact ⟨hlead, hw, G, hGt, hGe, fun axis hax hS slot₀ ζ hζ m₀ hd θ t₀ ht₀ hne hlo hhi actual
    trunc ε C' hC ha hdepth hdeep => FiveData.receiver_of_scores (M := M) (H := H) q hready
      (((g.packetCounts P hi V T).three j).trans hn) ν _ _ hlead hw G axis hax hS slot₀ ζ hζ hd
      ht₀ hne hlo hhi actual trunc hC ha hdepth hdeep pool⟩

end PacketBlocks
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
