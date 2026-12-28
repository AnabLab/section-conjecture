import SectionConjecture.LogBound.PriceChange.BeltNegative
import SectionConjecture.LogBound.PriceChange.ValuedGrid
import SectionConjecture.LogBound.TorusLevels.BeltWitness
import SectionConjecture.LogBound.TorusLevels.PacketScores
import SectionConjecture.LogBound.TorusLevels.PacketSpecialization
import SectionConjecture.LogBound.TorusLevels.MatchedGates

/-!
# Both signs of the receiver reading from one success witness

Doubt 4b (#3672), the H reading of `root_readings_H` (`MatchedH.lean`). One success witness
`wit` with its axes (`FiveData.WitnessAxes`) and receiver `wit.R.σ = σ_ν` gives one charged
tuple `tup` for both signs: at every arc position `wit.lists.forward v₀` of the physical index,
the negative reading of the actual observation is the limit of the common hub row
(`(actual₀).minus = (hub v₀).limit`), and the positive readings form the witness windows
(`WitnessWindows`, through `belt_windows`). The roots of the witness and the shared receiver
coordinates are identified with `tup` by `receiver_at_witness`; every arc position occurs because
`wit.lists.forward` is a bijection.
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

variable {g ν hb pool block ρ hw gates cover u value}

open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid
open Flags DigitBlocks MarkedWires ShortTranslations ScalarCopy
open PolyAction PolynomialFrames PadicSchanuel
open TorusCovariance OrderedBounds EndpointFlags RegisterMatch
open MarkedWindows

variable [OperatorBounds] {κ : Region} {Z : Systems} {S : Polylogarithm.Shape}
    {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}
    {B₀ : RegisterMatch.Layout Z S I d₀} {ι : S.Q} {C₀ : B₀.shape.Code}
    {β : ChargeScale ℕ} {side : ℕ → Side}
    {price : ∀ l, NonarchimedeanPrice ℂ (β.t l)}
    {X : Type} [PseudoMetricSpace X] {P₁ : ℕ} [NeZero P₁]
    {n₁ n₂ m₀ d₁ h₁ : ℕ}
    (D₁ : OperandLetters.Design) {R₁ : ℝ} (hR : 0 < R₁) (δ₁ : ℝ)
    (rows : Fin m₀ → MarkedWindows.Row B₀ κ C₀ ι h₁ d₁ P₁ (β.envₚ side price) X)
    (program : ∀ a, (rows a).Program (D₁.pair.term R₁ false) (D₁.pair.term R₁ true))
    (order : Fin n₁ ≃ Fin m₀ × Fin P₁) (perm : Equiv.Perm (Fin n₁))
    (cal : ∀ a, (rows a).Calculation) (length : n₂ = n₁) (size : len = n₂)
    (dir : Bool) (l₁ : ℕ)

local notation "programs₀" => (fun a => MarkedWindows.Row.Program.onGrid
  (MarkedWindows.Row.Program.untransfer (program a)) p δ₁)
local notation "actual₀" =>
  receiverObservation rows order perm LogBound.Test.H programs₀ cal length dir q l₁
local notation "charge₀" => (r.round.k i : ℝ) ^ (FiveData.α g) * VolumeComparison.tick n

set_option maxHeartbeats 400000 in
/-- One successful witness supplies the same charged tuple to both signs.
At each matched pair the slot input is the conclusion of
`BeltRows.one_slot` after identifying the lead and the common hub.
Every arc position occurs because the matching is a permutation. -/
theorem FiveData.WitnessAxes.two_signs
    (wit : LocalSplitting.SuccessWitness p len)
    {ψ : wit.R.A ↪ block.L} {axis : gates.Shared → (g.internal z.1.1.2.1).L} {ε C' : ℝ}
    (ax : g.WitnessAxes ν block wit.R gates ψ axis ε C')
    (ready : g.Ready env δ Q C) (hσ : wit.R.σ = z.1.1.2.2.2 ν)
    (copies : WindowCopies h len) (written : g.lead z.1.1.2.1 = block.pad copies)
    (tup : block.L → ℂ_[p]) (assigned : ∀ a, tup (ψ a) = wit.R.a a)
    (lower : ∀ l : gates.Shared, tup l =
      ((g.five d pool ν hb).internal.receiver z.1.1.2.1).x (axis l) *
      ReceiverRows.restrict (g.internal z.1.1.2.1).slot (cover.lower u) (axis l) ^
        (((g.five d pool ν hb).internal.receiver z.1.1.2.1).wind (axis l) : ℕ))
    (hub : Fin len → Hubs.Row p (v.ordinary + v.privateDim))
    (both : ∀ v₀,
      let c := wit.lists.forward v₀
      (let row := (block.rows c).mark true q
       ∀ b, AbsoluteM (wit.R.σ.comp block.ι) tup (row.gate b).val ∧
         AbsoluteM (wit.R.σ.comp block.ι) tup (row.gate b).inv) →
      (actual₀).minus (Fin.cast size c) = (hub v₀).limit (cover.lower u) ∧
      PlusSlot D₁ hR p δ₁ rows program order perm .H cal length
        (Fin.cast size c) dir l₁ pool.deluge.lift (wit.R.σ.comp block.ι) tup
        (Parameters.atCharge (decode _ (z.1.2.2 ν g.u))
          (congrArg (· * VolumeComparison.tick n) hw)) (block.rows c))
    (scored : ∀ c,
      let test := ((block.rows c).mark true q).test
      test.Scored (.frost .full) charge₀ 0 (pool.deluge.ι ∘ frostScalars p test.score charge₀)) :
    (∀ v₀, (actual₀).minus (Fin.cast size (wit.lists.forward v₀)) =
      (hub v₀).limit (cover.lower u)) ∧
    g.WitnessWindows (z := z) ν hb pool block wit.R hw gates cover u
      (fun c => (actual₀).plus (Fin.cast size c)) := by
  have : NeZero (v.ordinary + v.privateDim) :=
    ⟨(Nat.zero_lt_of_lt (block.slot gates.time).isLt).ne'⟩
  obtain ⟨ht, herr, ho, he, hS, hne, hlo, hhi, hC, ha, hdepth, hdeep⟩ := ax
  obtain ⟨x₁, wind, slot, -, coord⟩ := g.receiver_at_witness (z := z) (H := h)
    ready hb ν copies block written hw gates wit.R hσ ψ ht herr ho axis he hS
    (g.internal z.1.1.2.1).slot cover hne hlo hhi hC ha hdepth hdeep pool
  obtain ⟨roots, shared, conv, -⟩ := coord u
  have same : tup = fun l => x₁ l * ReceiverRows.restrict slot u l ^ wind l := by
    funext l
    by_cases hit : ∃ a, ψ a = l
    · obtain ⟨a, rfl⟩ := hit
      exact (assigned a).trans (roots a).symm
    have outside : l ≠ gates.time ∧ l ∉ gates.errors := by
      refine ⟨fun e => hit ⟨wit.R.time, ht.trans e.symm⟩, ?_⟩
      rw [herr]
      rintro ⟨a, _, rfl⟩
      exact hit ⟨a, rfl⟩
    exact (lower ⟨l, outside⟩).trans (shared ⟨l, outside⟩).symm
  have per := fun v₀ : Fin len => both v₀ (by
    rw [same]
    exact (conv (wit.lists.forward v₀)).1)
  refine ⟨fun v₀ => (per v₀).1, ?_⟩
  have ax' : g.WitnessAxes ν block wit.R gates ψ axis ε C' :=
    ⟨ht, herr, ho, he, hS, hne, hlo, hhi, hC, ha, hdepth, hdeep⟩
  refine ax'.belt_windows D₁ hR δ₁ rows program order perm cal length size dir l₁ tup
    assigned lower ?_ scored
  intro c
  obtain ⟨v₀, rfl⟩ := wit.lists.forward.surjective c
  exact (per v₀).2

end MarkedCatalogue
end
end SectionConjecture.LogBound
