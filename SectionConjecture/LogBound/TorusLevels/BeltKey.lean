import SectionConjecture.LogBound.PriceChange.JoinedSlot
import SectionConjecture.LogBound.TorusLevels.HKey
import SectionConjecture.LogBound.TorusLevels.BeltPairs

/-!
# The two belt readings on the issued H key

Use the actual unpadded row in each compiled belt. The arc position is
the image of the common position under the permutation of the same success
witness that gives the root tuple. Both signs use its coefficient embedding.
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
  (T : OperandLetters.Instructions (2 * f.π.a) d g.Active)

open SignedSamples OperandSheets OperandCosts
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {g P hi V T} {η : ℝ} (hη : 0 < η) (cost : Placements.Prices g i z T.limit)
    (main : ∀ n j, (g.issuedCounts P hi V T).start j ≤ n →
      ∀ ν y τ, P.Label → g.FittedAt P hi V T η n j ν y τ)
    (common : ∀ n j, (g.issuedCounts P hi V T).start j ≤ n →
      ∀ ν y, P.Label → g.FittedAt P hi V T η n j ν y .H)

variable {τ : ℕ → ℕ} {l₁ j : ℕ}

local notation "day₁" => (τ l₁)
local notation "count₁" => PricePlan.issuedCounts g P hi V T
local notation "params₁" => PricePlan.params g i P
local notation "pair₁" =>
  beltPairs (g := g) (P := P) (hi := hi) (V := V) (T := T) hη cost main common
local notation "k₁" => (r.round.k i : ℝ)
local notation "margin₁" => Placements.fixedMargin (r.round.k i) η j
local notation "delta₁" => Placements.fixedMargin_pos hη (P.two w.w) j

variable (hn : (g.issuedCounts P hi V T).start j ≤ τ l₁)
    (ν : Request (2 * f.π.a) d) (y : g.Active) (ξ : (g.mesh P j).mesh.Q) (dir : Bool)
    (obs : (g.params i P).Point p P.Label (Request (2 * f.π.a) d) (τ l₁))

local notation "label₁" => Prod.fst (Prod.snd (Prod.fst (Prod.fst obs)))
set_option quotPrecheck false in
local notation "key₁" => (Presc.mk ν LogBound.Test.H y ξ dir : Presc g.Active (g.mesh P j).mesh.Q (2 * f.π.a) d)
local notation "arc₁" => PacketBlocks.arc (OperandPairs.packet (pair₁)) hn (key₁) rfl
local notation "len₁" => Counts.len (count₁) day₁ j ν y
local notation "weight₁" => (Counts.price (count₁) day₁ j ν y LogBound.Test.H : ℝ)
local notation "first₁" => MarkedCatalogue.ArcGates.lead (arc₁) (weight₁) (label₁)
local notation "second₁" => MarkedCatalogue.ArcGates.internal (arc₁) (weight₁) (label₁)
local notation "bound₁" => PricePlan.strike_bound g P ξ
local notation "rate₁" => VolumeComparison.Level.R (PriceRows.units (P.two w.w) day₁ j)
local notation "raw₁" => ((rate₁) * (ξ : ℝ))
local notation "zf₁" => P.atReceiver w.w d (params₁) obs ν

open OAI.Analysis.Harmonic Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open SeedEstimates SeedEstimates.ArchSlice
open scoped Alphabet Classical Grid

local instance joinedPacketSky : InterpolationSystem := recovery.sky
attribute [local instance] WindowErrors.Arch.nonzero mask_full Sampling.full
attribute [local instance] Suite.field Suite.number Suite.finite Suite.rows Suite.cols
  Suite.inhabited MarkedRows.field MarkedRows.number MarkedRows.fintype Parameters.finite
  Counts.finite WindowPrograms.finite

variable {B₁ : Type} [Fintype B₁] {ι₁ : B₁ → Type} [∀ z, Finite (ι₁ z)]
    {J α η₀ η' : ℝ} {v : ArchSlice.Moving ι₁ ((r.round.k i : ℝ)) J α}
    {s₁ : SeedEstimates.Program ((r.round.k i : ℝ)) η' J α}
    {n₁ : ℕ} {M : Reg ℕ} {P₁ : ℕ} [NeZero P₁] {d₁ : ℕ → ℕ} [∀ i, NeZero (d₁ i)]
    {R : Type} {m₁ m' : Menu} {hm : v.prep.meal.menu = m₁} {hm' : s₁.prep.meal.menu = m'}
    {t₁ C ζ : ℝ} {r₁ : R → List ℝ} {fit : Fits (Sum.elim (pairSites ((r.round.k i : ℝ)) m₁ m') r₁) t₁}
    {F : SignalTerms.Tree R} {q : ℕ} {hc₁ : 0 < C} {K : ℝ} {hz : 0 < ζ}
    {D₁ : DigitLayout (v.page η₀ n₁) M (scalarPage s₁ n₁) (pairSites ((r.round.k i : ℝ)) m₁ m') r₁}
    {hw₁ : ((v.page η₀ n₁).prod (M.prod (scalarPage s₁ n₁))).Dyadic}

local notation "design₁" => pairDesign fit F q hc₁ K hz

section
set_option maxHeartbeats 400000

variable (arc base : BeltRows v η₀ s₁ n₁ M P₁ d₁ hm hm' fit F q hc₁ K hz D₁ hw₁
      (τ l₁) (g.params i P) ((g.issuedCounts P hi V T).len (τ l₁) j ν y) (P.two w.w) j g.cutoff (Placements.fixedMargin (r.round.k i) η j) g.env)
    (hd : (pairDesign fit F q hc₁ K hz) = T.design (τ l₁) j ν y .H)
    (lead : main (τ l₁) j hn ν y .H (obs.1.1.2.1) = arc.atDesign hd)
    (inside : common (τ l₁) j hn ν y (obs.1.1.2.1) = base.atDesign hd)

include lead inside in
set_option maxHeartbeats 400000 in
/-- Both marks at the label of this observation. The equalities of fitted
banks can be supplied after changing the presentations of the occurrences
using `BeltRows.observed_atDesign`. Only the marked rows are transported. -/
theorem beltPairs_marks :
    first₁ = (arc.compiled p (delta₁) dir).marked g.allowance (weight₁) (bound₁) ∧
    second₁ = (base.compiled p (delta₁) dir).marked g.allowance (weight₁) (bound₁) := by
  have h₁ := beltPairs_first (g := g) (P := P) (hi := hi) (V := V) (T := T)
    hη cost main common hn ν y ξ dir (label₁)
  have h₂ := beltPairs_second (g := g) (P := P) (hi := hi) (V := V) (T := T)
    hη cost main common hn ν y ξ dir (label₁)
  rw [lead] at h₁
  rw [inside] at h₂
  have ha := h₁.trans (arc.atDesign_compiled hd p (delta₁) dir)
  have hb := h₂.trans (base.atDesign_compiled hd p (delta₁) dir)
  exact ⟨congrArg (fun m => GateBlock.marked m g.allowance (weight₁) (bound₁)) ha,
    congrArg (fun m => GateBlock.marked m g.allowance (weight₁) (bound₁)) hb⟩

open VolumeComparison.Puiseux Flags RecoveredTables Nonstandard Grid
open DigitBlocks MarkedWires ShortTranslations ScalarCopy
open PolyAction PolynomialFrames PadicSchanuel
open TorusCovariance OrderedBounds EndpointFlags RegisterMatch MarkedWindows

variable {C₀ : ℝ} {b₀ : TraceBounds f.π.a}
    (h : (beltPairs (g := g) (P := P) (hi := hi) (V := V) (T := T) hη cost main common).packet.Covers Y b₀) (hp : ((beltPairs (g := g) (P := P) (hi := hi) (V := V) (T := T) hη cost main common).packet.gates h).Prices)
    (ht : b₀.Ready w.w r E D B U.W t i C₀) (hc : C₀ ≤ g.env.C)
    [HasFullValueGroup] (pool : Fountain p) (hs : IsSquare ((τ l₁) + 1))
    (wit : LocalSplitting.SuccessWitness p ((g.issuedCounts P hi V T).len (τ l₁) j ν y))
    {N : ℕ} (cover : Hubs.RootCover p ((g.params i P).ordinary + (g.params i P).privateDim) N)
    (u : UnitGrid.Torus p N)

local notation "book₁" => Counts.Gates.programs (PacketBlocks.gates (OperandPairs.packet (pair₁)) h)
  ht hc hp
local notation "q₁" => Prescribed.five (WindowPrograms.rows (book₁)) day₁ j hn (key₁) rfl
local notation "hb₁" => Nat.le_trans (Counts.three (count₁) j) hn
set_option quotPrecheck false in
local notation "level₁" => (⟨(q₁).u, (q₁).one⟩ :
  {a : (params₁).Λ // 1 ≤ (params₁).weight a})
local notation "sigma₁" => Prod.snd (Prod.snd (Prod.snd (Prod.fst (Prod.fst obs)))) ν
local notation "copies₁" => WindowCopies.common (Counts.positive (count₁) day₁ j hn ν) y

variable [OperatorBounds] {κ : Region} {Z : Systems} {S : Polylogarithm.Shape}
    {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}
    {B₀ : RegisterMatch.Layout Z S I d₀} {ι : S.Q} {C₂ : B₀.shape.Code}
    {β : ChargeScale ℕ} {side : ℕ → Side}
    {price₀ : ∀ l, NonarchimedeanPrice ℂ (β.t l)}
    {X : Type} [PseudoMetricSpace X] {n₀ n₂ m₀ d₂ h₁ : ℕ}
    (rows : Fin m₀ → MarkedWindows.Row B₀ κ C₂ ι h₁ d₂ P₁ (β.envₚ side price₀) X)
    (program : ∀ a, (rows a).Program (((pairDesign fit F q hc₁ K hz)).pair.term ((PriceRows.units (P.two w.w) (τ l₁) j).R) false)
      (((pairDesign fit F q hc₁ K hz)).pair.term ((PriceRows.units (P.two w.w) (τ l₁) j).R) true))
    (order : Fin n₀ ≃ Fin m₀ × Fin P₁) (perm : Equiv.Perm (Fin n₀))
    (cal : ∀ a, (rows a).Calculation) (length : n₂ = n₀) (size : ((g.issuedCounts P hi V T).len (τ l₁) j ν y) = n₂)
    {δ F₁ F₂ : ℝ}

local notation "grid₁" => (fun a => MarkedWindows.Row.Program.onGrid
  (MarkedWindows.Row.Program.untransfer (program a)) p (margin₁))
local notation "actual₁" =>
  receiverObservation rows order perm LogBound.Test.H grid₁ cal length dir (raw₁) l₁
set_option quotPrecheck false in
local notation "costs₁" =>
  ((pair₁).packet.main day₁ j hn (key₁) (label₁)).block.LocalCosts r.window.toBand y.1.exponent
    (pair₁).packet.growth F₁ F₂ (PacketBlocks.orders hn (key₁)) ⟨p, Fact.out⟩ (sigma₁)
set_option quotPrecheck false in
local notation "gates₁" =>
  (first₁).LeadGates r.window.toBand (q₁).σ (q₁).rate (q₁).count ⟨p, Fact.out⟩
    g.env.pivots (F₁ + F₂) (sigma₁)
set_option quotPrecheck false in
local notation "weighted₁" =>
  (params₁).weight (q₁).u = (r.round.k i : ℝ) ^ (q₁).α
local notation "env₁" => ChargeScale.envₚ β side price₀

include lead inside in
set_option maxHeartbeats 400000 in
/-- The physical hypothesis of `OperandPairs.at_one_H_key` on the two
actual registered lists. Both signs use the coefficient map of the
observation, identified with the receiver pin by the caller. -/
theorem beltPairs_keySlots [DecidableEq arc.Y] [DecidableEq base.Y]
    (tup : (first₁).L → ℂ_[p])
    (family : ∀ z, CuspPath.Family s₁.P s₁.o s₁.d (SeedEstimates.band s₁.ι s₁.p z))
    (hr : s₁.mesh = tateMesh family) (own : ↑s₁.o.2.1 ⊆ Set.range s₁.φ)
    (step : β.step l₁ = VolumeComparison.tick day₁)
    (charge : (env₁).t l₁ = (params₁).charge day₁ (q₁).u)
    (bell : (env₁).bell l₁ = ⟨(env₁).t l₁, pool.deluge.lift.up
      (RowLaws.Parameters.atCharge (PriceRows.price (params₁) day₁ (q₁).u (zf₁)).2
        charge.symm), .east⟩)
    (slots :
      let ha := (beltPairs_marks (τ := τ) (l₁ := l₁)
        (g := g) (P := P) (hi := hi) (V := V) (T := T) hη cost main common
        hn ν y ξ dir obs arc base (hd := hd) (lead := lead) (inside := inside)).1
      let pt : arc.Y → ℂ_[p] := BeltRows.tupleOf ha tup
      ∀ a, BeltRows.JoinedSlot (τ := τ) (l := l₁)
        side price₀ (delta₁) dir g.allowance (weight₁) (bound₁)
        arc base rows program order perm cal (size.trans length) (wit.lists.forward a) a
        step pool (hb₁) (level₁) (zf₁) (cover.lower u) pt) :
    (pair₁).KeySlots h hp ht hc hn (key₁) rfl pool obs wit cover u
      (design₁) rows program order perm cal length size l₁ tup (sigma₁) := by
  have eqs := beltPairs_marks (τ := τ) (l₁ := l₁)
    (g := g) (P := P) (hi := hi) (V := V) (T := T) hη cost main common
    hn ν y ξ dir obs arc base (hd := hd) (lead := lead) (inside := inside)
  exact BeltRows.slots_of_compiled (τ := τ) (l := l₁)
    side price₀ (delta₁) dir g.allowance (weight₁) (bound₁) arc base rows program order perm cal
    (step := step) (pool := pool) (hb := hb₁) (a₀ := level₁) (zf := zf₁) (z := cover.lower u)
    (first₁) (second₁) eqs.1 eqs.2 tup family hr own charge bell
    size length wit.lists.forward slots

include lead inside hs in
set_option maxHeartbeats 400000 in
/-- Supply the two evaluations for one prescribed H key from the matched
belts, at the original receiver price and raw threshold. The caller gives
the local data of the same successful tuple and one physical comparison
for each original common position. The common scores, arc convergence
and all positive windows are obtained at the issued entry. -/
theorem beltPairs_at_one_H_key [DecidableEq arc.Y] [DecidableEq base.Y]
    (hσ : wit.R.σ = (sigma₁))
    (lc : costs₁)
    (receiver : (q₁).Ready g.env δ g.env.pivots (F₁ + F₂) ∧ (weighted₁) ∧
      (q₁).lead (label₁) = (first₁).pad (copies₁) ∧
      ∃ G₀ : gates₁, G₀.time = lc.time ∧ G₀.errors = lc.errors)
    (tup : (first₁).L → ℂ_[p])
    (axes : ∀ G₀ : gates₁, G₀.time = lc.time → G₀.errors = lc.errors →
      ∃ (ψ : wit.R.A ↪ (first₁).L) (axis : G₀.Shared → ((q₁).internal (label₁)).L) (ε C' : ℝ),
        (q₁).WitnessAxes ν (first₁) wit.R G₀ ψ axis ε C' ∧
        (∀ a, tup (ψ a) = wit.R.a a) ∧
        ∀ l : G₀.Shared, tup l =
          (((q₁).five d pool ν (hb₁)).internal.receiver (label₁)).x (axis l) *
          ReceiverRows.restrict ((q₁).internal (label₁)).slot (cover.lower u) (axis l) ^
            ((((q₁).five d pool ν (hb₁)).internal.receiver (label₁)).wind (axis l) : ℕ))
    (family : ∀ z, CuspPath.Family s₁.P s₁.o s₁.d (SeedEstimates.band s₁.ι s₁.p z))
    (hr : s₁.mesh = tateMesh family) (own : ↑s₁.o.2.1 ⊆ Set.range s₁.φ)
    (step : β.step l₁ = VolumeComparison.tick day₁)
    (charge : (env₁).t l₁ = (params₁).charge day₁ (q₁).u)
    (bell : (env₁).bell l₁ = ⟨(env₁).t l₁, pool.deluge.lift.up
      (RowLaws.Parameters.atCharge (PriceRows.price (params₁) day₁ (q₁).u (zf₁)).2
        charge.symm), .east⟩)
    (slots :
      let ha := (beltPairs_marks (τ := τ) (l₁ := l₁)
        (g := g) (P := P) (hi := hi) (V := V) (T := T) hη cost main common
        hn ν y ξ dir obs arc base (hd := hd) (lead := lead) (inside := inside)).1
      let pt : arc.Y → ℂ_[p] := BeltRows.tupleOf ha tup
      ∀ a, BeltRows.JoinedSlot (τ := τ) (l := l₁)
        side price₀ (delta₁) dir g.allowance (weight₁) (bound₁)
        arc base rows program order perm cal (size.trans length) (wit.lists.forward a) a
        step pool (hb₁) (level₁) (zf₁) (cover.lower u) pt) :
    (pair₁).KeyRead h hp ht hc hn (key₁) rfl pool obs wit cover u size
      F₁ F₂ (actual₁) := by
  refine OperandPairs.at_one_H_key (b := pair₁) (h := h) (hp := hp) (ht := ht) (hc := hc)
    (hn := hn) (e := key₁) (he := rfl) (pool := pool) (hs := hs) (obs := obs)
    (wit := wit) (cover := cover) (u := u) (D₁ := design₁) (rows := rows) (program := program)
    (order := order) (perm := perm) (cal := cal) (length := length) (size := size)
    (l₁ := l₁) (δ := δ) (F₁ := F₁) (F₂ := F₂) hσ lc receiver tup axes ?_
  rw [hσ]
  exact beltPairs_keySlots (τ := τ) (l₁ := l₁)
    (g := g) (P := P) (hi := hi) (V := V) (T := T) hη cost main common
    hn ν y ξ dir obs arc base (hd := hd) (lead := lead) (inside := inside)
    h hp ht hc pool wit cover u rows program order perm cal length size
    tup family hr own step charge bell slots

end
end PricePlan
end
end SectionConjecture.LogBound.TorusLevels
