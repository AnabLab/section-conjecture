import SectionConjecture.LogBound.PriceChange.BeltForms
import SectionConjecture.LogBound.PriceChange.ValuedNegative
import SectionConjecture.LogBound.PriceChange.RcvStore

/-!
# Reading the negative sign of a compiled pair of belts

Trchoice 407–425 and Lemma 22.2. The negative test forgets both
terminal gates. This lets the common receiver use the internal
instruction while retaining the original compiled test and hub row.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical

local instance beltNegativeSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J α η' : ℝ} (v : Moving ι k J α) (η : ℝ) (s : Program k η' J α)

variable (n : ℕ) (M : Reg ℕ) (P : ℕ) [NeZero P] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R : Type} {m m' : Menu} (hm : v.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : (Reg.prod (v.page η n) (M.prod (scalarPage s n))).Dyadic)
    (τ : ℕ → ℕ) (l : ℕ)

local notation "design₀" => pairDesign fit F q hc K hz

open OperandLetters PlacementMean
attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports
attribute [local instance] SignedSamples.GateBlock.fintype SignedSamples.GateBlock.field SignedSamples.GateBlock.number
open Tensor PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry
open Schanuel.ShiftedLattice OAI.Analysis FlagTests ValuedCenter
open scoped ValuedScan

variable [HasFullValueGroup] {β : ChargeScale ℕ} (box : DenseValueField)
    (side : ℕ → Side) (valuation : ∀ j, NonarchimedeanPrice ℂ (β.t j))
    {p₀ : ℕ} [Fact p₀.Prime]

open MarkedWindows RowLaws VolumeComparison.PriceSelection JointPlan
open Nonstandard Grid ValuedLattice DigitWindows
open Flags DigitBlocks ScalarCopy Ranks Realization
open MarkedWires ShortTranslations FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
open PolyAction PolynomialFrames RegisterMatch JointFlags NominatedFrames TorusCovariance
open TerminalFrames EndpointFlags TorusActions FourierFrames OrderedBounds
open FrequencySlots ValuedAction PhysicalWindows Volume Pivot
open Schanuel.ShiftedLattice Schanuel.Circuit
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec Lifts.finite
  MarkedWindows.Row.ne EndpointFlags.Paths.group
attribute [local instance] SignedSamples.MarkedRows.fintype SignedSamples.MarkedRows.field
  SignedSamples.MarkedRows.number Suite.field Suite.number Suite.finite Suite.rows Suite.cols
  Suite.inhabited
local instance : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

variable [OperatorBounds] {K₁ : Region} {Z : Systems} {Sh : Polylogarithm.Shape}
    {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}
    {lay : RegisterMatch.Layout Z Sh I d₀} {i₀ : Sh.Q} {C₀ : lay.shape.Code}
    {X₀ : Type} [PseudoMetricSpace X₀] {r₀ h₁ d₁ n₀ : ℕ}
    {hk : 2 ≤ k} {j₀ N : ℕ} {par : RowLaws.Parameters} {cap δ strike : ℝ} {env : Envelope}
    (hδ : 0 < δ) (dir : Bool) (norm weight : ℝ) (hq : |strike| ≤ cap)

local notation "paid₀" x:max => lastRows (c₀ := par) v η s n M P d hm hm' fit F q hc K hz D hw
  (τ l) (BeltRows.p x) (BeltRows.b x) (BeltRows.φ x) (BeltRows.u x) (BeltRows.S x)
  (BeltRows.last x) (BeltRows.slot x) (BeltRows.wind x) (BeltRows.shift x)
  (BeltRows.order x) (BeltRows.ξ x) (BeltRows.T x)
local notation "mark₀" x:max =>
  SignedSamples.GateBlock.marked (BeltRows.compiled x p₀ hδ dir) norm weight hq
local notation "sign₀" => PeriodBounds.signal k j₀
local notation "raw₀" => (VolumeComparison.Level.R (PriceRows.units hk (τ l) j₀) * strike)
local notation "W₀" => ChargeScale.envₚ β side valuation

namespace BeltRows

variable {v η s n M P d hm hm' fit F q hc K hz D hw τ l}

section Storage

omit [OperatorBounds] [HasFullValueGroup] in
set_option maxHeartbeats 400000 in
private theorem stored_at (a : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw
    (τ l) par N hk j₀ cap δ env) (j : a.A)
    (family : ∀ z, CuspPath.Family s.P s.o s.d (band s.ι s.p z))
    (hr : s.mesh = tateMesh family) (own : ↑s.o.2.1 ⊆ Set.range s.φ)
    (x : (design₀).I) :
    Stored a.φ (paid₀ a).s
      ((hLetter v η s n M P d hm hm' fit F q hc K hz D hw (τ l) a.p a.b (fun _ => a.ξ)
        j x).gate ((a.b j).axis true) ((a.b j).axis false) 1 1 a.φ IsPrimitiveRoot.one) :=
  hLetter_stored v η s n M P d hm hm' fit F q hc K hz D hw (τ l) a.p a.b
    (fun _ => a.ξ) a.φ a.last j (a.order_eq j) a.mesh
    ((a.p j).moving.chart_stored η (a.b j) a.φ n (τ l) (a.routes j) (a.inputs j) hm)
    (s.scalar_stored a.φ n (τ l) family hr own a.cover hm') x

omit [OperatorBounds] [HasFullValueGroup] in
set_option maxHeartbeats 400000 in
private theorem internal_grid (a : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw
    (τ l) par N hk j₀ cap δ env) (ic : Fin N) :
    MarkedWindows.beforeLast ((mark₀ a).rows ic) =
      (((paid₀ a).internal.row ic).gridSheet p₀ δ (sign₀) dir).data :=
  congrArg MarkedWindows.beforeLast (a.paid.grid_rows (M := cap) p₀ hδ dir ic)

end Storage

variable (arc common : BeltRows v η s n M P d hm hm' fit F q hc K hz D hw
    (τ l) par N hk j₀ cap δ env)

variable (rows : Fin r₀ → MarkedWindows.Row lay K₁ C₀ i₀ h₁ d₁ P (β.envₚ side valuation) X₀)
    (prog : ∀ j, (rows j).Program
      ((pairDesign fit F q hc K hz).pair.term (PeriodBounds.signal k j₀) false)
      ((pairDesign fit F q hc K hz).pair.term (PeriodBounds.signal k j₀) true))
    (physical : Fin n₀ ≃ Fin r₀ × Fin P) (perm : Equiv.Perm (Fin n₀))
    (c : ∀ j, (rows j).Calculation) (len : N = n₀) (ia ic : Fin N)

local notation "loc₀" => MarkedWindows.order physical perm LogBound.Test.H (Fin.cast len ia)
local notation "reg₀" => PhysicalWindows.active (MarkedWindows.Row.run (rows (Prod.fst loc₀)))
local notation "grid₀" => (fun z => MarkedWindows.Row.Program.onGrid
  (MarkedWindows.Row.Program.untransfer (prog z)) p₀ δ)

local notation "pages₀" => Reg.prod (v.page η n) (M.prod (scalarPage s n))
local notation "safe₀" => Reg.safe (FixedPorts.atDays (pages₀) τ) (ChargeScale.frost β box)
local notation "days₀" => (fun j => d (τ j))

variable (step : β.step l = VolumeComparison.tick (τ l))

local notation "product₀" iY:max =>
    ValuedReading.Product.reindex (T := reg₀) (ValuedProducts.both side valuation (safe₀) 0 t q) iY
local notation "port₀" iY:max => ValuedProducts.reindexedLeg (Y := reg₀) side valuation (safe₀) 0 t q iY

variable {pool : Fountain p₀} {a₀ : par.Λ}
    (g : FrostTest par (((common.compiled p₀ hδ dir).marked norm weight hq).suite false) pool a₀)
    {I₀ : Type} (zf : Frost par (τ l) I₀ p₀)
    (E : LocalPriceExtension p₀) (z : UnitGrid.Torus p₀ (par.ordinary + par.privateDim))

open FixedPorts

local notation "rawArc" => Banks.row (paid₀ arc) ia
local notation "rawCommon" => Banks.row (paid₀ common) ic
local notation "rl" iY:max => receiverLeg (P := P) (m := days₀) (product₀ iY) (port₀ iY) l
local notation "lo" iY:max => Eq.symm (valued_layout (Y := reg₀) (pages₀) τ box side valuation t l P d q iY
  (Prod.snd (BeltRows.order arc ia)) step)
local notation "layoutEq" iY:max => congrArg BeltLayout.M (lo iY)
local notation "addrA" => Prod.fst (BeltRows.order arc ia)
local notation "addrC" => Prod.fst (BeltRows.order common ic)
local notation "σ₀" => Prod.fst (PriceRows.price par (τ l) a₀ zf)
local notation "tuple₀" => (fun x => FrostTest.x g x *
  ReceiverRows.restrict (BeltRows.slot common) z x ^ (FrostTest.wind g x : ℕ))
local notation "pulled" iY:max =>
    Equiv.trans (rl iY) (Equiv.cast (congrArg PortLayout.port (Eq.symm (layoutEq iY))))

variable (hwidth : (rows (MarkedWindows.order physical perm LogBound.Test.H (Fin.cast len ia)).1).m =
      (fun j => d (τ j)))
    (U : (pairDesign fit F q hc K hz).α → ValuedAction.Gate (β.envₚ side valuation)
      ((belt P ((rows (MarkedWindows.order physical perm LogBound.Test.H (Fin.cast len ia)).1).m)).prod
        (PhysicalWindows.active (rows (MarkedWindows.order physical perm LogBound.Test.H (Fin.cast len ia)).1).run)))
local notation "sample₀" => (fun x => cast (congrArg
    (fun w => (Matrix (Fin (P * w) × (reg₀) l) (Fin (P * w) × (reg₀) l) ℂ)ˣ)
    (congrFun hwidth l)) (ValuedAction.Gate.matrix (U x) l))

set_option maxHeartbeats 400000 in
/-- The negative comparison at the successful pair ia, ic, with the hub
row of precisely the issued common block. Either list can use the original
or reset terminal actions. Read the scalar at the two designated slots. -/
theorem negative [DecidableEq arc.Y] [dec : DecidableEq common.Y]
    (family : ∀ z, CuspPath.Family s.P s.o s.d (band s.ι s.p z))
    (hr : s.mesh = tateMesh family) (own : ↑s.o.2.1 ⊆ Set.range s.φ)
    (e : ∀ j, ((safe₀) ◇ ampR (safe₀) q).toReg j ≃ (reg₀) j)
    (hp : (product₀ e).Plays)
    (hU : U (design₀).pair.o = ValuedAction.Gate.identity (W₀) _)
    (eq : (prog (loc₀).1).code = WireScan.compile hp
      ((design₀).pair.sealed (PriceRows.units hk (τ l) j₀).R_pos false)
      ((design₀).pair.sealed (PriceRows.units hk (τ l) j₀).R_pos true) hU)
    (pos : (loc₀).2 = (arc.order ia).2)
    (same : (arc.order ia).2 = (common.order ic).2)
    (y : arc.Y → ℂ_[p₀]) {ω : ℂ_[p₀]} (hω : IsPrimitiveRoot ω (P * d (τ l)))
    (tags : ∀ t,
      AbsoluteM (σ₀) y (((arc.p addrA).moving.chartTags η (arc.b addrA).wire n (τ l)) t).val ∧
      AbsoluteM (σ₀) (tuple₀)
        (((common.p addrC).moving.chartTags η (common.b addrC).wire n (τ l)) t).val ∧
      ∀ j : Fin (P * d (τ l)),
        evalM (σ₀) (FourierPump.phase (arc.ax true) (arc.ax false) (P * d (τ l)) 1 ω 1 y j 0)
          (((arc.p addrA).moving.chartTags η (arc.b addrA).wire n (τ l)) t).val =
        evalM (σ₀) (FourierPump.phase (common.ax true) (common.ax false)
          (P * d (τ l)) 1 ω 1 (tuple₀) j 0)
          (((common.p addrC).moving.chartTags η (common.b addrC).wire n (τ l)) t).val)
    (hs : y ∘ arc.ξ = (tuple₀) ∘ common.ξ)
    (hs₀ : ∀ t, AbsoluteM ((σ₀).comp s.φ) ((tuple₀) ∘ common.ξ) (s.chartUnits n (τ l) hm' t).val)
    (ha : ∀ x, AbsoluteM ((σ₀).comp arc.φ) y ((rawArc).placement.gates x).val)
    (ha' : ∀ x, AbsoluteM ((σ₀).comp arc.φ) y ((rawArc).placement.gates x).inv)
    (hc₁ : ∀ x, AbsoluteM ((σ₀).comp common.φ) (tuple₀) ((rawCommon).placement.gates x).val)
    (hc' : ∀ x, AbsoluteM ((σ₀).comp common.φ) (tuple₀) ((rawCommon).placement.gates x).inv)
    (hV : ∀ x : (design₀).α, (sample₀) x = frozenUnit E ((σ₀).comp arc.φ) y
      (pulled e) ((rawArc).placement.gates x) (ha x) (ha' x))
    (charge : (W₀).t l = par.charge (τ l) a₀)
    (bell : (W₀).bell l = ⟨(W₀).t l,
      E.up (RowLaws.Parameters.atCharge (PriceRows.price par (τ l) a₀ zf).2 charge.symm), .east⟩)
    (scored : (((mark₀ common).rows ic).mark false (raw₀)).test.Scored (.frost box)
      ((W₀).t l) 0 (E.ι ∘ g.w ic)) :
    let : Nonempty (((mark₀ common).suite false).Q ic) := ⟨Sum.inl none⟩
    (receiverObservation rows physical perm .H grid₀ c len dir (raw₀) l).minus ia =
      (g.row ic common.slot zf).limit z := by
  let Cg := (common.compiled p₀ hδ dir).marked norm weight hq
  let : DecidableEq Cg.L := dec
  let : Nonempty ((Cg.suite false).Q ic) := ⟨Sum.inl none⟩
  have hrow := internal_grid (τ := τ) (l := l) (p₀ := p₀) hδ dir norm weight hq common ic
  have hsA := stored_at (τ := τ) (l := l) arc addrA family hr own
  have hsC := stored_at (τ := τ) (l := l) common addrC family hr own
  refine arithmeticBanks_negative (hk := hk) (b₀ := τ l) (j₀ := j₀)
    v η s n M P d hm hm' fit F q hc K hz D hw τ l
    arc.p arc.b (fun _ => arc.ξ) arc.φ arc.u arc.S arc.last arc.slot arc.wind arc.shift arc.order
    box side valuation strike δ dir rows prog physical perm c len ia ic e step
    Cg g zf E z
    common.p common.b (fun _ => common.ξ) common.u common.last common.order hwidth U
    (PriceRows.units hk (τ l) j₀).R_pos hp hU eq
    (ValuedProducts.plain_reindex (Y := reg₀) side valuation (safe₀) 0 t q e) pos same hrow
    y hω ?_ hs hs₀ hsA hsC ha ha' hc₁ hc' hV charge bell scored
  simp only [arc.axis, common.axis]
  exact tags

end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
