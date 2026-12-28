import SectionConjecture.LogBound.MarkedWindows.WindowOnCharge

/-!
# Two slots on the same physical row of a compiled pair

The plus slot uses the same arc window, width, charge, bell and
frozen leaf equations as the negative comparison. The final two
gates enter only the plus slot. This is the row comparison for
`PricePlan.OperandPairs.KeySlots` in the H reading.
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

local instance oneSlotSky : InterpolationSystem := recovery.sky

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
attribute [local instance] SignedSamples.GateBlock.fintype SignedSamples.GateBlock.field
  SignedSamples.GateBlock.number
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
local instance oneBeltLaws : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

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
local notation "lo" iY:max => Eq.symm (valued_layout (Y := reg₀) (pages₀)
  τ box side valuation t l P d q iY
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
        (PhysicalWindows.active
          (rows (MarkedWindows.order physical perm LogBound.Test.H (Fin.cast len ia)).1).run)))
local notation "sample₀" => (fun x => cast (congrArg
    (fun w => (Matrix (Fin (P * w) × (reg₀) l) (Fin (P * w) × (reg₀) l) ℂ)ˣ)
    (congrFun hwidth l)) (ValuedAction.Gate.matrix (U x) l))

local notation "rec₁" => MarkedWindows.Row.Program.relReceiver
    (MarkedWindows.Row.Program.untransfer (prog (Prod.fst loc₀))) (c (Prod.fst loc₀)) LogBound.Test.H

set_option maxHeartbeats 400000 in
/-- The two inputs at a single matched pair before passing to all positions.
Terminal gates only enter the second conclusion. -/
theorem one_slot [DecidableEq arc.Y] [dec : DecidableEq common.Y]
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
    (hc₁ : ∀ x, AbsoluteM ((σ₀).comp common.φ) (tuple₀) ((rawCommon).placement.gates x).val)
    (hc' : ∀ x, AbsoluteM ((σ₀).comp common.φ) (tuple₀) ((rawCommon).placement.gates x).inv)
    (leaf : ∀ (x : (design₀).α) ha hi, (sample₀) x = frozenUnit E ((σ₀).comp arc.φ) y
      (pulled e) ((rawArc).placement.gates x) ha hi)
    (terminal : ∀ (b : Bool) ha hi, ScanReading.replicate (P * d (τ l))
      ((show ValuedAction.Gate (W₀) (reg₀) from (rec₁).T b).matrix l) =
      frozenUnit E ((σ₀).comp arc.φ) y (pulled e) ((rawArc).last b) ha hi)
    (charge : (W₀).t l = par.charge (τ l) a₀)
    (bell : (W₀).bell l = ⟨(W₀).t l,
      E.up (RowLaws.Parameters.atCharge (PriceRows.price par (τ l) a₀ zf).2 charge.symm), .east⟩)
    (scored : (((mark₀ common).rows ic).mark false (raw₀)).test.Scored (.frost box)
      (par.charge (τ l) a₀) 0 (E.ι ∘ g.w ic))
    (conv :
      let r := ((mark₀ arc).rows ia).mark true (raw₀)
      ∀ i, AbsoluteM ((σ₀).comp arc.φ) y (r.gate i).val ∧
        AbsoluteM ((σ₀).comp arc.φ) y (r.gate i).inv)
    {n₂ : ℕ} (size : N = n₂) (length : n₂ = n₀) :
    let : Nonempty (((mark₀ common).suite false).Q ic) := ⟨Sum.inl none⟩
    (receiverObservation rows physical perm .H grid₀ c length dir (raw₀) l).minus
      (Fin.cast size ia) = (g.row ic common.slot zf).limit z ∧
    PlusSlot (design₀) (PriceRows.units hk (τ l) j₀).R_pos p₀ δ rows prog physical perm
      .H c length (Fin.cast size ia) dir l E ((σ₀).comp arc.φ) y
      (PriceRows.price par (τ l) a₀ zf).2
      ((mark₀ arc).rows ia) := by
  subst n₂
  let : Nonempty (((mark₀ common).suite false).Q ic) := ⟨Sum.inl none⟩
  have grid : (mark₀ arc).rows ia = ((rawArc).gridSheet p₀ δ (sign₀) dir).data :=
    arc.paid.grid_rows (M := cap) p₀ hδ dir ia
  constructor
  · have ag : ∀ x, AbsoluteM ((σ₀).comp arc.φ) y ((rawArc).placement.gates x).val ∧
        AbsoluteM ((σ₀).comp arc.φ) y ((rawArc).placement.gates x).inv := by
      rw [grid] at conv
      exact conv
    exact negative (τ := τ) (l := l) box side valuation hδ dir norm weight hq arc common
      rows prog physical perm c len ia ic step g zf E z hwidth U family hr own e hp hU eq
      pos same y hω tags hs hs₀ (fun x => (ag x).1) (fun x => (ag x).2) hc₁ hc'
      (fun x => leaf x (ag x).1 (ag x).2) charge bell (by rw [charge]; exact scored)
  · exact PlusSlot.of_window (design₀) (PriceRows.units hk (τ l) j₀).R_pos p₀ δ
      rows prog physical perm .H c len ia dir l E ((σ₀).comp arc.φ) y
      (PriceRows.price par (τ l) a₀ zf).2 ((mark₀ arc).rows ia)
      hp U hU eq (port₀ e)
      (ValuedProducts.plain_reindex (Y := reg₀) side valuation (safe₀) 0 t q e)
      (days₀) hwidth (arc.order ia).2 pos (rawArc)
      (valued_layout (Y := reg₀) (pages₀) τ box side valuation t l P d q e
        (arc.order ia).2 step)
      grid charge bell leaf terminal

end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
