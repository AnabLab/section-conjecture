import SectionConjecture.LogBound.PriceChange.BeltOne

/-!
# Read the two registered H belts on one actual slot

Trchoice 407–425. The clock, price, decoded copy and the point of the
arc come from a single observation. There is one moving comparison per
pair of matched positions, with all phase evaluations at the same root.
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

local instance joinedSlotSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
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

variable [HasFullValueGroup] {β : ChargeScale ℕ}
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
local instance joinedSlotLaws : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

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
local notation "safe₀" => Reg.safe (FixedPorts.atDays (pages₀) τ) (ChargeScale.frost β DenseValueField.full)
local notation "days₀" => (fun j => d (τ j))

variable (step : β.step l = VolumeComparison.tick (τ l))

local notation "product₀" iY:max =>
    ValuedReading.Product.reindex (T := reg₀) (ValuedProducts.both side valuation (safe₀) 0 t q) iY
local notation "port₀" iY:max =>
  ValuedProducts.reindexedLeg (Y := reg₀) side valuation (safe₀) 0 t q iY

variable (pool : Fountain p₀) (hb : 3 ≤ τ l) (a₀ : {a : par.Λ // 1 ≤ par.weight a})
    {I₀ : Type} (zf : Frost par (τ l) I₀ p₀)
    (z : UnitGrid.Torus p₀ (par.ordinary + par.privateDim))
    (y : arc.Y → ℂ_[p₀])

local notation "receiver₀" base:max =>
  SignedSamples.MarkedRows.receiver par base pool hb a₀ false

open FixedPorts

local notation "rawArc" => Banks.row (paid₀ arc) ia
local notation "rawCommon" => Banks.row (paid₀ common) ic
local notation "rl" iY:max => receiverLeg (P := P) (m := days₀) (product₀ iY) (port₀ iY) l
local notation "lo" iY:max => Eq.symm (valued_layout (Y := reg₀) (pages₀)
  τ DenseValueField.full side valuation t l P d q iY
  (Prod.snd (BeltRows.order arc ia)) step)
local notation "layoutEq" iY:max => congrArg BeltLayout.M (lo iY)
local notation "addrA" => Prod.fst (BeltRows.order arc ia)
local notation "addrC" => Prod.fst (BeltRows.order common ic)
local notation "σ₀" => Prod.fst (PriceRows.price par (τ l) a₀.val zf)
local notation "tuple₀" => (fun x => FrostTest.x (receiver₀ (mark₀ common)) x *
  ReceiverRows.restrict (BeltRows.slot common) z x ^
    (FrostTest.wind (receiver₀ (mark₀ common)) x : ℕ))
local notation "pulled" iY:max =>
    Equiv.trans (rl iY) (Equiv.cast (congrArg PortLayout.port (Eq.symm (layoutEq iY))))

local notation "sample₀" eq₁:max atoms:max => (fun x => cast (congrArg
    (fun w => (Matrix (Fin (P * w) × (reg₀) l) (Fin (P * w) × (reg₀) l) ℂ)ˣ)
    (congrFun eq₁ l)) (ValuedAction.Gate.matrix (atoms x) l))

local notation "rec₁" => MarkedWindows.Row.Program.relReceiver
    (MarkedWindows.Row.Program.untransfer (prog (Prod.fst loc₀)))
    (c (Prod.fst loc₀)) LogBound.Test.H

set_option maxHeartbeats 400000 in
/-- The physical comparisons before using the score and absolute convergence
from the issued entry. The terminal actions occur only in the final clause.
All tests use the same retained receiver and the same physical index. -/
def JoinedSlot [DecidableEq arc.Y] [DecidableEq common.Y] : Prop :=
  ∃ (hwidth : (rows (loc₀).1).m = (fun j => d (τ j)))
    (U : (design₀).α → ValuedAction.Gate (W₀)
      ((belt P (rows (loc₀).1).m).prod (reg₀)))
    (e : ∀ j, ((safe₀) ◇ ampR (safe₀) q).toReg j ≃ (reg₀) j)
    (hp : (product₀ e).Plays)
    (hU : U (design₀).pair.o = ValuedAction.Gate.identity (W₀) _)
    (ω : ℂ_[p₀]), IsPrimitiveRoot ω (P * d (τ l)) ∧
    (prog (loc₀).1).code = WireScan.compile hp
      ((design₀).pair.sealed (PriceRows.units hk (τ l) j₀).R_pos false)
      ((design₀).pair.sealed (PriceRows.units hk (τ l) j₀).R_pos true) hU ∧
    (loc₀).2 = (arc.order ia).2 ∧
    (arc.order ia).2 = (common.order ic).2 ∧
    (∀ t,
      AbsoluteM (σ₀) y (((arc.p addrA).moving.chartTags η (arc.b addrA).wire n (τ l)) t).val ∧
      AbsoluteM (σ₀) (tuple₀)
        (((common.p addrC).moving.chartTags η (common.b addrC).wire n (τ l)) t).val ∧
      ∀ j : Fin (P * d (τ l)),
        evalM (σ₀) (FourierPump.phase (arc.ax true) (arc.ax false) (P * d (τ l)) 1 ω 1 y j 0)
          (((arc.p addrA).moving.chartTags η (arc.b addrA).wire n (τ l)) t).val =
        evalM (σ₀) (FourierPump.phase (common.ax true) (common.ax false)
          (P * d (τ l)) 1 ω 1 (tuple₀) j 0)
          (((common.p addrC).moving.chartTags η (common.b addrC).wire n (τ l)) t).val) ∧
    (y ∘ arc.ξ = (tuple₀) ∘ common.ξ) ∧
    (∀ t, AbsoluteM ((σ₀).comp s.φ) ((tuple₀) ∘ common.ξ) (s.chartUnits n (τ l) hm' t).val) ∧
    (∀ x, AbsoluteM ((σ₀).comp common.φ) (tuple₀) ((rawCommon).placement.gates x).val) ∧
    (∀ x, AbsoluteM ((σ₀).comp common.φ) (tuple₀) ((rawCommon).placement.gates x).inv) ∧
    (∀ (x : (design₀).α) ha hi, (sample₀ hwidth U) x =
      frozenUnit pool.deluge.lift ((σ₀).comp arc.φ) y (pulled e)
        ((rawArc).placement.gates x) ha hi) ∧
    (∀ (b : Bool) ha hi, ScanReading.replicate (P * d (τ l))
      ((show ValuedAction.Gate (W₀) (reg₀) from (rec₁).T b).matrix l) =
      frozenUnit pool.deluge.lift ((σ₀).comp arc.φ) y (pulled e) ((rawArc).last b) ha hi)

local notation "markedType₀" => SignedSamples.MarkedRows hk (τ l) j₀ N (raw₀)
  (par.ordinary + par.privateDim)

/-- Transport only the coordinate domain along the registration equality. -/
abbrev tupleOf {k₁ x : ℝ} {h : 2 ≤ k₁} {b j m o : ℕ}
    {A B' : SignedSamples.MarkedRows h b j m x o}
    (eq : A = B') (pt : A.L → ℂ_[p₀]) : B'.L → ℂ_[p₀] :=
  cast (congrArg (fun M : SignedSamples.MarkedRows h b j m x o => M.L → ℂ_[p₀]) eq) pt

set_option maxHeartbeats 400000 in
/-- Pass across both registration equalities before using the paired slot.
The same tuple is used for the rooted continuation and the physical reading. -/
theorem slots_of_compiled [DecidableEq arc.Y] [DecidableEq common.Y]
    (A B' : markedType₀) (hA : A = mark₀ arc) (hB : B' = mark₀ common)
    (tup : A.L → ℂ_[p₀])
    (family : ∀ z, CuspPath.Family s.P s.o s.d (band s.ι s.p z))
    (hr : s.mesh = tateMesh family) (own : ↑s.o.2.1 ⊆ Set.range s.φ)
    (charge : (W₀).t l = par.charge (τ l) a₀.val)
    (bell : (W₀).bell l = ⟨(W₀).t l, pool.deluge.lift.up
      (RowLaws.Parameters.atCharge (PriceRows.price par (τ l) a₀.val zf).2 charge.symm), .east⟩)
    {n₂ : ℕ} (size : N = n₂) (length : n₂ = n₀)
    (forward : Equiv.Perm (Fin N))
    (slot : ∀ w, JoinedSlot (τ := τ) (l := l) side valuation hδ dir norm weight hq
      arc common rows prog physical perm c (size.trans length) (forward w) w step pool hb a₀ zf z
      (tupleOf hA tup)) :
    ∀ w : Fin N,
      let a := forward w
      letI : Nonempty ((B'.suite false).Q w) := ⟨Sum.inl none⟩
      ((B'.rows w).mark false (raw₀)).test.Scored (.frost .full) (par.charge (τ l) a₀.val) 0
        (pool.deluge.ι ∘ (receiver₀ B').w w) →
      (let row := (A.rows a).mark true (raw₀)
       ∀ i, AbsoluteM ((σ₀).comp A.ι) tup (row.gate i).val ∧
         AbsoluteM ((σ₀).comp A.ι) tup (row.gate i).inv) →
      (receiverObservation rows physical perm .H grid₀ c length dir (raw₀) l).minus
        (Fin.cast size a) = ((receiver₀ B').row w B'.slot zf).limit z ∧
      PlusSlot (design₀) (PriceRows.units hk (τ l) j₀).R_pos p₀ δ rows prog physical perm
        .H c length (Fin.cast size a) dir l pool.deluge.lift ((σ₀).comp A.ι) tup
        (PriceRows.price par (τ l) a₀.val zf).2 (A.rows a) := by
  subst A
  subst B'
  intro w a score conv
  obtain ⟨hwidth, U, e, hp, hU, ω, hω, code, pos, same, tags, hs, hs₀, hc₁, hc₂,
    leaf, terminal⟩ := slot w
  exact one_slot (τ := τ) (l := l) .full side valuation hδ dir norm weight hq arc common
    rows prog physical perm c (size.trans length) (forward w) w step
    (receiver₀ (mark₀ common)) zf pool.deluge.lift z hwidth U family hr own e hp hU code
    pos same tup hω tags hs hs₀ hc₁ hc₂ leaf terminal charge bell score conv size length

end BeltRows
end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
