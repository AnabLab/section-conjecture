import SectionConjecture.LogBound.PriceChange.ValuedJoined
import SectionConjecture.LogBound.PriceChange.RcvForward
import SectionConjecture.LogBound.MarkedWindows.PositiveBelt

/-!
# The negative receiver observation on the two collected H lists

Trchoice 407–425. The observed arc position is the physical image
of the common index. Both signs use the raw strike at this same sample.
The argument never inspects either terminal of the arc.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedWindows

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec Lifts.finite

open TerminalFrames LocalWeights
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}

open EndpointFlags
open TorusActions FourierFrames OrderedBounds
open scoped Kronecker

open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan
open Schanuel.Window (belt rack)
open FrequencySlots

open Schanuel.Circuit ValuedAction
open PhysicalWindows
open Schanuel.Pairing

attribute [local instance] Row.ne EndpointFlags.Paths.group

variable [OperatorBounds]
local instance : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

open Volume
variable {β : ChargeScale ℕ} {s : ℕ → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)}
    {X : Type} [PseudoMetricSpace X] {P : ℕ} [NeZero P]

open PriceRows OperandLetters OperandSheets
open VolumeComparison Puiseux Pivot FullRows

variable (D : Design) {ρ : ℝ} (hρ : 0 < ρ) (t : ℕ) (δ : ℝ)
    {n n' r : ℕ}
    (rows : Fin r → Row b K C i h d P (β.envₚ s p) X)
    (B : ∀ z, (rows z).Program (D.pair.term ρ false) (D.pair.term ρ true))
    (o : Fin n ≃ Fin r × Fin P) (e : Equiv.Perm (Fin n)) (j : Test)
    (c : ∀ z, (rows z).Calculation) (len : n' = n) (k : Fin n')
    {p₀ : ℕ} [Fact p₀.Prime] {J L : Type} [Fintype J] [Field L] [NumberField L]

local notation "grid₀" => (fun z => Row.Program.onGrid (Row.Program.untransfer (B z)) t δ)
local notation "loc₀" => order o e j (Fin.cast len k)
local notation "m₀" => Row.m (rows (Prod.fst loc₀))
local notation "rec₀" =>
  Row.Program.relReceiver (Row.Program.untransfer (B (Prod.fst loc₀))) (c (Prod.fst loc₀)) j
local notation "W" => β.envₚ s p

open RowLaws JointPlan VolumeComparison.PriceSelection

attribute [local instance] SignedSamples.MarkedRows.fintype SignedSamples.MarkedRows.field
  SignedSamples.MarkedRows.number Suite.field Suite.number Suite.finite Suite.rows Suite.cols
  Suite.inhabited

open SignedSamples

omit [HasFullValueGroup] [OperatorBounds] in
private theorem test_ext {M : PortLayout} {Y : Finset ℝ} {Q C L K : Type} [Field K]
    {t t' : VolumeComparison.Test M Y Q C L K}
    (hb : t.block = t'.block) (hp : t.pivot = t'.pivot) (hs : t.score = t'.score) :
    t = t' := by
  rcases t with ⟨_, b, p, _, s⟩
  rcases t' with ⟨_, b', p', _, s'⟩
  change b = b' at hb
  change p = p' at hp
  change s = s' at hs
  subst b' p' s'
  rfl

/-- Delete only the two terminals. The negative test is unchanged. -/
def beforeLast {L K : Type} [Fintype L] [Field K] [NumberField K] (r : RowData L K) :
    RowData L K := { r with L₁ := 1, L₂ := 1 }

omit [HasFullValueGroup] [OperatorBounds] in
private theorem beforeLast_test {L K : Type} [Fintype L] [Field K] [NumberField K]
    (r : RowData L K) (x : ℝ) :
    ((beforeLast r).mark false x).test = (r.mark false x).test := by
  let m := r.mark false x
  refine test_ext ?_ rfl rfl
  exact FullRows.row_false_block (M := r.M) (u := r.u) (v := r.v) m.gate 1 1 r.L₁ r.L₂
    m.qProj m.qProj m.fill₁ m.fill₂ r.hY m.score

set_option maxHeartbeats 400000 in
include hρ in
/-- Only the placement at the charged sample occurs in the internal
comparison. Transport its replicated matrices along the width equality. -/
theorem collected_receiver_minus_at
    {F : ValuedReading.Product W (active (rows (loc₀).1).run)}
    (hp : F.Plays)
    (U : D.α → Gate W ((belt P m₀).prod (active (rows (loc₀).1).run)))
    (hU : U D.pair.o = Gate.identity W _)
    (eq : (B (loc₀).1).code = WireScan.compile hp (D.pair.sealed hρ false)
      (D.pair.sealed hρ true) hU)
    (dir : Bool) (q : ℝ) (l : ℕ)
    (port : ∀ v, (active (rows (loc₀).1).run) v ≃ (F.wire v).gen.portLayout.port)
    (plain : ∀ v, (F.wire v).Plain (port v))
    (m : ℕ → ℕ) [∀ j, NeZero (m j)] (hm : m₀ = m)
    (pp : Fin P) (hpos : (loc₀).2 = pp)
    (a : Placement D ((receiverProduct (P := P) (m := m) F).bank l).W.gen.portLayout J L)
    {κ : ℝ} {hk : 2 ≤ κ} {b₀ j₀ h₀ o₀ : ℕ}
    (common : SignedSamples.MarkedRows hk b₀ j₀ h₀ q o₀)
    {par : RowLaws.Parameters} {pool : Fountain p₀} {a₀ : par.Λ}
    (g : FrostTest par (common.suite false) pool a₀)
    (ic : Fin h₀) [Nonempty ((common.suite false).Q ic)]
    {N : ℕ} (slot : common.L → Fin N) {I₀ : Type} (zf : Frost par b₀ I₀ p₀)
    (box : DenseValueField) (E : LocalPriceExtension p₀) (z : UnitGrid.Torus p₀ N)
    (point : Address D.I D.q →
      (Block ((receiverProduct (P := P) (m := m) F).bank l).W.gen.portLayout
        common.L common.K)ˣ)
    (hD : beforeLast (common.rows ic) =
      ⟨((receiverProduct (P := P) (m := m) F).bank l).W.gen.portLayout,
        Address D.I D.q, Address D.J D.q,
        alignTerm t δ (D.pair.term ρ (!dir)), alignTerm t δ (D.pair.term ρ dir),
        point, a.ref, 1, 1,
        (receiverLeg (P := P) (m := m) F port l).symm ⁻¹'
          presentSet pp m (active (rows (loc₀).1).run) l,
        (receiverLeg (P := P) (m := m) F port l).symm ⁻¹'
          futureSet pp m (active (rows (loc₀).1).run) l,
        ((receiverProduct (P := P) (m := m) F).bank l).sites,
        ⟨((receiverProduct (P := P) (m := m) F).bank l).anchor,
          ((receiverProduct (P := P) (m := m) F).bank l).anchor.property⟩,
        align t δ (D.pair.radius ρ (!dir)), align t δ (D.pair.radius ρ dir)⟩)
    (hG : ∀ x, AbsoluteM ((price par b₀ a₀ zf).1.comp common.ι)
      (fun y => g.x y * ReceiverRows.restrict slot z y ^ (g.wind y : ℕ))
      (atomGate point (fun j => glPerm (Puiseux common.L common.K) (a.ref j)) x).val)
    (hG' : ∀ x, AbsoluteM ((price par b₀ a₀ zf).1.comp common.ι)
      (fun y => g.x y * ReceiverRows.restrict slot z y ^ (g.wind y : ℕ))
      (atomGate point (fun j => glPerm (Puiseux common.L common.K) (a.ref j)) x).inv)
    (hV : ∀ x : D.α, cast (congrArg
      (fun w => (Matrix (Fin (P * w) × active (rows (loc₀).1).run l)
        (Fin (P * w) × active (rows (loc₀).1).run l) ℂ)ˣ) (congrFun hm l))
      ((U x).matrix l) = frozenUnit E ((price par b₀ a₀ zf).1.comp common.ι)
      (fun y => g.x y * ReceiverRows.restrict slot z y ^ (g.wind y : ℕ))
      (receiverLeg (P := P) (m := m) F port l)
      (atomGate point (fun j => glPerm (Puiseux common.L common.K) (a.ref j)) x)
      (hG x) (hG' x))
    (charge : (W).t l = par.charge b₀ a₀)
    (bell : (W).bell l = ⟨(W).t l,
      E.up (RowLaws.Parameters.atCharge (price par b₀ a₀ zf).2 charge.symm), .east⟩)
    (scored : ((common.rows ic).mark false q).test.Scored (.frost box)
      ((W).t l) 0 (E.ι ∘ g.w ic)) :
    (receiverObservation rows o e j grid₀ c len dir q l).minus k =
      (g.row ic slot zf).limit z := by
  subst pp
  subst m
  let blank : ∀ v, Placement D
      ((receiverProduct (P := P) (m := m₀) F).bank v).W.gen.portLayout J L :=
    fun _ => ⟨fun _ => 1, fun _ _ => 1⟩
  let A := Function.update blank l a
  have hl : A l = a := Function.update_self ..
  revert hG hG' hV
  rw [← hl] at hD ⊢
  intro hG hG' hV
  let : Nonempty (Rows (alignTerm t δ (D.pair.term ρ (!dir)))
      (alignTerm t δ (D.pair.term ρ dir))) := ⟨Sum.inl none⟩
  let read := beltReading D hρ hp U hU t δ dir port plain (loc₀).2 A (fun _ _ => 1)
    (fun b => (rec₀).T (if b then dir else !dir))
  have obs := belt_observations D hρ t δ rows B o e j c len k hp U hU eq dir q l
    port plain A (fun _ _ => 1)
  have hr := receiver_minus rows o e j grid₀ c len dir q l k
  refine hr.trans (obs.2.trans ?_)
  have hsc : ((beforeLast (common.rows ic)).mark false q).test.Scored (.frost box)
      ((W).t l) 0 (E.ι ∘ g.w ic) := by
    rw [beforeLast_test]
    exact scored
  let site := ((common.suite false).T ic).nonempty
  have hm := read.minus_eq_row q l box E ((price par b₀ a₀ zf).1.comp common.ι)
    g.x (fun j => (g.wind j : ℕ)) slot z (price par b₀ a₀ zf).2 point
    (beforeLast (common.rows ic)) hD hG hG' hV ⟨site.choose, site.choose_spec⟩
    (g.w ic) (g.scalar_ne_zero ic) charge bell hsc
  refine hm.trans ?_
  exact congrArg (fun test =>
    (ReceiverRows.row test ⟨site.choose, site.choose_spec⟩ ((price par b₀ a₀ zf).1.comp common.ι)
      (g.w ic) g.x (fun j => (g.wind j : ℕ)) slot (g.scalar_ne_zero ic)
      (price par b₀ a₀ zf).2).limit z) (beforeLast_test (common.rows ic) q)

end
end SectionConjecture.LogBound.MarkedWindows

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

local instance valuedNegativeSky : InterpolationSystem := recovery.sky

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

local notation "bank₀" => hBank v η s n M P d fit F q hc K hz D hw (τ l)

variable {A : Type} [Fintype A] (p : A → HRead v) {Y L : Type} [Fintype Y]
    [Field L] [NumberField L] (b : ∀ j, (p j).moving.Chart Y) (χ : A → Bool ↪ Y)
    (φ : L →+* qbar) (u : A → Air Y L (M (τ l) × scalarPage s n (τ l)))
    {depth : Y → ℕ+} (S : Y → ℝ) (last : GrowthBudget L depth)
    {o : ℕ} (slot : Y ↪ Fin o) (wind : Y → ℕ+) (shift : Y → Circle)
    {N : ℕ} (order : Fin N ≃ A × Fin P)

open OperandLetters PlacementMean

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

local notation "arc₀" => arithmeticBanks η (fun j => HRead.moving (p j)) (fun j => HRead.scalar s (p j))
    n M P d (fun _ => hm) (fun _ => hm') fit F q hc K hz (fun _ => D) (fun _ => hw)
    (τ l) b χ φ u S last slot wind shift order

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
    {κ : ℝ} {hk : 2 ≤ κ} {b₀ j₀ : ℕ} (strike : ℝ)
    (δ : ℝ) (dir : Bool)

local notation "sign₀" => PeriodBounds.signal κ j₀
local notation "raw₀" => (VolumeComparison.Level.R (PriceRows.units hk b₀ j₀) * strike)
local notation "W₀" => β.envₚ side valuation

variable (rows : Fin r₀ → MarkedWindows.Row lay K₁ C₀ i₀ h₁ d₁ P (β.envₚ side valuation) X₀)
    (prog : ∀ j, (rows j).Program ((pairDesign fit F q hc K hz).pair.term (PeriodBounds.signal κ j₀) false)
      ((pairDesign fit F q hc K hz).pair.term (PeriodBounds.signal κ j₀) true))
    (physical : Fin n₀ ≃ Fin r₀ × Fin P) (perm : Equiv.Perm (Fin n₀))
    (c : ∀ j, (rows j).Calculation) (len : N = n₀) (ia ic : Fin N)

local notation "loc₀" => MarkedWindows.order physical perm LogBound.Test.H (Fin.cast len ia)
local notation "m₀" => MarkedWindows.Row.m (rows (Prod.fst loc₀))
local notation "reg₀" => PhysicalWindows.active (MarkedWindows.Row.run (rows (Prod.fst loc₀)))
local notation "grid₀" => (fun z => MarkedWindows.Row.Program.onGrid
  (MarkedWindows.Row.Program.untransfer (prog z)) p₀ δ)

local notation "pages₀" => Reg.prod (v.page η n) (M.prod (scalarPage s n))
local notation "safe₀" => Reg.safe (FixedPorts.atDays (pages₀) τ) (ChargeScale.frost β box)
local notation "days₀" => (fun j => d (τ j))

variable (e : ∀ j,
    let X := Reg.prod (v.page η n) (M.prod (scalarPage s n))
    let Y := Reg.safe (FixedPorts.atDays X τ) (ChargeScale.frost β box)
    (Y ◇ ampR Y q).toReg j ≃
      PhysicalWindows.active (rows (MarkedWindows.order physical perm LogBound.Test.H (Fin.cast len ia)).1).run j)
    (step : β.step l = VolumeComparison.tick (τ l))

local notation "product₀" =>
    ValuedReading.Product.reindex (T := reg₀) (ValuedProducts.both side valuation (safe₀) 0 t q) e
local notation "port₀" => ValuedProducts.reindexedLeg (Y := reg₀) side valuation (safe₀) 0 t q e

variable (common : SignedSamples.MarkedRows hk b₀ j₀ N (VolumeComparison.Level.R (PriceRows.units hk b₀ j₀) * strike) o)
    {par : RowLaws.Parameters} {pool : Fountain p₀} {a₀ : par.Λ}
    (g : FrostTest par (common.suite false) pool a₀)
    {I₀ : Type} (zf : Frost par b₀ I₀ p₀)
    (E : LocalPriceExtension p₀) (z : UnitGrid.Torus p₀ o)
    {A' : Type} [Fintype A'] (p' : A' → HRead v)
    (b' : ∀ j, (p' j).moving.Chart common.L)
    (χ' : A' → Bool ↪ common.L)
    (u' : A' → Air common.L common.K (M (τ l) × scalarPage s n (τ l)))
    {depth' : common.L → ℕ+} (last' : GrowthBudget common.K depth')
    (order' : Fin N ≃ A' × Fin P)

open FixedPorts

local notation "common₀" =>
    arithmeticBanks η (fun j => HRead.moving (p' j)) (fun j => HRead.scalar s (p' j))
      n M P d (fun _ => hm) (fun _ => hm') fit F q hc K hz (fun _ => D) (fun _ => hw)
      (τ l) b' χ' common.ι u' common.S last' common.slot common.wind common.shift order'
local notation "rawArc" => Banks.row (arc₀) ia
local notation "rawCommon" => Banks.row (Banks.internal (common₀)) ic
local notation "rl" => receiverLeg (P := P) (m := days₀) (product₀) (port₀) l
local notation "lo" => Eq.symm (valued_layout (Y := reg₀) (pages₀) τ box side valuation t l P d q e
  (Prod.snd (order ia)) step)
local notation "layoutEq" => congrArg BeltLayout.M (lo)

local notation "addrA" => (Prod.fst (order ia))
local notation "addrC" => (Prod.fst (order' ic))
local notation "La" => hLetter v η s n M P d hm hm' fit F q hc K hz D hw (τ l) p b χ addrA
local notation "Lc" => hLetter v η s n M P d hm hm' fit F q hc K hz D hw (τ l) p' b' χ' addrC
local notation "σ₀" => Prod.fst (PriceRows.price par b₀ a₀ zf)
local notation "tuple₀" => (fun x => FrostTest.x g x * ReceiverRows.restrict common.slot z x ^
  (FrostTest.wind g x : ℕ))
local notation "pulled" =>
    Equiv.trans (rl) (Equiv.cast (congrArg PortLayout.port (Eq.symm (layoutEq))))

variable (hwidth : (rows (MarkedWindows.order physical perm LogBound.Test.H (Fin.cast len ia)).1).m =
      (fun j => d (τ j)))
    (U : (pairDesign fit F q hc K hz).α → ValuedAction.Gate (β.envₚ side valuation)
      ((belt P ((rows (MarkedWindows.order physical perm LogBound.Test.H (Fin.cast len ia)).1).m)).prod
        (PhysicalWindows.active (rows (MarkedWindows.order physical perm LogBound.Test.H (Fin.cast len ia)).1).run)))
local notation "sample₀" => (fun x => cast (congrArg
    (fun w => (Matrix (Fin (P * w) × (reg₀) l) (Fin (P * w) × (reg₀) l) ℂ)ˣ)
    (congrFun hwidth l)) (ValuedAction.Gate.matrix (U x) l))

set_option maxHeartbeats 400000 in
/-- Take ia to be the forward image of ic. The two positions agree on
their window and the observation uses that same window after reordering.
The row equality comes from Banks.Fits.grid_rows on the internal list. -/
theorem arithmeticBanks_negative [DecidableEq Y] [DecidableEq common.L]
    [Nonempty ((common.suite false).Q ic)]
    (hρ : 0 < sign₀)
    (hp : (product₀).Plays)
    (hU : U (design₀).pair.o = Gate.identity (W₀) _)
    (eq : (prog (loc₀).1).code = WireScan.compile hp ((design₀).pair.sealed hρ false)
      ((design₀).pair.sealed hρ true) hU)
    (plain : ∀ v, ((product₀).wire v).Plain ((port₀) v))
    (pos : (loc₀).2 = (order ia).2)
    (same : (order ia).2 = (order' ic).2)
    (row : MarkedWindows.beforeLast (common.rows ic) = ((rawCommon).gridSheet p₀ δ (sign₀) dir).data)
    (y : Y → ℂ_[p₀]) {ω : ℂ_[p₀]} (hω : IsPrimitiveRoot ω (P * d (τ l)))
    (tags : ∀ t, AbsoluteM (σ₀) y (((p addrA).moving.chartTags η (b addrA).wire n (τ l)) t).val ∧
      AbsoluteM (σ₀) (tuple₀) (((p' addrC).moving.chartTags η (b' addrC).wire n (τ l)) t).val ∧
      ∀ j : Fin (P * d (τ l)),
        evalM (σ₀) (FourierPump.phase ((b addrA).axis true) ((b addrA).axis false) (P * d (τ l)) 1 ω 1 y j 0)
          (((p addrA).moving.chartTags η (b addrA).wire n (τ l)) t).val =
        evalM (σ₀) (FourierPump.phase ((b' addrC).axis true) ((b' addrC).axis false) (P * d (τ l)) 1 ω 1 (tuple₀) j 0)
          (((p' addrC).moving.chartTags η (b' addrC).wire n (τ l)) t).val)
    (hs : y ∘ χ addrA = (tuple₀) ∘ χ' addrC)
    (hs₀ : ∀ t, AbsoluteM ((σ₀).comp s.φ) ((tuple₀) ∘ χ' addrC) (s.chartUnits n (τ l) hm' t).val)
    (sta : ∀ x, Stored φ (arc₀).s (((La) x).gate ((b addrA).axis true) ((b addrA).axis false)
      1 1 φ IsPrimitiveRoot.one))
    (stc : ∀ x, Stored common.ι (common₀).s (((Lc) x).gate ((b' addrC).axis true) ((b' addrC).axis false)
      1 1 common.ι IsPrimitiveRoot.one))
    (ha : ∀ x, AbsoluteM ((σ₀).comp φ) y ((rawArc).placement.gates x).val)
    (ha' : ∀ x, AbsoluteM ((σ₀).comp φ) y ((rawArc).placement.gates x).inv)
    (hc₁ : ∀ x, AbsoluteM ((σ₀).comp common.ι) (tuple₀) ((rawCommon).placement.gates x).val)
    (hc' : ∀ x, AbsoluteM ((σ₀).comp common.ι) (tuple₀) ((rawCommon).placement.gates x).inv)
    (hV : ∀ x : (design₀).α, (sample₀) x = frozenUnit E ((σ₀).comp φ) y
      (pulled) ((rawArc).placement.gates x) (ha x) (ha' x))
    (charge : (W₀).t l = par.charge b₀ a₀)
    (bell : (W₀).bell l = ⟨(W₀).t l,
      E.up (RowLaws.Parameters.atCharge (PriceRows.price par b₀ a₀ zf).2 charge.symm), .east⟩)
    (scored : ((common.rows ic).mark false (raw₀)).test.Scored (.frost box)
      ((W₀).t l) 0 (E.ι ∘ g.w ic)) :
    (receiverObservation rows physical perm .H grid₀ c len dir (raw₀) l).minus ia =
      (g.row ic common.slot zf).limit z := by
  have hCommon := (receiver_on_two_lists v η s n M P d hm hm' fit F q hc K hz D hw (τ l)
    p b χ φ u S last slot wind shift order p' b' χ' common.ι u' common.S last'
    common.slot common.wind common.shift order' ia ic E (σ₀) y (tuple₀) (pulled)
    (sample₀) same δ (sign₀) dir hω tags hs hs₀ sta stc ha ha' hc₁ hc' hV).2
  obtain ⟨hD, hG, hG', hPoint⟩ := arithmeticBanks_internal_valued (X := reg₀)
    v η s n M P d hm hm' fit F q hc K hz D hw τ l p b χ φ u S last slot wind shift order
    box side valuation step ia p' b' χ' common.ι u' common.S last' common.slot common.wind
    common.shift order' ic E (σ₀) (tuple₀) (sample₀) e same δ (sign₀) dir hc₁ hc' hCommon
  exact collected_receiver_minus_at (design₀) hρ p₀ δ rows prog physical perm .H c len ia
    hp U hU eq dir (raw₀) l (port₀) plain (days₀) hwidth (order ia).2 pos
    (BeltLayout.placement (layoutEq) (rawArc).placement)
    common g ic common.slot zf box E z (BeltLayout.placement (layoutEq) (rawCommon).placement).point
    (row.trans hD) hG hG' hPoint charge bell scored

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
