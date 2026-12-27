import SectionConjecture.LogBound.TorusLevels.ResetWindow
import SectionConjecture.LogBound.TorusLevels.RootReadings
import SectionConjecture.LogBound.CatalogueLevels.ReceiverOrder
import SectionConjecture.LogBound.MarkedWindows.Transfer
import SectionConjecture.LogBound.MarkedWindows.GridReceiver

/-!
# A covered window on the matching of the issued cell

Trchoice 371–425. The lift and window numbers on the issued table
determine one receiver order. On the four common tests the slot is
unchanged. At H read the inverse image under that order. Use the
same order for both signs and every strike. On the source use the
installed reset panel with its original digits and both final actions.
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

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {sl : l.Multiple} {D : sl.Ring c}
  {B : Disk l.T ℂ_[p]} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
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
local instance coveredWindowLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {d : ℕ} {Y : Roof qbar Set.univ}

open RowAssembly.Lists SignedSamples

open Construction ProductDisks PassiveWindows ArchOutput
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

local instance coveredWindowDigit : Digit := ⟨2, Nat.prime_two⟩
local instance coveredWindowArena : Arena.Facts := Arena.Facts.holds

namespace PreparedPlan

-- Use the given alternative without enumerating the rational exponent pairs.
attribute [local irreducible] Scales.Band.alternatives Scales.Band.fractions

variable {U : Opens D} {w : Working U} {z₀ : Regime} {a : PreparedPlan r E B t w z₀}
  {hi : a.plan.threshold ≤ i} {P : Packet r E D B U.W t i w.w.q}
  {j : ℕ}

open PricePlan OperandLetters OperandSheets OperandCosts PricePlan.Placements
open OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

attribute [local instance] Banks.finite Banks.field Banks.number
attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {E₁ : Type} [CommRing E₁] [Nontrivial E₁] {lifts : ℕ+}
    (v : a.Framed E₁ lifts i hi P d Y)

variable {η : ℝ}
open Volume Flags RecoveredTables Prescribed.Strikes PricePlan.WindowPrograms
attribute [local instance] PricePlan.WindowPrograms.finite

variable {N : ℕ} [HasFullValueGroup] {pool : Fountain p}
  {cloud : Cloud w.w P d (a.plan.params i P) Y N}
  {hr : v.issue.programs.rows.LossReads pool cloud}
  {sel : ℕ → ℕ}
  {u : ((augmented cloud (v.issue.programs.rows.series pool)).batch.stage.T.retain
    sel).experiment.Outcome}
  {j₀ c₀ : ℕ} {hsel : StrictMono sel} {hok : ∀ᶠ l in u.cloud, u.ok j l j₀}
  {hsq : ∀ᶠ l in u.cloud, IsSquare (sel (u.index l) + 1)}

open OAI.AlgebraicGeometry.ZilberPink.Nonstandard
open Schanuel Schanuel.Presentation Schanuel.Pairing

open Construction Flags Schanuel.ThermalPrice
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates BoundaryCosts
open SeedEstimates.ArchSlice MarkedArray.Installation
open ProductDisks PassiveWindows Plant.Readings MarkedWindows MeasuredFlags
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet Classical

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] WindowErrors.Arch.nonzero Physical.mask_full BoundaryCosts.Sampling.full Arena.Facts.holds

local instance : Presentation.Sound := Presentation.Sound.holds
local instance : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

local notation "Req" => Request (2 * f.π.a) d

variable (alt : Request (2 * f.π.a) d → a.plan.Active)
  (I : Request (2 * f.π.a) d → LogBound.Test → Type)
  (tails : ∀ ν z, I ν z → Decay) (hη : 0 < η) (herr : a.plan.error = η ^ 2 / 12)
  (ht : ∀ ν z t, (tails ν z t).start ≤ a.plan.cutoff ∧
    (tails ν z t).bound a.plan.cutoff ^ 2 ≤ 2 * a.plan.error)
  {θ : ∀ l, Thermal (VolumeComparison.tick (sel (u.index l)))}
  {depth : Request (2 * f.π.a) d → LogBound.Test → ℝ}
  {n : Request (2 * f.π.a) d → LogBound.Test → ℕ+}
  {Γ : ℕ → Type} [∀ l, Fintype (Γ l)] {κ : ℕ → ℕ} {i₀ : ℕ} {B₀ : ℝ}
  {X : Request (2 * f.π.a) d → LogBound.Test → Γ i₀ → ℝ}
  {sam : ThermalSamples.Sample (((κ i₀) ^ 2 : ℕ) : ℝ) u.cloud (sel ∘ u.index) θ}
  [sam.c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws sam.c.fuel.C)]
  {p₀ : Plant sam.c z₀ (Book.accuracy (PassiveWindows.allowance η B₀ / 4 / 2)
    (5 * Request.count (2 * f.π.a) d)) (Γ i₀) n}

local notation "lev₀" => (((κ i₀) ^ 2 : ℕ) : ℝ)

open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid
open Flags DigitBlocks MarkedWires ShortTranslations ScalarCopy
open PolyAction PolynomialFrames PadicSchanuel
open TorusCovariance OrderedBounds EndpointFlags RegisterMatch
open MarkedWindows

variable [OperatorBounds] {K₁ : Region} {Z₁ : Systems} {S₁ : Polylogarithm.Shape}
    {I₁ : Type} [Fintype I₁] [DecidableEq I₁] {d₀ : ℕ}
    {layout : RegisterMatch.Layout Z₁ S₁ I₁ d₀} {ι₀ : S₁.Q} {code₀ : layout.shape.Code}
    {β : ChargeScale ℕ} {ε : ℕ → Side}
    {price : ∀ l, NonarchimedeanPrice ℂ (β.t l)}
    {X₁ : Type} [PseudoMetricSpace X₁] {P₁ : ℕ} [NeZero P₁]
    {m₀ d₁ h₁ : ℕ}
    (rows : Fin m₀ → MarkedWindows.Row layout K₁ code₀ ι₀ h₁ d₁ P₁ (β.envₚ ε price) X₁)
    (calculation : ∀ t, (rows t).Calculation)
    {widths : ℕ → Request (2 * f.π.a) d → ℕ} (hpos : ∀ l ν, 0 < widths l ν)
    (covers : ∀ j₀ l, u.ok j l j₀ → ∀ ν, LogBound.Test → a.plan.Active →
      Hubs.RootCover p ((a.plan.params i P).ordinary + (a.plan.params i P).privateDim)
        (widths l ν))
    (x₀ : ∀ l ν, UnitGrid.Torus p (widths l ν))

local notation "lists₀" => internalLists (a := v.issue.programs) (j := j) u widths hpos covers

set_option maxHeartbeats 400000 in
/-- Use the original comparison on one prescribed receiver program per
marking. Its transfer goes in the last gate. -/
def Framed.CoveredWindow : Prop :=
    let str₀ := v.issue.programs.strikes (j := j) (η := η) (fun ν _ => alt ν) I tails hη herr ht
    ∀ {hf : ∀ᶠ l in atTop, IsSquare (l + 1) → ∀ hn : v.issue.programs.rows.start j ≤ l,
      ∀ obs, Success cloud (v.issue.programs.rows.series pool) j (n := l) obs → str₀.Fits (j := j)
        (ρ := v.issue.programs.rows) (σ := η) (a := cloud) (pool := pool) hr c₀ l hn}

    (R : Plant.Readings sam p₀ depth X (PassiveWindows.allowance η B₀))
    (S : Positions (Y := a.plan.Active) (w := z₀) (k := κ) (Γ := Γ) (n := n) (a := sam) (u := u)
      (e := depth) j alt (fun l => v.issue.programs.len l j))
    (b₁ : Charts (p₀ := p₀) (m := j))
    (φ : ∀ c, Fin (count (Γ i₀) n c) → Physical.Phases
      (augmented cloud (v.issue.programs.rows.series pool)).batch.stage.B.d)
    (ψ : v.issue.programs.Matching pool cloud)
    (cell : (str₀.matchedMenu (j := j) (ρ := v.issue.programs.rows) (σ := η)
      (a := cloud) (pool := pool) hr (v.issue.programs.padded ψ) hsel hok hsq hf).Cell)
    (ν : Req) (P₀ : ℕ → Flags.Presentation) (t₀ : ℝ),
    let D₁ := fun b => Five.reading (FibreTable.five (v.frame.table lifts) ν (alt ν)) b
    let raw := unmatchedCell (a := v.issue.programs) (j := j) (s₀ := str₀) (hr := hr)
      (hsel := hsel) (hsq := hsq) (hok := hok) (hf := hf) (ψ := v.issue.programs.padded ψ) cell
    ∀ [Nonempty (Γ i₀)] {Z : Type} {H : Z → Type} [∀ z, Fintype (H z)] {μ J α B₁ : ℝ}
    {ι : ∀ z, H z → Type} [∀ z b, Finite (ι z b)] {M : Z → ℕ}
    {entry : ∀ ν j, Γ i₀ → Fin (n ν j) → Z}
    {V : MarkedArray sam ι z₀ μ J α depth B₁ M entry}
    (s : ∀ b, MarkedArray.Installation V (ν, b) j (a.plan.params i P).privateDim
      (S.L ν (alt ν)) (X ν b) (η / 4) (PassiveWindows.allowance η B₀))
    (input : ∀ b j, (s b).ResetDigits j)
    (he : ∀ b, Flags.rms (s b).endpoint ≤ 7 * (PassiveWindows.allowance η B₀) / 128 * PeriodBounds.signal lev₀ j)
    (_scale : (r.round.k i : ℝ) = lev₀)
    (_design : ∀ b, (s b).design = D₁ b)
    (_marks : ∀ b, (v.issue.terms.marks j ν (alt ν) : ℕ) = count (Γ i₀) n (ν, b))
    (_group : ∀ b, (s b).group = groups R S b₁ φ (ν, b))
    (_angle : ∀ b, (s b).z = Planning.angle
      (augmented cloud (v.issue.programs.rows.series pool)).batch.stage.setup sel u j₀)
    (_samples : ∀ b,
      let perm := Equiv.refl (Fin (S.L ν (alt ν)))
      let src := resetGridSource (s b) (input b) perm (S.positive ν (alt ν)) (he b) p hη
      ∀ q : (str₀.mesh ν b).mesh.Q,
        let run := PassiveWindows.programs src.a perm
        let strike := PeriodBounds.signal lev₀ j * (q : ℝ)
        WindowPrice.Samples u.cloud (fun f => (run f).forward) strike
          (fun l => (trial (a := v.issue.programs) (s₀ := str₀) raw ν b S.L true q l).source) ∧
        WindowPrice.Samples u.cloud (fun f => (run f).backward) strike
          (fun l => (trial (a := v.issue.programs) (s₀ := str₀) raw ν b S.L false q l).source))
    (_decay : ∀ b,
      let perm := Equiv.refl (Fin (S.L ν (alt ν)))
      let src := resetGridSource (s b) (input b) perm (S.positive ν (alt ν)) (he b) p hη
      ∃ i, ∀ k, ArchDecay.Covered (tails ν b i) (cell.pair ν b).Rc
        ((PassiveWindows.programs src.a perm) k).forward)
    (ρ : ∀ ν y, Equiv.Perm (Fin (S.L ν y)))
    (_fixed : ∀ᶠ l in u.cloud, ∀ ho hn hf, ordersAt (j := j) ψ u j₀ S.L l ho hn hf = ρ)
    (_filter : u.cloud = β.U) (_hm : 0 < m₀)
    (mark : ∀ b, m₀ = count (Γ i₀) n (ν, b))
    (_window : P₁ = (sam.priceBoard (S.V (ν, .F)) j).board.P)
    (A : ∀ b t, (rows t).Program ((D₁ b).pair.term (PeriodBounds.signal lev₀ j) false)
      ((D₁ b).pair.term (PeriodBounds.signal lev₀ j) true)),
    let G := fun b t => (A b t).untransfer.onGrid p (gridMargin lev₀ (η / 4) (η / 2) 0 j)
    (∀ (length : S.L ν (alt ν) = m₀ * P₁)
      (wide : ∀ b, (sam.priceBoard (S.V (ν, b)) j).board.P = P₁)
      (e : Equiv.Perm (Fin (m₀ * P₁))),
      (∀ l, e (Fin.cast length l) = Fin.cast length (ρ ν (alt ν) l)) →
      (∀ b l,
        let z := MarkedWindows.order finProdFinEquiv.symm e b (Fin.cast length l)
        let y := S.order (ν, b) (FlagReceivers.slot (ρ ν (alt ν)) b l)
        finCongr (mark b) z.1 = y.1 ∧ z.2 = finCongr (wide b) y.2) →
      let recv := fun b => alignLocal length (wide b)
        (relList rows finProdFinEquiv.symm e b (G b) calculation)
      (∀ b, RootReadings (a := v.issue.programs) (s₀ := str₀) (j := j) (L₀ := S.L)
        ψ raw S.positive S.stable ν b hpos covers x₀
        (receiverObservation rows finProdFinEquiv.symm e b (G b) calculation length)) ∧
      (∀ b, ∃ i, ∀ k, WireDecay.Covered (tails ν b i) (PeriodBounds.signal lev₀ j)
        (recv b k).forward) ∧
      ReceiverFields (fun b => ValuedWindow.operands (fun k => (recv b k).forward)
        (S.positive ν (alt ν)) (units (P.two w.w) 0 j).R_pos) η (fun b =>
        RaySizes.raw (κ i₀) ((κ i₀ : ℝ) / 2) t₀ (j + 4) *
          RaySizes.energy ((P₀ i₀).registers.reference b) (2 * ((P₀ i₀).s + 4)))) →
    Nonempty (WindowReading (r := ((v.issue.programs.rows.table pool cloud hr).matched
      (Prescribed.matching hr (v.issue.programs.padded ψ))).reports)
      R S b₁ φ P₀ t₀ lists₀ x₀ ν (cell.pair ν))

set_option maxHeartbeats 400000 in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- Assemble the covered window with the copied receiver order, including the
inverse action on the negative H reading, for the given successful cell. -/
theorem Framed.covered_window [CompleteSpace SpreadDescent]
    : Framed.CoveredWindow (j := j) (hr := hr) (hsel := hsel) (hsq := hsq)
      (κ := κ) (i₀ := i₀) (Γ := Γ) (sam := sam) (hok := hok) (p₀ := p₀) (X := X) (depth := depth)
      (B₀ := B₀) (c₀ := c₀) v alt I tails hη herr ht rows calculation hpos covers x₀ := by
  unfold Framed.CoveredWindow
  intro str₀ hf R S b₁ φ ψ cell ν P₀ t₀ D₁ raw _ Z H _ μ J α B₁ ι _ M entry V
    s input he scale design marks group angle samples decay ρ fixed filter hm mark window A G read
  obtain ⟨length, wide, e, same, ord⟩ := S.receiver_order ν hm mark window (ρ ν (alt ν))
  obtain ⟨obs, tail, paid⟩ := read length wide e same ord
  let recv := fun b => alignLocal length (wide b)
    (relList rows finProdFinEquiv.symm e b (G b) calculation)
  have signed := fun b => RootReadings.evidence (a := v.issue.programs) (j := j)
    (s₀ := str₀) (L₀ := S.L) ψ raw S.positive S.stable ν b fixed hpos covers x₀
    rows finProdFinEquiv.symm e (G b) calculation length (wide b) filter same (obs b)
  refine v.reset_window (j := j) (hr := hr) (hsel := hsel) (hsq := hsq)
    (G₀ := lists₀) (w₀ := x₀) (κ := κ) (i₀ := i₀) (Γ := Γ) (sam := sam) (hok := hok)
    (p₀ := p₀) (X := X) (depth := depth) (B₀ := B₀) (c₀ := c₀)
    alt I tails hη herr ht (hf := hf) R S b₁ φ ψ cell ν P₀ t₀ recv s input he scale design marks
    group angle (fun b => (signed b).1) (fun b => (signed b).2) samples decay ?_ paid
  intro b
  rw [(matched_scales scale cell ν b).1]
  exact tail b

end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
