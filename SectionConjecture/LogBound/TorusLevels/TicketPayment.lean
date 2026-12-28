import SectionConjecture.LogBound.TorusLevels.HDayRates
import SectionConjecture.LogBound.PriceChange.BeltCharges

/-!
# Payment of an H day on the registered ticket programs

Trchoice 61–107. Use the clock and common wire majorants, the scalar pool,
the table of repetitions for this program and the two endpoint orders to
pay the original day. The two offsets are the same for the entire tail.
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
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {A : MarkedJets.Preparation T z} {H : D.ListOnOpen z A.rate A.field A.exponent}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite

variable {τ : Type} {V : TorusCharts.Values l.T τ} {F : V.Presentation u}
  {L : RationalRows.ListBound H (F.slots ρ f.π.a)} {hv : V.Fits B}
  [Finite σ] [Finite ρ] [Finite τ]
attribute [local instance] TorusSamples.finite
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
attribute [local instance] actualHDaysLaws

variable {d : ℕ} {Y : Roof qbar Set.univ}

open MarkedAgreement MarkedTransfer MarkedLimits
open RowAssembly.Lists

variable {place : Reverse.Place p} {pair : Pair p Y}
  {he : A.rate.exponent + A.exponent ≤ C₁}

open Construction ProductDisks PassiveWindows
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard

attribute [local instance] actualHDaysDigit
attribute [local instance] actualHDaysArena

variable {O : ℕ → Opens D} {w : ∀ j, Working (O j)}

open JointInputs Flags Realization RetainedTests CalibratedSides ChosenModes

open PhysicalLayer
attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

namespace PreparedPlan

open OperandLetters OperandSheets PricePlan JointPlan.Centres OperandCosts
open PriceChange.RoleSlots

variable {U : Opens D} {w₁ : Working U} {z₀ : Regime} (a : PreparedPlan r E B t w₁ z₀)

variable {a} {U₁ : Type} [CommRing U₁] [IsDomain U₁] {lifts : ℕ+}
  {hi : a.plan.threshold ≤ i} {P : Packet r E D B U.W t i w₁.w.q}

namespace DirectCommon

open OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Flags HodgeBounds.DiagramBounds BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical OAI.Analysis.Harmonic

attribute [local instance] actualHDaysSky
attribute [local instance] WindowErrors.Arch.nonzero
open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

open SeedEstimates SeedEstimates.ArchSlice
open OperandSheets CostedLists PriceRows MarkedCatalogue
open OperandLetters PlacementMean RowLaws InternalSheets TraceCharts
open MovingGates SignedSamples Pivot

variable {Δ : Type} [Fintype Δ] {r₀ : ℕ} {charge : ℝ}

variable {B₀ : Type} [Fintype B₀] {ι₁ : B₀ → Type} [∀ z, Finite (ι₁ z)]
    {J₀ α₀ η' : ℝ} {v : Moving ι₁ (r.round.k i : ℝ) J₀ α₀} {η : ℝ}
    {s₀ : SeedEstimates.Program (r.round.k i : ℝ) η' J₀ α₀}
    {m₀ : ℕ} {M : Reg ℕ} {w₀ : ℕ} [NeZero w₀] {d₀ : ℕ → ℕ} [∀ i, NeZero (d₀ i)]
    {R₀ : Type} {m₁ m₂ : Menu} {hm : v.prep.meal.menu = m₁} {hm' : s₀.prep.meal.menu = m₂}
    {t₁ C₂ ζ : ℝ} {r₁ : R₀ → List ℝ}
    {fit : Fits (Sum.elim (pairSites (r.round.k i : ℝ) m₁ m₂) r₁) t₁}
    {F₀ : SignalTerms.Tree R₀} {q₂ : ℕ} {hc₂ : 0 < C₂} {K₂ : ℝ} {hz : 0 < ζ}
    {D₀ : DigitLayout (v.page η m₀) M (scalarPage s₀ m₀)
      (pairSites (r.round.k i : ℝ) m₁ m₂) r₁}
    {hw : (Reg.prod (v.page η m₀) (M.prod (scalarPage s₀ m₀))).Dyadic}

namespace HDay

open OperandCosts Scales Arith
open PriceChange.TerminalBudget


set_option maxHeartbeats 400000 in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- Apply the terminal split and the two wire estimates to one pair of
physical belts. Heights on the inside list and on the clock are distinct. -/
theorem paid_from_tickets (a : PreparedPlan r E B t w₁ z₀) (hi : a.plan.threshold ≤ i)
    (P : Packet r E D B U.W t i w₁.w.q)
    (T₀ : Prescriptions (2 * f.π.a) d a.plan.Active) (η₀ : ℝ) (n j : ℕ)
    (ν : Request (2 * f.π.a) d) (y₀ : a.plan.Active)
    (b : BeltAxes Δ (a.plan.params i P).ordinary (a.plan.params i P).privateDim
      r₀ y₀.1.val.val.1 charge)
    (design : pairDesign fit F₀ q₂ hc₂ K₂ hz = (T₀.instructions 0).design n j ν y₀ .H)
    (lead inside : P.Label → BeltRows v η s₀ m₀ M w₀ d₀ hm hm' fit F₀ q₂ hc₂ K₂ hz D₀ hw
      n (a.plan.params i P)
      ((a.plan.issuedCounts P hi (a.calendar i hi) (T₀.instructions 0)).len n j ν y₀)
      (P.two w₁.w) j a.plan.cutoff (Placements.fixedMargin (r.round.k i) η₀ j) a.plan.env)
    (arc : ∀ ℓ, (lead ℓ).Position b y₀.1.exponent (Function.Embedding.refl _) shared)
    (common : ∀ ℓ, (inside ℓ).Position b y₀.1.exponent shared (Function.Embedding.refl _))
    (hn : rawStart a hi P T₀ j ≤ n) (ℓ : P.Label)
    {g U₁ U₂ U₃ : ℝ} {I₁ J₁ L₁ : Type} [Fintype I₁] [Fintype J₁] [Fintype L₁]
    (tbl : PacketTable I₁ J₁ L₁) (pool : I₁) (plan : J₁) {C₀ : ℝ}
    (paid : tbl.rates.Paid (r.round.k i) g) (hC₀ : 0 < C₀)
    (hSs : b.dep.Ss.val = C₀ * r.round.k i) (hSm : b.dep.Sm.val = C₀ * r.round.k i)
    (haux : b.dep.auxiliary.val = C₀ * r.round.k i)
    (hfloor : tbl.rates.floor ≤ b.dep.pitchFloor C₀) (he : tbl.rates.floor ≤ b.dep.error.val)
    (htime : tbl.rates.floor ≤ b.dep.time.val)
    (card : (Fintype.card (RoleSlots.Arc Δ) : ℝ) ≤ a.plan.env.F)
    (hpA : (lead ℓ).pointCharge.offset ≤ U₁) (hsA : (lead ℓ).seedCharge.offset ≤ U₂)
    (hpB : (inside ℓ).pointCharge.offset ≤ U₁) (hsB : (inside ℓ).seedCharge.offset ≤ U₂ + U₃)
    {depth : ℕ} {B₁ : ℝ} (pool₀ : s₀.P.Charged depth B₁ (tbl.pools pool))
    (poolA : B₁ ≤ ordinary r.window.toBand (r.round.k i) + ramp r.window.toBand (r.round.k i))
    (poolB : B₁ ≤ commonHeight w₁.w P)
    (ra : (lead ℓ).A → Σ x : HRead v, x.moving.Chart (lead ℓ).Y)
    (rb : (inside ℓ).A → Σ x : HRead v, x.moving.Chart (inside ℓ).Y)
    (ea : ∀ x, (⟨(lead ℓ).p x, (lead ℓ).b x⟩ : Σ t : HRead v, t.moving.Chart (lead ℓ).Y) = ra x)
    (eb : ∀ x, (⟨(inside ℓ).p x, (inside ℓ).b x⟩ :
      Σ t : HRead v, t.moving.Chart (inside ℓ).Y) = rb x)
    (wa wb : HodgeBounds.CompositeHeights.Airy qbar)
    (wa₀ : tbl.rates.Covers (r.round.k i) ((Emb.mean qbar wa.val + 1) / 1))
    (wb₀ : tbl.rates.Covers (r.round.k i) ((Emb.mean qbar wb.val + 1) / commonHeight w₁.w P))
    (ca : ∀ z x, SeedLines.AxisBound v z wa (ra x))
    (cb : ∀ z x, SeedLines.AxisBound v z wb (rb x))
    (x y : (lead ℓ).Y) (l₀ N : ℕ) [NeZero N] (A₀ : Type) [Fintype A₀]
    (u regular : GrowthBudget (lead ℓ).L (lead ℓ).depth)
    (hm₂ : (2 : ℝ) ^ y₀.1.val.val.2.2 ≤ r.round.k i)
    (hx : N * l₀ = ((lead ℓ).depth x : ℕ)) (hy : N * l₀ = ((lead ℓ).depth y : ℕ))
    (hu : ∀ v σ, u.b v σ = ScalarGates.unitCost v N A₀
      (2 ^ (OperandPairs.orders hn y₀).taylor) ((lead ℓ).depth x) ((lead ℓ).depth y) l₀ l₀)
    (meshX : Real.log ((lead ℓ).depth x : ℕ) ≤
      tbl.rates.mesh * ordinary r.window.toBand (r.round.k i))
    (meshY : Real.log ((lead ℓ).depth y : ℕ) ≤
      tbl.rates.mesh * ordinary r.window.toBand (r.round.k i))
    (frame : frameBound N A₀ ≤ U₃)
    {Cr : ℝ} (hCr : 1 ≤ Cr)
    (copies : Cr ≤ tbl.regular plan * (1 + Real.log (r.round.k i)) ^ tbl.regDegree plan)
    (ht : regular.offset ≤ Cr * ((1 + 2 ^ (OperandPairs.orders hn y₀).taylor) * (r.round.k i : ℝ)))
    (lastA : (lead ℓ).last =
      (rampPrice (2 ^ (OperandPairs.orders hn y₀).taylor) x y l₀ N u).merge
        (regular.dilate (tbl.extra plan)))
    (lastB : (inside ℓ).last = 0)
    (cost : ∀ z : (lead ℓ).Y,
      let X := if z = (arc ℓ).order RoleSlots.time then (1 : ℝ) else
        ordinary r.window.toBand (r.round.k i) + ramp r.window.toBand (r.round.k i)
      tbl.rates.Covers (r.round.k i) ((u.slope z + 1) / X) ∧
      tbl.rates.Covers (r.round.k i) ((regular.slope z + 1) / X)) :
    (ofBelts a hi P T₀ η₀ n j ν y₀ b design lead inside arc common).Paid hn g ℓ
      (U₁, U₂ + U₃) := by
  have hO := ordinary_one r.window.toBand (one_le_two.trans (P.two w₁.w))
  have hA := hO.trans (le_add_of_nonneg_right
    (show 0 ≤ ramp r.window.toBand (r.round.k i) from Real.rpow_nonneg (Nat.cast_nonneg _) _))
  obtain ⟨split, reg, slope, pure⟩ :=
    arc_terminal (OperandPairs.orders hn y₀) (P.two w₁.w) hm₂ x y l₀ N A₀ u regular hx hy hu
      tbl.rates paid hO meshX meshY frame (tbl.extra plan) hCr (tbl.repeated plan copies) ht
  refine paid_of_rates a hi P T₀ η₀ n j ν y₀ b design lead inside arc common hn ℓ
    paid hC₀ hSs hSm haux hfloor he htime card hpA hsA hpB hsB _ _ lastA lastB split reg ?_
    ((inside ℓ).inside_cover tbl pool pool₀ rb eb (one_le_commonHeight w₁.w P) poolB wb wb₀ cb)
  intro z
  obtain ⟨point, seed⟩ := (lead ℓ).lead_cover tbl pool pool₀ ra ea (arc ℓ) hA poolA wa wa₀ ca z
  refine ⟨point, seed, ?_⟩
  rw [slope z, pure z]
  exact cost z

end HDay
end DirectCommon
end PreparedPlan
end
end SectionConjecture.LogBound.TorusLevels
