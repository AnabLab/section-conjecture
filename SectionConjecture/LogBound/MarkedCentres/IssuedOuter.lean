import SectionConjecture.LogBound.MarkedCentres.OuterBelts
import SectionConjecture.LogBound.PriceChange.IssuedSlotsBelt

/-!
# H coverage using the physical slot prescription

Trmean 190–268 and 316–323. The ordinary positions of the chart
increments are chosen on the full packet grid before the active label
is known. Both compiled lists may still use their own order and field.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCentres

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking AGp.Mark JointPlan PeriodBoxes Sampling

variable [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  {P : Packet r E D B W t i w.q} (C : ∀ a : P.Label, Centre P a H)

open CategoryTheory AlgebraicGeometry Limits TraceCharts Trace TraceRows
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {n N : ℕ} {V : Universal (target f.π.toProjector) n}
  {Uᵣ : ScalarOpen V.family} {Kᵣ L : Type} [Field Kᵣ] [Field L]
  [Algebra (MvPolynomial (Fin n) Uᵣ.C.R) Kᵣ] [Algebra Kᵣ L]
  {Bᵣ : TorusCharts.Centre Uᵣ N Kᵣ L} {J I Hᵣ : Type} {Dᵣ : Bᵣ.Paths J I Hᵣ}
  {σᵣ : k →+* ℂ} {sᵣ : V.family.Normalized l.T}
  {ι : Type} {zᵣ : ι → l.T.R} {Cᵣ : Dᵣ.OnCover sᵣ zᵣ σᵣ}
  {Tᵣ : Type} [CommRing Tᵣ] {pᵣ : Bᵣ.ring[X] →+* Tᵣ} {qᵣ : Tᵣ →+* Bᵣ.ring}
  {Pᵣ : PuncturedLineData Bᵣ.ring} {Q : PuncturedLineData Tᵣ}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

variable [IsDomain Tᵣ]
  {A : Type} {Y : A → Tᵣ} (R : BlockModel Cᵣ pᵣ qᵣ Pᵣ Q Y)
  {Eᵣ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ Eᵣ]
  {cᵣ : Eᵣ} {a : LegendreBlock.Pair cᵣ}

local notation "N₁" => Cᵣ.P.Cover Bᵣ.ring

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart cᵣ).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

variable [DecidableEq J]

variable [Fintype Λ₀] [Fintype J] [FiniteDimensional Kᵣ L]

local notation "R₁" => Localization.Away Cᵣ.P.d

open OAI.Analysis.Harmonic MeasureTheory Arith ReceiverCost RowLaws PriceRows
open scoped OAI.Analysis.Harmonic EmbeddingLaw
open CostedLists Volume SignedSamples Scored Trace MarkedCatalogue
open Tensor Schanuel Schanuel.Presentation Schanuel.Window Schanuel.ThermalPrice
open Schanuel.Pairing Schanuel.Circuit Pivot FullRows
attribute [local instance] Packet.positive TraceRows.Slots.outer_prob

open Presentation Circuit CAT Window HodgeBounds.FourierGates
open HodgeBounds.DiagramBounds BoundaryCosts LeafTemplates LeafPlacement
open Seating Arena SeedCompilation Adapter ShiftedLattice Construction
open OperandSheets OperandLetters PriceChange SeedEstimates.ArchSlice
open scoped Grid Alphabet
local instance issuedOuterSky : InterpolationSystem := recovery.sky

variable (org : Origin f.π.A f.π.a)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut f.π.A) (hg : 0 < f.π.a)
    (i₀ : ι₀) (hT : (targetCart f.π.toProjector).hom ⁻¹ᵁ (cuts i₀).locus ≤
      (principalEmb l.T Cᵣ.P.d).opensRange)
    {b₁ j₁ w₀ : ℕ} [NeZero w₀] {q₁ M₁ A₁ L₀ ε : ℝ} {c₁ : RowLaws.Parameters}
    (hε : 0 < ε) (dir : Bool)
    (gates : ArcGates w P c₁ b₁ j₁ (R.sheetCount paths frames levels w₀) M₁ q₁ A₁)
    (price : ℝ)
    (roof : Roof qbar Set.univ) (rate : ℝ)

local notation "zone" => SectionChart.region (Divisors.sections (Cut.divisors org cuts hg) w.c)
local notation "scale₀" => (r.round.k i : ℝ)

variable {B₀ : Type} [Fintype B₀] {ι₁ : B₀ → Type} [∀ z, Finite (ι₁ z)]
    {J₀ α₀ η' : ℝ} (v : Moving ι₁ (r.round.k i : ℝ) J₀ α₀) (η : ℝ)
    (s₀ : SeedEstimates.Program (r.round.k i : ℝ) η' J₀ α₀) (M : Reg ℕ) (d : ℕ → ℕ)
    [∀ i, NeZero (d i)]
    {R₀ : Type} {m₁ m₂ : Menu} (hm : v.prep.meal.menu = m₁) (hm' : s₀.prep.meal.menu = m₂)
    {t₁ C₂ ζ : ℝ} {r₁ : R₀ → List ℝ} (fit : Fits (Sum.elim (pairSites (r.round.k i : ℝ) m₁ m₂) r₁) t₁)
    (F : SignalTerms.Tree R₀) (q : ℕ) (hc₂ : 0 < C₂) (K₂ : ℝ) (hz : 0 < ζ)
    (D₀ : DigitLayout (v.page η (j₁ + 3)) M (scalarPage s₀ (j₁ + 3))
      (pairSites (r.round.k i : ℝ) m₁ m₂) r₁)
    (hw : (Reg.prod (v.page η (j₁ + 3)) (M.prod (scalarPage s₀ (j₁ + 3)))).Dyadic)
    {env : Envelope}

local notation "design₀" => pairDesign fit F q hc₂ K₂ hz
variable (arc common : P.Label → BeltRows v η s₀ (j₁ + 3) M w₀ d hm hm' fit F q hc₂ K₂ hz
  D₀ hw b₁ c₁ (R.sheetCount paths frames levels w₀) (P.two w) j₁ M₁ ε env)

variable {Δ : Type} {layout : RoleSlots.Slots Δ c₁.ordinary c₁.privateDim}
    {wind : RoleSlots.Arc Δ → ℕ+} {shift : RoleSlots.Arc Δ → Circle}
    {ord : RoleSlots.Orders} {dep : RoleSlots.Depths} {σ₀ : ℝ}
    (uA : ∀ a, (arc a).RoleView layout wind shift ord dep σ₀)
    (uB : ∀ a, (common a).RoleView layout wind shift ord dep σ₀)
    (ix : Fin f.π.a ↪ Δ) (anchor : P.Label)

include hT uA in
set_option maxHeartbeats 400000 in
/-- Supply the registered gate identities separately for the two lists.
The role restrictions on the banks supply a common partition, including
the two scalar directions, for every active reference. -/
theorem covered_issued [Algebra.IsAlgebraic ℚ k]
    (K' : IntermediateField ℚ k) [FiniteDimensional ℚ K']
    (hK : TorusCharts.Contains (f := f) E (R.graph_field f.π.toProjector K').choose)
    (hU : U₀ ⊆ TraceRows.good (Cut.divisors org cuts hg).M)
    (hL : (CommonAxes.observation_disk zone org).choose ≤ L₀)
    (hK₁ : (CommonAxes.observation_disk zone org).choose_spec.choose ≤ dep.delta.val * scale₀)
    (both : (zone).ContainsBoth (dep.delta.val * scale₀) L₀)
    {C₀ c₀ : ℝ} (hC : 0 < C₀) (hc : 0 < c₀) {m₀ : ℕ}
    (hm₀ : (design₀).pair.letters ≤ m₀) (hm₁ : (m₀ : ℝ) + 2 ≤ env.F)
    (hmargin : env.F ≤ rate)
    (family : ∀ z, SeedEstimates.CuspPath.Family s₀.P s₀.o s₀.d (SeedEstimates.band s₀.ι s₀.p z))
    (hr : s₀.mesh = SeedEstimates.tateMesh family) (own : ↑s₀.o.2.1 ⊆ Set.range s₀.φ)
    (first : ∀ a, gates.first a = (arc a).compiled p hε dir)
    (second : ∀ a, gates.second a = (common a).compiled p hε dir)
    (read :
      let lead : Blocks w P c₁ b₁ j₁ (R.sheetCount paths frames levels w₀) M₁ :=
        fun a => (arc a).compiled p hε dir
      let inner : Blocks w P c₁ b₁ j₁ (R.sheetCount paths frames levels w₀) M₁ :=
        fun a => (common a).compiled p hε dir
      let actual : ArcGates w P c₁ b₁ j₁ (R.sheetCount paths frames levels w₀) M₁ q₁ A₁ :=
        { gates with first := lead, second := inner }
      let axes : CommonAxes (c := c₁) (actual.internal price) f.π.a (dep.delta.val * scale₀) :=
        BeltRows.issuedAxes p hε dir A₁ price gates.strike common uB ix anchor
      BeltInputs (L₀ := L₀) w C R paths frames levels org cuts hg
              actual price axes roof rate v η s₀ M d hm hm' fit F q hc₂ K₂ hz D₀ hw arc common) :
    ∃ slots : Slots c₁ f.π.a,
      Covered (R := roof) (w := w) (gates.lead price) (gates.internal price) slots
        zone (dep.delta.val * scale₀) L₀ (TraceBounds.ofControl zone hC hc
          (rowControl env.F (rowRate m₀ rate))).cost := by
  let lead : Blocks w P c₁ b₁ j₁ (R.sheetCount paths frames levels w₀) M₁ :=
    fun a => (arc a).compiled p hε dir
  let inner : Blocks w P c₁ b₁ j₁ (R.sheetCount paths frames levels w₀) M₁ :=
    fun a => (common a).compiled p hε dir
  let actual : ArcGates w P c₁ b₁ j₁ (R.sheetCount paths frames levels w₀) M₁ q₁ A₁ :=
    { gates with first := lead, second := inner }
  have he : gates = actual := by
    have h₁ : gates.first = lead := funext first
    have h₂ : gates.second = inner := funext second
    unfold actual
    rw [← h₁, ← h₂]
  let axes : CommonAxes (c := c₁) (actual.internal price) f.π.a (dep.delta.val * scale₀) :=
    BeltRows.issuedAxes p hε dir A₁ price gates.strike common uB ix anchor
  have shared := BeltRows.issued_shared p hε dir A₁ price gates.strike common uB ix anchor arc uA
  refine ⟨axes.slots, ?_⟩
  rw [he]
  exact covered_belts w C R paths frames levels org cuts hg i₀ hT hε dir
    actual price axes roof rate v η s₀ M d hm hm' fit F q hc₂ K₂ hz D₀ hw arc common
    K' hK hU hL hK₁ both hC hc hm₀ hm₁ hmargin family hr own
    (fun _ => rfl) (fun _ => rfl) (fun a₀ a y => (shared a₀ a y).1) read

end SectionConjecture.LogBound.MarkedCentres
