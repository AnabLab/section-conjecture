import SectionConjecture.LogBound.MarkedCentres.OuterGraphs
import SectionConjecture.LogBound.TraceCharts.SheetFamily
import SectionConjecture.LogBound.TraceCharts.GraphField
import SectionConjecture.LogBound.TraceCharts.SheetCover
import SectionConjecture.LogBound.SignedSamples.CoverEntry
import SectionConjecture.LogBound.PriceChange.BeltCover

/-!
# The trace law of a pair on a finite family of sheets

Trmean 190–268 and 316–323. Choose the graph at an active reference
for each compatible embedding. The input at the two ordered arrays
consists of local lifts and readings. The common endpoint comes from
the division lift and the original displacement on the issued axes.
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
  (sheets : SheetFamily (Cᵣ.P.Cover Bᵣ.ring)) [FiniteDimensional Kᵣ L]

local notation "N₁" => Cᵣ.P.Cover Bᵣ.ring
local notation "R₁" => Localization.Away Cᵣ.P.d

open OAI.Analysis.Harmonic MeasureTheory Arith ReceiverCost RowLaws PriceRows
open scoped OAI.Analysis.Harmonic EmbeddingLaw
open CostedLists Volume SignedSamples Scored Trace MarkedCatalogue
open Tensor Schanuel Schanuel.Presentation Schanuel.Window Schanuel.ThermalPrice
open Schanuel.Pairing Schanuel.Circuit Pivot FullRows
attribute [local instance] Packet.positive TraceRows.Slots.outer_prob

open Presentation Circuit CAT Window HodgeBounds.FourierGates
open HodgeBounds.DiagramBounds BoundaryCosts LeafTemplates LeafPlacement
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open Seating Arena SeedCompilation Adapter ShiftedLattice Construction
open OperandSheets OperandLetters PriceChange SeedEstimates.ArchSlice
open scoped Grid Alphabet
local instance graphBeltSky : InterpolationSystem := recovery.sky

local notation "Towers" => SheetFamily.joint sheets
local notation "xb" => SheetFamily.base sheets

variable (org : Origin f.π.A f.π.a)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut f.π.A) (hg : 0 < f.π.a)
    (i₀ : ι₀) (hT : (targetCart f.π.toProjector).hom ⁻¹ᵁ (cuts i₀).locus ≤
      (principalEmb l.T Cᵣ.P.d).opensRange)
    {b₁ j₁ w₀ : ℕ} [NeZero w₀] {q₁ M₁ A₁ K₁ L₀ ε : ℝ} {c₁ : RowLaws.Parameters}
    (hε : 0 < ε) (dir : Bool)
    (gates : ArcGates w P c₁ b₁ j₁ (sheets.count (C := Cᵣ) w₀) M₁ q₁ A₁)
    (price : ℝ) (axes : CommonAxes (gates.internal price) f.π.a K₁)
    (roof : Roof qbar Set.univ) (rate : ℝ)

local notation "zone" => SectionChart.region (Divisors.sections (Cut.divisors org cuts hg) w.c)
local notation "domain₀" => Region.domain zone L₀
local notation "target₀" => targetCart f.π.toProjector
local notation "level₀" => units (P.two w) b₁ j₁
local notation "count₀" => sheets.count (C := Cᵣ) w₀
local notation "scale₀" => (r.round.k i : ℝ)

/-- All changes of graph for one outer draw. The comparison retains every
embedding agreeing on the packet and every reference in the domain. -/
def GraphComparisons (slots : TraceRows.Slots c₁ f.π.a) : Prop :=
  ∀ᵐ x ∂slots.outerLaw roof b₁, ∀ φ : P.point.C.sample.s.L →ₐ[f.π.F] ℂ,
    ∀ he : φ.toRingHom = x.1.1.comp (subq P.point.C.sample.s.L),
  let τ : qbar →+* ℂ := x.1.1
  ∃ ev : P.Label → Evaluation Cᵣ (zone).B domain₀,
    (∀ a : P.Label,
      letI : Algebra k ℂ := (τ.comp (C a).ext.toQ).toAlgebra
      have hi : (algebraMap k ℂ).comp f.π.incl = algebraMap f.π.F ℂ := (C a).arch_incl τ φ he
      (ev a).emb = τ.comp (C a).ext.toQ ∧
      ∀ v ∈ domain₀, (ev a).u v =
        chartValue l.T (pointAt hi (targetCart f.π.toProjector) org.lie v)) ∧
    ∀ a₁ a₀ : P.Label, ∀ {x₀ : Space f.π.a} (hx : x₀ ∈ domain₀),
      ∃ (d : R₁ ≃+* R₁) (j : N₁ ≃+* N₁) (e : Towers ≃+* Towers),
        sheets.fixed j ∧
        (∀ a, j (algebraMap R₁ N₁ a) = algebraMap R₁ N₁ (d a)) ∧
        (∀ a, e (algebraMap N₁ Towers a) = algebraMap N₁ Towers (j a)) ∧
        (∀ v ∈ domain₀, ((ev a₁).ρ hx v).comp d.toRingHom = (ev a₀).ρ hx v) ∧
        ∀ u : Towers →+* qbar, (xb u).comp j.toRingHom = xb (u.comp e.toRingHom) ∧
          sheets.same u (u.comp e.toRingHom)

variable {B₀ : Type} [Fintype B₀] {ι₁ : B₀ → Type} [∀ z, Finite (ι₁ z)]
    {J₀ α₀ η' : ℝ} (v : Moving ι₁ (r.round.k i : ℝ) J₀ α₀) (η : ℝ)
    (s₀ : SeedEstimates.Program (r.round.k i : ℝ) η' J₀ α₀) (M : Reg ℕ) (d : ℕ → ℕ)
    [∀ i, NeZero (d i)]
    {R₀ : Type} {m₁ m₂ : Menu} (hm : v.prep.meal.menu = m₁) (hm' : s₀.prep.meal.menu = m₂)
    {t₁ C₂ ζ : ℝ} {r₁ : R₀ → List ℝ}
    (fit : Fits (Sum.elim (pairSites (r.round.k i : ℝ) m₁ m₂) r₁) t₁)
    (F : SignalTerms.Tree R₀) (q : ℕ) (hc₂ : 0 < C₂) (K₂ : ℝ) (hz : 0 < ζ)
    (D₀ : DigitLayout (v.page η (j₁ + 3)) M (scalarPage s₀ (j₁ + 3))
      (pairSites (r.round.k i : ℝ) m₁ m₂) r₁)
    (hw : (Reg.prod (v.page η (j₁ + 3)) (M.prod (scalarPage s₀ (j₁ + 3)))).Dyadic)
    {env : Envelope}

local notation "design₀" => pairDesign fit F q hc₂ K₂ hz
local notation "bank₀" => hBank v η s₀ (j₁ + 3) M w₀ d fit F q hc₂ K₂ hz D₀ hw b₁
local notation "page₀" => Reg.prod (v.page η (j₁ + 3)) (M.prod (scalarPage s₀ (j₁ + 3)))
local notation "list₀" => BeltRows v η s₀ (j₁ + 3) M w₀ d hm hm' fit F q hc₂ K₂ hz
  D₀ hw b₁ c₁ count₀ (P.two w) j₁ M₁ ε env
local notation "left₀" => alignTerm p ε
  (GatedTrees.Pair.term (OperandLetters.Design.pair design₀) (signal scale₀ j₁) (!dir))
local notation "right₀" => alignTerm p ε
  (GatedTrees.Pair.term (OperandLetters.Design.pair design₀) (signal scale₀ j₁) dir)
local notation "mark₀" x:max => GateBlock.marked (BeltRows.compiled x p hε dir) A₁ price
  (ArcGates.strike gates)

variable (arc common : P.Label → BeltRows v η s₀ (j₁ + 3) M w₀ d hm hm' fit F q hc₂ K₂ hz
  D₀ hw b₁ c₁ (sheets.count (C := Cᵣ) w₀) (P.two w) j₁ M₁ ε env)

set_option maxHeartbeats 400000 in
/-- The reference tag family and estimates precede the inner draw. The
inputs for its two endpoints only concern the individual shots on a
neighbourhood of zero, with the graph transport supplied at the observed
label. No continuation, assignment or trace estimate is required here. -/
def GraphBeltInputs : Prop :=
  ∀ᵐ x₁ ∂axes.slots.outerLaw roof b₁, ∀ a₀ : P.Label,
    accepted (W := U₀) P.point.Z.points P.point.C.sample.s P.readings.shift a₀
      (x₁.1.1.comp (subq P.point.C.sample.s.L)) →
    ∀ (φ : P.point.C.sample.s.L →ₐ[f.π.F] ℂ)
      (he : φ.toRingHom = x₁.1.1.comp (subq P.point.C.sample.s.L))
      (ev : P.Label → Evaluation Cᵣ (zone).B domain₀),
    (∀ a : P.Label,
      letI : Algebra k ℂ := (x₁.1.1.comp (C a).ext.toQ).toAlgebra
      have hi : (algebraMap k ℂ).comp f.π.incl = algebraMap f.π.F ℂ := (C a).arch_incl x₁.1.1 φ he
      (ev a).emb = x₁.1.1.comp (C a).ext.toQ ∧
        ∀ v ∈ domain₀, (ev a).u v = chartValue l.T (pointAt hi target₀ org.lie v)) →
    ∀ {x₀ : Space f.π.a} (hx : x₀ ∈ domain₀),
    let G₀ := sheets.graph (ev a₀) hx w₀
    letI : NeZero G₀.w := inferInstanceAs (NeZero w₀)
    ∃ (Z : BeltCloud v η (j₁ + 3) d b₁ G₀) (ma sa : ℝ),
      (common a₀).ScalarAt x₁.1.1 ∧ 0 ≤ ma + sa ∧ ma + sa ≤ rate ∧
      Z.A₀ ^ LeafGates.factors v.prep.pile ≤ exp (ma * (level₀).R / (level₀).lam) ∧
      (common a₀).scalarBound x₁.1.1 ≤ exp (sa * (level₀).R / (level₀).lam) ∧
      ∀ᵐ z ∂(tags P.Label).prod (Flags.PhaseTests.law f.π.a),
        accepted (W := U₀) P.point.Z.points P.point.C.sample.s P.readings.shift z.1
          φ.toRingHom →
        (∃ (d' : R₁ ≃+* R₁) (j : N₁ ≃+* N₁) (e : Towers ≃+* Towers),
          sheets.fixed j ∧
          (∀ a, j (algebraMap R₁ N₁ a) = algebraMap R₁ N₁ (d' a)) ∧
          (∀ a, e (algebraMap N₁ Towers a) = algebraMap N₁ Towers (j a)) ∧
          (∀ v ∈ domain₀, ((ev z.1).ρ hx v).comp d'.toRingHom = (ev a₀).ρ hx v) ∧
          ∀ u : Towers →+* qbar, (xb u).comp j.toRingHom = xb (u.comp e.toRingHom) ∧
            sheets.same u (u.comp e.toRingHom)) →
        let obs := axes.slots.recover b₁ (x₁, z)
        (arc z.1).MovingAt x₁.1.1 ∧ (common z.1).MovingAt x₁.1.1 ∧
        (∃ (path : ℂ → Space f.π.a) (V : Set ℂ), IsOpen V ∧ Convex ℝ V ∧
          0 ∈ V ∧ 1 ∈ V ∧ DifferentiableOn ℂ path V ∧ Set.MapsTo path V domain₀ ∧
          path 1 ∈ (zone).C ∧ (arc z.1).Germ G₀ Z obs path) ∧
        ∀ y ∈ (zone).D, TraceRows.project (zone).B y =
          w.c.values P.point.Z.points P.point.C.sample.s P.readings.shift φ z.1 →
          let path := fun u => y + org.κ (axes.ray x₁ z.2 z.1 u)
          ∀ ρ > 1, DifferentiableOn ℂ path (ball 0 ρ) →
            Set.MapsTo path (ball 0 ρ) domain₀ → (common z.1).Germ G₀ Z obs path

omit [IsAlgClosed k] in
set_option maxHeartbeats 400000 in
/-- Use the two actual compiled H arrays under their original law. The
two assignments are made to one cover. The same bank fit pays for the
heated wire, the size of the register and the aligned scores. -/
theorem covered_belts_of_graphs
    (graphs : GraphComparisons (Cᵣ := Cᵣ) (L₀ := L₀) (b₁ := b₁) w C sheets org cuts hg roof
      axes.slots)
    (hU : U₀ ⊆ TraceRows.good (Cut.divisors org cuts hg).M)
    (hL : (CommonAxes.observation_disk zone org).choose ≤ L₀)
    (hK₁ : (CommonAxes.observation_disk zone org).choose_spec.choose ≤ K₁)
    (both : (zone).ContainsBoth K₁ L₀)
    {C₀ c₀ : ℝ} (hC : 0 < C₀) (hc : 0 < c₀) {m₀ : ℕ}
    (hm₀ : (design₀).pair.letters ≤ m₀) (hm₁ : (m₀ : ℝ) + 2 ≤ env.F)
    (hmargin : env.F ≤ rate)
    (family : ∀ z, SeedEstimates.CuspPath.Family s₀.P s₀.o s₀.d (SeedEstimates.band s₀.ι s₀.p z))
    (hr : s₀.mesh = SeedEstimates.tateMesh family) (own : ↑s₀.o.2.1 ⊆ Set.range s₀.φ)
    (first : ∀ a, gates.first a = (arc a).compiled p hε dir)
    (second : ∀ a, gates.second a = (common a).compiled p hε dir)
    (shared : ∀ a₀ a y,
      SharedSlot axes.slots (mark₀ (common a₀)) (mark₀ (arc a))
        ((common a₀).ξ y) ((arc a).ξ y) ∧
      SharedSlot axes.slots (mark₀ (common a₀)) (mark₀ (common a))
        ((common a₀).ξ y) ((common a).ξ y))
    (read : GraphBeltInputs (L₀ := L₀) w C sheets org cuts hg
      gates price axes roof rate v η s₀ M d hm hm' fit F q hc₂ K₂ hz D₀ hw arc common) :
    Covered (R := roof) (w := w) (gates.lead price) (gates.internal price) axes.slots
      zone K₁ L₀ (TraceBounds.ofControl zone hC hc
        (rowControl env.F (rowRate m₀ rate))).cost := by
  have paid := (common (Classical.arbitrary P.Label)).paid
  let j₀ : Fin count₀ := ⟨0, paid.pos⟩
  let : NeZero count₀ := ⟨paid.pos.ne'⟩
  let : Nonempty (bank₀).X := (FixedPorts.row page₀ w₀ d q).nonempty b₁
  have len : (left₀).size + (right₀).size ≤ m₀ := by
    rw [alignTerm_size, alignTerm_size]
    have sz := ((design₀).pair.row_format.choose_spec (level₀).R (level₀).R_pos (!dir)).1
    rw [Bool.not_not] at sz
    exact sz.le.trans hm₀
  have ha : 0 ≤ rate := (zero_le_one.trans env.one).trans hmargin
  refine covered_of_physical_rows (v := c₁) (bank := (bank₀).bank) (u := left₀) (v₀ := right₀)
    (gates.lead price) (gates.internal price) (Cut.divisors org cuts hg) axes hU both
    hC hc (paid.heat j₀) (paid.size.choose_spec.2 j₀) paid.size.choose_spec.1 len hm₁ ha ?_
  dsimp only
  unfold GraphComparisons at graphs
  unfold GraphBeltInputs at read
  filter_upwards [graphs, read] with x₁ hx hd active φ he
  refine active.elim fun a₀ ha₀ => ?_
  refine (hx φ he).elim fun ev data => ?_
  have hev := data.1
  have changeGraph := data.2
  obtain ⟨x₀, hx₀⟩ := (zone).nonempty
  have hmem := both.arc hx₀
  let G₀ := sheets.graph (ev a₀) hmem w₀
  let : NeZero G₀.w := inferInstanceAs (NeZero w₀)
  refine (hd a₀ ha₀ φ he ev hev hmem).elim fun Z h => h.elim fun ma h =>
    h.elim fun sa h => h.elim fun strict h => h.elim fun hn h => h.elim fun hpay h =>
    h.elim fun hM h => h.elim fun hS hrows => ?_
  have hgen := sheets.graph_adjoin (ev a₀) hmem w₀
  refine (belt_cover G₀ Z p hε dir A₁ price gates.strike
    axes.slots x₁ a₀ (common a₀) ((zone).open_domain L₀) hgen
    (fun f _ hu => (ev a₀).ρ_analyticAt hmem f hu) family hr own strict ma sa rate hn hpay
    hmargin hM hS).elim fun F₀ h => h.elim fun bounds assign => ?_
  refine ⟨_, _, inferInstance, F₀, _, _, _, (Real.exp_pos _).le, (Real.exp_pos _).le, le_rfl,
    le_rfl, le_rfl, bounds, ?_⟩
  refine (exists_common_lifts w P (Cut.divisors org cuts hg) hU φ).elim fun centre hc' => ?_
  filter_upwards [hrows] with z hz₁ accepted₁
  refine (hz₁ accepted₁ (changeGraph z.1 a₀ hmem)).elim fun strictA h =>
    h.elim fun strictB h => h.elim fun arcPath commonPath => ?_
  refine arcPath.elim fun path h => h.elim fun V h => h.elim fun ho h =>
    h.elim fun hv h => h.elim fun h₀ h => h.elim fun h₁ h => h.elim fun hp h =>
    h.elim fun hps h => h.elim fun hend germ => ?_
  have lead := assign (arc z.1) z.1 z.2 (fun y => (shared a₀ z.1 y).1)
    strictA V ho hv h₀ h₁ path hp hps germ
  have hcentre := hc' z.1 accepted₁
  have hd₀ := hcentre.1.1
  have heq := hcentre.1.2
  have hdisp := hcentre.2
  have disk := (CommonAxes.observation_disk zone org).choose_spec.choose_spec axes hK₁ z.1
  refine disk.elim fun ρ h => ?_
  have hρ := h.1
  have ray := h.2 L₀ hL _ hd₀ x₁ z.2
  have hdiff := ray.1
  have hmap := ray.2.1
  have hpt := ray.2.2.2
  have h₀' : (0 : ℂ) ∈ ball 0 ρ := mem_ball_self (zero_lt_one.trans hρ)
  have h₁' : (1 : ℂ) ∈ ball 0 ρ := by simpa [mem_ball] using hρ
  have inside := assign (common z.1) z.1 z.2 (fun y => (shared a₀ z.1 y).2)
    strictB _ isOpen_ball (convex_ball _ _) h₀' h₁' _ hdiff hmap
    (commonPath _ hd₀ heq ρ hρ hdiff hmap)
  let obs := axes.slots.recover b₁ (x₁, z)
  refine ⟨⟨_, hend, ?_⟩, centre z.1 + org.κ (axes.ray x₁ z.2 z.1 1), ?_, ?_⟩
  · exact (congrArg (fun Q => F₀.Assigned (GateBlock.marked Q A₁ price gates.strike)
      obs right₀ (path 1)) (first z.1)).mpr lead
  · exact (congrArg (fun Q => F₀.Assigned (GateBlock.marked Q A₁ price gates.strike)
      obs right₀ (centre z.1 + org.κ (axes.ray x₁ z.2 z.1 1))) (second z.1)).mpr inside
  · exact (congrArg (fun y => w.c.point (TraceRows.project (zone).B y)) hpt).trans (hdisp _)

end SectionConjecture.LogBound.MarkedCentres
