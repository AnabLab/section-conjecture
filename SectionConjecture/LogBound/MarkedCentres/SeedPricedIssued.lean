import SectionConjecture.LogBound.MarkedCentres.IssuedGraph
import SectionConjecture.LogBound.TraceCharts.SeedSheetFamily
import SectionConjecture.LogBound.MarkedCentres.SeedComparisons
import SectionConjecture.LogBound.TraceCharts.SeedPricedCloud

/-!
# The reference choice and payment on the original H slice

Trmean 190–268 and 316–323. Choose the day threshold before the
observed embedding and the two arrays. Only the moving tags and their
small-disc estimates are needed at a path. The reference supplies the
scalar estimates independently of the two local prices.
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
  {Bᵣ : TorusCharts.Centre Uᵣ N Kᵣ L}
  {Seed : Type} {J I Hᵣ : Seed → Type} {Dᵣ : ∀ t, Bᵣ.Paths (J t) (I t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : V.family.Normalized l.T}
  {ι : Type} {zᵣ : ι → l.T.R}
  {Cᵣ : (TorusCharts.Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport SeedLines

variable (R : SeedLines Cᵣ) (frames : ∀ t, SeedFrames (R.line t).cage.W)
    [Fintype Seed] (levels : Seed → ℕ) (pitch : ℕ+)
    (hpitch : ∀ t, Nat.card (GL (frames t).I (ZMod (2 ^ levels t))) ∣ pitch.val)
    [DecidableEq Seed] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [FiniteDimensional Kᵣ L]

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
open Seating Arena SeedCompilation Adapter ShiftedLattice Construction
open OperandSheets OperandLetters PriceChange SeedEstimates.ArchSlice
open scoped Grid Alphabet
local instance seedPriceSky : InterpolationSystem := recovery.sky

local notation "Towers" => SeedLines.AtOrder.joint R frames levels pitch hpitch
local notation "xb" => SeedLines.AtOrder.base R frames levels pitch hpitch

variable (org : Origin f.π.A f.π.a)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut f.π.A) (hg : 0 < f.π.a)
    (i₀ : ι₀) (hT : (targetCart f.π.toProjector).hom ⁻¹ᵁ (cuts i₀).locus ≤
      (principalEmb l.T Cᵣ.P.d).opensRange)

    {H₀ L₀ : ℝ} {b₀ : ℕ} (h₀ : 1 ≤ b₀)
    (disc : R.Discs)
    (hi : ∀ t, b₀ ≤ levels t) (base₀ : ∀ t, (R.line t).M.D.R →+* qbar)

local notation "zone" => SectionChart.region (Divisors.sections (Cut.divisors org cuts hg) w.c)
local notation "domain₀" => Region.domain zone L₀
local notation "target₀" => targetCart f.π.toProjector
local notation "scale₀" => (r.round.k i : ℝ)

open Groups Arith SeedLines

include hT hi base₀ in
set_option maxHeartbeats 400000 in
/-- It is enough to identify the two ordered germs at each recovered
observation, with a common tag family on the cover. -/
theorem seed_priced_issued [Algebra.IsAlgebraic ℚ k]
    {P₀ : ∀ t, ℝ → ((R.line t).M.D.R →+* ℂ) → Prop} (hP : ∀ t, Growth (P₀ t))
    (hH : 1 ≤ H₀) (hL : 0 ≤ L₀) {K₀ : ℝ} (hK : H₀ * (1 + L₀) < K₀)
    (hb : ∀ χ, overPeriod org cuts hg (periodProjection target₀ Cᵣ) L₀ χ →
      ∀ t, (R.line t).seedDiscAt H₀ L₀ χ (disc t χ) ∧
        ∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) → P₀ t L₀ (disc t χ s))
    {C₀ : ℝ} (hl : L₀ ≤ scale₀) (hC : 0 ≤ C₀)
    (hk' : K₀ ≤ C₀ * scale₀) (C₂₀ L₁ : ℕ)
    {J₀ α₀ η' : ℝ} (s₀ : SeedEstimates.Program scale₀ η' J₀ α₀) :
    ∀ᶠ b₁ in atTop,
    ∀ {c₁ : RowLaws.Parameters} {band : Scales.Band} {N₀ : ℕ}
      (plan : ProgramModes c₁ band N₀ (r.round.k i)) (y : band.ProgramMode N₀),
      plan.orders.start ≤ b₁ →
    ∀ (j₁ : ℕ) {B₀ : Type} [Fintype B₀] {ι₁ : B₀ → Type} [∀ z, Finite (ι₁ z)]
      (v : Moving ι₁ scale₀ J₀ α₀)
      (sources : ∀ t, R.BeltSource frames levels b₀ (SeedEstimates.band ι₁ v.p t))
      (norm : R.TicketShift frames levels pitch hpitch),
      (∀ t, (sources t).l ≤ L₁ ∧ (sources t).jets ≤ C₂₀) → Ready (r.round.k i) v.m v.p →
    let η := Flags.Amplitude.dyadic y.val.val.2.2
    let ma := DiagramBounds.size v.budget.invoice.recipe.pile * movingRate H₀ C₀ (C₂₀ + 1) L₁
    ∀ {w₀ : ℕ} [NeZero w₀] (M : Reg ℕ) (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R₀ : Type} {m₁ m₂ : Menu} (hm : v.prep.meal.menu = m₁) (hm' : s₀.prep.meal.menu = m₂)
    {t₁ C₂ ζ : ℝ} {r₁ : R₀ → List ℝ}
      (fit : Fits (Sum.elim (pairSites (r.round.k i : ℝ) m₁ m₂) r₁) t₁)
    (F : SignalTerms.Tree R₀) (q : ℕ) (hc₂ : 0 < C₂) (K₂ : ℝ) (hz : 0 < ζ)
    (D₀ : DigitLayout (v.page η (j₁ + 3)) M (scalarPage s₀ (j₁ + 3))
      (pairSites (r.round.k i : ℝ) m₁ m₂) r₁)
    (hw : (Reg.prod (v.page η (j₁ + 3)) (M.prod (scalarPage s₀ (j₁ + 3)))).Dyadic)
    {env : Envelope}
    {q₁ M₁ A₁ ε : ℝ} (hε : 0 < ε) (dir : Bool)
    (gates : ArcGates w P c₁ b₁ j₁ (AtOrder.sheetCount R frames levels pitch hpitch w₀) M₁ q₁ A₁)
    (price : ℝ)
    (roof : Roof qbar Set.univ) (rate : ℝ),
    ma + env.F ≤ rate →
    let Rows := BeltRows v η s₀ (j₁ + 3) M w₀ d hm hm' fit F q hc₂ K₂ hz D₀ hw b₁ c₁
      (AtOrder.sheetCount R frames levels pitch hpitch w₀) (P.two w) j₁ M₁ ε env
    ∀ arc common : P.Label → Rows,
    ∀ {Δ : Type} {layout : RoleSlots.Slots Δ c₁.ordinary c₁.privateDim}
    {wind : RoleSlots.Arc Δ → ℕ+} {shift : RoleSlots.Arc Δ → Circle}
    {ord : RoleSlots.Orders} {dep : RoleSlots.Depths} {σ₀ : ℝ}
    (_uA : ∀ a, (arc a).RoleView layout wind shift ord dep σ₀)
    (uB : ∀ a, (common a).RoleView layout wind shift ord dep σ₀)
    (ix : Fin f.π.a ↪ Δ) (anchor : P.Label),
    H₀ * (1 + L₀) < scale₀ ^ σ₀ → dep.Sm.val = K₀ →
    ord.em.val = pitch.val →
    (∀ τ : qbar →+* ℂ, s₀.P.w.s (Emb.ofCompleted none τ) ≤ dep.Ss.val) →
    ∀ (K' : IntermediateField ℚ k) [FiniteDimensional ℚ K']
    (_hK' : TorusCharts.Contains (f := f) E (R.joint_field f.π.toProjector K').choose)
    (_hU : U₀ ⊆ TraceRows.good (Cut.divisors org cuts hg).M)
    (_hL' : (CommonAxes.observation_disk zone org).choose ≤ L₀)
    (_hK₁ : (CommonAxes.observation_disk zone org).choose_spec.choose ≤ dep.delta.val * scale₀)
    (_both : (zone).ContainsBoth (dep.delta.val * scale₀) L₀)
    {C₃ c₀ : ℝ} (hC₃ : 0 < C₃) (hc : 0 < c₀) {m₀ : ℕ}
    (_hm₀ : (pairDesign fit F q hc₂ K₂ hz).pair.letters ≤ m₀) (_hm₁ : (m₀ : ℝ) + 2 ≤ env.F)
    (family : ∀ z, SeedEstimates.CuspPath.Family s₀.P s₀.o s₀.d (SeedEstimates.band s₀.ι s₀.p z))
    (_hr : s₀.mesh = SeedEstimates.tateMesh family) (_own : ↑s₀.o.2.1 ⊆ Set.range s₀.φ)
    (_first : ∀ a, gates.first a = (arc a).compiled p hε dir)
    (_second : ∀ a, gates.second a = (common a).compiled p hε dir),
      let lead : Blocks w P c₁ b₁ j₁ (AtOrder.sheetCount R frames levels pitch hpitch w₀) M₁ :=
        fun a => (arc a).compiled p hε dir
      let inner : Blocks w P c₁ b₁ j₁ (AtOrder.sheetCount R frames levels pitch hpitch w₀) M₁ :=
        fun a => (common a).compiled p hε dir
      let actual : ArcGates w P c₁ b₁ j₁
        (AtOrder.sheetCount R frames levels pitch hpitch w₀) M₁ q₁ A₁ :=
        { gates with first := lead, second := inner }
      let axes : CommonAxes (c := c₁) (actual.internal price) f.π.a (dep.delta.val * scale₀) :=
        BeltRows.issuedAxes p hε dir A₁ price gates.strike common uB ix anchor
    (∀ᵐ x₁ ∂axes.slots.outerLaw roof b₁, ∀ a₀ : P.Label,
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
    let G₀ := AtOrder.graph R frames levels pitch hpitch (ev a₀) hx w₀
    letI : NeZero G₀.w := inferInstanceAs (NeZero w₀)
    ∀ Z : BeltCloud v η (j₁ + 3) d b₁ G₀,
      ∀ᵐ z ∂(tags P.Label).prod (Flags.PhaseTests.law f.π.a),
        let obs := axes.slots.recover b₁ (x₁, z)
        let localTags := fun row : Rows =>
          (∀ y, H₀ * (1 + L₀) < row.S (row.ax y)) ∧
          ∃ ρ > (1 : ℝ),
            (∀ z ∈ ball (0 : row.Y → ℂ) ρ, ∀ t, H₀ * (1 + L₀) < row.S t →
              ‖scale row.depth row.S t z‖ ^ (row.depth t).val < exp (-H₀ * (1 + L₀))) ∧
            ∀ u : Towers →+* ℂ, R.onDiscs frames levels pitch hpitch disc H₀ L₀ u →
              ∀ w l, Z.tags u w l = ticketTags norm v η (j₁ + 3) b₁ sources h₀ disc
                x₁.1.1 row.depth row.S (row.ax true) (row.ax false) ρ (row.angles obs) u l
        localTags (arc z.1) → localTags (common z.1) →
        accepted (W := U₀) P.point.Z.points P.point.C.sample.s P.readings.shift z.1
          φ.toRingHom →
        (∃ (d' : R₁ ≃+* R₁) (j : N₁ ≃+* N₁) (e : Towers ≃+* Towers),
          (∀ t, j.toRingHom.comp (R.coverBase t) = R.coverBase t) ∧
          (∀ a, j (algebraMap R₁ N₁ a) = algebraMap R₁ N₁ (d' a)) ∧
          (∀ a, e (algebraMap N₁ Towers a) = algebraMap N₁ Towers (j a)) ∧
          (∀ v ∈ domain₀, ((ev z.1).ρ hx v).comp d'.toRingHom = (ev a₀).ρ hx v) ∧
          ∀ u : Towers →+* qbar, (xb u).comp j.toRingHom = xb (u.comp e.toRingHom) ∧
            R.SameReadings frames levels pitch hpitch u (u.comp e.toRingHom)) →
        (arc z.1).MovingAt x₁.1.1 ∧ (common z.1).MovingAt x₁.1.1 ∧
        (∃ (path : ℂ → Space f.π.a) (V : Set ℂ), IsOpen V ∧ Convex ℝ V ∧
          0 ∈ V ∧ 1 ∈ V ∧ DifferentiableOn ℂ path V ∧ Set.MapsTo path V domain₀ ∧
          path 1 ∈ (zone).C ∧ (arc z.1).Germ G₀ Z obs path) ∧
        ∀ y ∈ (zone).D, TraceRows.project (zone).B y =
          w.c.values P.point.Z.points P.point.C.sample.s P.readings.shift φ z.1 →
          let path := fun u => y + org.κ (axes.ray x₁ z.2 z.1 u)
          ∀ ρ > 1, DifferentiableOn ℂ path (ball 0 ρ) →
            Set.MapsTo path (ball 0 ρ) domain₀ → (common z.1).Germ G₀ Z obs path) →
    ∃ slots : Slots c₁ f.π.a,
      Covered (R := roof) (w := w) (gates.lead price) (gates.internal price) slots
        zone (dep.delta.val * scale₀) L₀ (TraceBounds.ofControl zone hC₃ hc
          (rowControl env.F (rowRate m₀ rate))).cost := by
  filter_upwards [R.priced_clouds frames levels pitch hpitch h₀ disc target₀ org cuts
    hg i₀ hT hi base₀
    hP hH hL hK hb (P.two w) hl hC hk' C₂₀ L₁ s₀] with b₁ cloud
  intro c₁ band N₀ plan y hy j₁ B₀ _ ι₁ _ v sources norm size ready η ma w₀ _ M d _
    R₀ m₁ m₂ hm hm' t₁ C₂ ζ r₁ fit F q hc₂ K₂ hz D₀ hw env q₁ M₁ A₁ ε hε dir
    gates price roof rate hrate Rows arc common Δ layout wind shift ord dep σ₀ uA uB ix anchor
    hs he hκ ink K' _ hk'' hU hL' hK₁ both C₃ c₀ hC₃ hc m₀ hm₀ hm₁ family hr own first second
    lead inner actual axes readings
  have ma₀ : 0 ≤ ma := by
    dsimp only [ma]
    rw [← LeafGates.factors_cast]
    exact mul_nonneg (Nat.cast_nonneg _)
      (zero_le_one.trans (movingRate_one hH hC (by positivity) L₁))
  let sheets := R.sheets frames levels pitch hpitch
  have comparisons := seed_graph_comparisons (c₁ := c₁) (L₀ := L₀) (b₁ := b₁) w C R frames levels
    pitch hpitch org cuts hg i₀ hT K' hk'' roof
  refine covered_issued_of_graphs (Cᵣ := Cᵣ) (L₀ := L₀) w C sheets org cuts hg hε dir gates
    price roof rate v η s₀ M d hm hm' fit F q hc₂ K₂ hz D₀ hw arc common uA uB ix anchor
    comparisons hU hL' hK₁ both hC₃ hc hm₀ hm₁ ((le_add_of_nonneg_left ma₀).trans hrate)
    family hr own first second ?_
  dsimp only
  have share := BeltRows.issued_shared p hε dir A₁ price gates.strike common uB ix anchor arc uA
  unfold GraphBeltInputs
  filter_upwards [readings] with x₁ read a₀ ha₀ φ hφ ev hev x₀ hx
  let : Algebra k ℂ := (x₁.1.1.comp (C a₀).ext.toQ).toAlgebra
  have hincl := (C a₀).arch_incl x₁.1.1 φ hφ
  have localCloud := cloud hincl ev a₀ hx w.c (Set.Subset.refl _) (hev a₀).2
    plan y hy j₁ v sources norm size ready w₀ d M hm hm' fit F q hc₂ K₂ hz D₀ hw
    p hε dir A₁ price gates.strike axes.slots x₁ (common a₀)
    (uB a₀).moving_data.1 (hs.trans_eq (uB a₀).moving_data.2.2.1.symm)
    ((uB a₀).moving_data.2.2.2.trans he)
    ((congrArg PNat.val (uB a₀).moving_data.2.1).trans hκ)
    ((ink _).trans_eq (uB a₀).scalar_depth.symm)
  refine localCloud.elim fun Z h => ?_
  refine ⟨Z, ma, env.F, h.1, h.2.1, hrate, h.2.2.1, h.2.2.2.1, ?_⟩
  have both := h.2.2.2.2
  filter_upwards [read a₀ ha₀ φ hφ ev hev hx Z] with z hz
  exact hz (both z.1 z.2 (arc z.1) (fun y => (share a₀ z.1 y).2.1))
    (both z.1 z.2 (common z.1) (fun y => (share a₀ z.1 y).2.2))

end SectionConjecture.LogBound.MarkedCentres
