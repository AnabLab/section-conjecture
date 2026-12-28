import SectionConjecture.LogBound.TraceCharts.SeedBounds
import SectionConjecture.LogBound.TraceCharts.TicketTags
import SectionConjecture.LogBound.TraceCharts.SheetCover
import SectionConjecture.LogBound.PriceChange.ScalarBelt

/-!
# The two tag comparisons on the graph of the seed lines

Trmean 217–250 and 316–323. Use a single joint graph and one cloud
cutoff at the prescribed order. The physical page is charged before
the choice of outer embedding and of the two observed rows.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

open PriceRows
open Groups Arith
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice LeafGates
open Schanuel.Window Schanuel.Pairing Pivot FullRows
open Presentation Circuit CAT Window HodgeBounds.FourierGates
open BoundaryCosts LeafTemplates LeafPlacement
open CostedLists OperandSheets OperandLetters PriceChange SeedEstimates.ArchSlice
open scoped Grid Alphabet

local instance seedCloudSky : InterpolationSystem := recovery.sky

open AlgebraicGeometry CategoryTheory PeriodBoxes Trace TraceRows
open SignedSamples OAI.Analysis.Harmonic
open scoped OAI.Analysis.Harmonic
attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

namespace SeedLines

variable {Seed : Type} {J I H : Seed → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (frames : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype Seed] (levels : Seed → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (frames i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

variable [DecidableEq Seed] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

local notation "Towers" => AtOrder.joint a frames levels e₀ he₀
local notation "N₁" => C.P.Cover B.ring


variable [FiniteDimensional K L] {H₀ L₀ : ℝ} {g b₀ : ℕ} (h₀ : 1 ≤ b₀) (b : a.Discs)
local notation "R₁" => Localization.Away C.P.d
local notation "xb" => AtOrder.base a frames levels e₀ he₀
local notation "count₀" w => AtOrder.sheetCount a frames levels e₀ he₀ w

variable {F : Type} [Field F] [Algebra F ℂ] {A₀ : AbVar F} {incl : F →+* k}
  (α : SFT.Cart (Sp.map incl) (model G).alg (model A₀).alg)
  (o : Origin A₀ g) {ι₁ : Type} [Fintype ι₁] (cuts : ι₁ → Cut A₀)
  (hg : 0 < g) (i : ι₁)
  (hT : α.hom ⁻¹ᵁ (cuts i).locus ≤ (principalEmb O C.P.d).opensRange)
  (hi : ∀ i, b₀ ≤ levels i) (base : ∀ t, (a.line t).M.D.R →+* qbar)

local notation "over" => overPeriod o cuts hg (periodProjection α C)

/-- One day works for every embedding, replica, and physical program.
The reference and both other rows use the same point of the graph. -/
def CloudEstimate {κ : ℕ} (hk : 2 ≤ (κ : ℝ)) (C₀ K₀ : ℝ) (C₁ L₁ : ℕ)
    {J₀ ε' η' : ℝ} (s₀ : SeedEstimates.Program κ η' J₀ ε') (r : ℕ) : Prop :=
    ∀ [Algebra k ℂ] (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ)
      {Λ' : Trace.Basis g} {S : Set (Space g)} {I₀ : Type}
      (ev : I₀ → Evaluation C Λ' S) (a₀ : I₀)
      {x₀ : Space g} (hx : x₀ ∈ S) (c₀ : Coordinates A₀ (2 * g)),
      S ⊆ ((Cut.divisors o cuts hg).sections c₀).region.domain L₀ →
      (∀ z ∈ S, (ev a₀).u z = chartValue O (pointAt hincl α o.lie z)) →
    ∀ {params : RowLaws.Parameters} {band : Scales.Band} {N₀ : ℕ}
      (plan : ProgramModes params band N₀ κ) (y : band.ProgramMode N₀)
      (_hy : plan.orders.start ≤ r) (j : ℕ)
      {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ t, Finite (ι₀ t)]
      (v : Moving ι₀ κ J₀ ε')
      (f : ∀ t, a.BeltSource frames levels b₀ (SeedEstimates.band ι₀ v.p t))
      (δ : a.TicketShift frames levels e₀ he₀),
      (∀ t, (f t).l ≤ L₁ ∧ (f t).jets ≤ C₁) → Ready κ v.m v.p →
    let η := Flags.Amplitude.dyadic y.val.val.2.2
    ∀ (w₀ : ℕ) [NeZero w₀] (d : ℕ → ℕ) [∀ i, NeZero (d i)] (M : Reg ℕ)
      {R₀ : Type} {m m' : Menu} (hm : v.prep.meal.menu = m) (hm' : s₀.prep.meal.menu = m')
      {t C₂ ζ : ℝ} {r₀ : R₀ → List ℝ}
      (fit : Fits (Sum.elim (pairSites (κ : ℝ) m m') r₀) t)
      (F₁ : SignalTerms.Tree R₀) (q₁ : ℕ) (hc : 0 < C₂) (K₂ : ℝ) (hz : 0 < ζ)
      (D₀ : DigitLayout (v.page η (j + 3)) M (scalarPage s₀ (j + 3))
        (pairSites (κ : ℝ) m m') r₀)
      (hw : ((v.page η (j + 3)).prod (M.prod (scalarPage s₀ (j + 3)))).Dyadic)
      {env : Envelope} {cap ε strike : ℝ} (p₀ : ℕ) [Fact p₀.Prime] (hε : 0 < ε)
      (dir : Bool) (norm weight : ℝ) (hq : |strike| ≤ cap)
      (slots : Slots params g) (x : slots.Outer r),
    let Rows := BeltRows v η s₀ (j + 3) M w₀ d hm hm' fit F₁ q₁ hc K₂ hz
      D₀ hw r params (count₀ w₀) hk j cap ε env
    ∀ ref : Rows,
      ref.depth (ref.ax true) = 1 → H₀ * (1 + L₀) < ref.S (ref.ax true) →
      ref.S (ref.ax false) = K₀ →
      (ref.depth (ref.ax false)).val = e₀.val →
      s₀.P.w.s (Emb.ofCompleted none x.1.1) ≤ ref.S (ref.ξ false) →
      let G₀ := AtOrder.graph a frames levels e₀ he₀ (ev a₀) hx w₀
      let ma := DiagramBounds.size v.budget.invoice.recipe.pile * movingRate H₀ C₀ (C₁ + 1) L₁
      ∃ Z : BeltCloud v η (j + 3) d r G₀, ref.ScalarAt x.1.1 ∧ 0 ≤ ma + env.F ∧
        Z.A₀ ^ factors v.prep.pile ≤ exp (ma * (units hk r j).R / (units hk r j).lam) ∧
        ref.scalarBound x.1.1 ≤ exp (env.F * (units hk r j).R / (units hk r j).lam) ∧
        ∀ (a₁ : I₀) (t' : UnitAddTorus (Fin g)) (row : Rows),
        (∀ y, SharedSlot slots ((ref.compiled p₀ hε dir).marked norm weight hq)
          ((row.compiled p₀ hε dir).marked norm weight hq) (ref.ax y) (row.ax y)) →
        (∀ y, H₀ * (1 + L₀) < row.S (row.ax y)) ∧
        ∃ ρ > (1 : ℝ),
          (∀ z ∈ ball (0 : row.Y → ℂ) ρ, ∀ t, H₀ * (1 + L₀) < row.S t →
            ‖scale row.depth row.S t z‖ ^ (row.depth t).val < exp (-H₀ * (1 + L₀))) ∧
          ∀ u : Towers →+* ℂ, a.onDiscs frames levels e₀ he₀ b H₀ L₀ u →
            ∀ w l, Z.tags u w l = ticketTags δ v η (j + 3) r f h₀ b x.1.1 row.depth row.S
              (row.ax true) (row.ax false) ρ (row.angles (slots.recover r (x, a₁, t'))) u l

include hT hi base in
set_option maxHeartbeats 400000 in
/-- Combine the per-line growth hypotheses before choosing either
of the physical orderings. The scalar budget is the common envelope. -/
theorem priced_clouds {P₀ : ∀ t, ℝ → ((a.line t).M.D.R →+* ℂ) → Prop}
    (hP : ∀ t, Growth (P₀ t))
    (hH : 1 ≤ H₀) (hL : 0 ≤ L₀) {K₀ : ℝ} (hK : H₀ * (1 + L₀) < K₀)
    (hb : ∀ χ, over L₀ χ → ∀ t, (a.line t).seedDiscAt H₀ L₀ χ (b t χ) ∧
      ∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) → P₀ t L₀ (b t χ s))
    {κ : ℕ} {C₀ : ℝ} (hk : 2 ≤ (κ : ℝ)) (hl : L₀ ≤ κ) (hC : 0 ≤ C₀)
    (hk' : K₀ ≤ C₀ * κ) (C₁ L₁ : ℕ)
    {J₀ ε' η' : ℝ} (s₀ : SeedEstimates.Program κ η' J₀ ε') :
    ∀ᶠ r in atTop, a.CloudEstimate (H₀ := H₀) (L₀ := L₀) frames levels e₀ he₀ h₀ b
      α o cuts hg hk C₀ K₀ C₁ L₁ s₀ r := by
  filter_upwards [a.beltTags_bounds frames levels e₀ he₀ h₀ hi base hP hH hL hK
    hk hl hC hk' C₁ L₁, BeltRows.eventually_scalar s₀ hk] with r h paid
  unfold CloudEstimate
  intro _ hincl Λ' S I₀ ev a₀ x₀ hx c₀ hdom hE params band N₀ plan y hy j B₀ _ ι₀ _ v f δ
    size ready η w₀ _ d _ M R₀ m m' hm hm' t C₂ ζ r₀ fit F₁ q₁ hc K₂ hz D₀ hw env cap ε
    strike p₀ _ hε dir norm weight hq slots x Rows ref hσ hs he hκ ink G₀ ma
  have scalar := paid v η (j + 3) M w₀ d hm hm' fit F₁ q₁ hc K₂ hz D₀ hw ref x.1.1
  have cells (z : Space g) (hz : z ∈ S) (u : Towers →+* ℂ)
      (hu : ∀ r, u (algebraMap R₁ Towers r) = (ev a₀).ρ hx z r) :=
    hb (xb u) (overPeriod_of_evaluation α C o cuts hg i hincl (ev a₀) hx hz (hE z hz)
      c₀ (hdom hz) hT (xb u) (fun r => by
        change u (algebraMap N₁ Towers _) = _
        rw [← IsScalarTower.algebraMap_apply]
        exact hu r))
  have disc (z : Space g) (hz : z ∈ S) (u : Towers →+* ℂ)
      (hu : ∀ r, u (algebraMap R₁ Towers r) = (ev a₀).ρ hx z r) :
      a.onDiscs frames levels e₀ he₀ b H₀ L₀ u := fun t => (cells z hz u hu t).1
  obtain ⟨ρ₀, hρ₀, hr⟩ := SampleDisc.radius ref.depth ref.S H₀ L₀
  obtain ⟨ρ, hρ, hlt⟩ := exists_between hρ₀
  have small (z : ref.Y → ℂ) (hz : z ∈ ball 0 ρ) := hr z (ball_subset_ball hlt.le hz)
  let θ := ref.angles (slots.recover r (x, a₀, 0))
  have inv := beltPage_invoice v ready hH hC C₁ L₁ hk r j
  have hma : 0 ≤ ma := by
    dsimp only [ma]
    rw [← factors_cast]
    exact mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (movingRate_one hH hC
      (by positivity) L₁))
  let A₁ := exp (movingRate H₀ C₀ (C₁ + 1) L₁ * (units hk r j).R / (units hk r j).lam)
  let T₁ := ticketTags (N₀ := w₀ * d r) δ v η (j + 3) r f h₀ b x.1.1
    ref.depth ref.S (ref.ax true) (ref.ax false) ρ θ
  refine ⟨{
    tags := fun u _ l => T₁ u l
    holo := ?_
    A₀ := A₁
    one := inv.1
    bounds := ?_
  }, ref.scalarAt_of_ink x.1.1 ink, add_nonneg hma (zero_le_one.trans env.one),
    inv.2, scalar, ?_⟩
  · intro V₀ hV hsub U₁ hu _ l t
    exact (ticketTags_holo (I₀ := Fin g) (iσ := ref.ax true) (iκ := ref.ax false)
      δ v η (j + 3) r f h₀ b x.1.1 θ U₁ hV
      (fun z hz => (hu z hz).2) (fun z hz => disc z (hsub hz) (U₁ z) (hu z hz).1)
      hρ hlt hr hσ hs (hK.trans_eq he.symm) hκ l t).1
  · intro z hz u hu _ l t
    exact h plan y hy j (η := η) le_rfl v (fun t => (f t).translate (δ.read u))
      size ref.depth ref.S
      (ref.ax true) (ref.ax false) ρ hρ small hσ hs he hκ u b
      (disc z hz u hu) (fun s => (cells z hz u hu s).2) x.1.1 θ l t
  intro a₁ t' row share
  have axes : ∀ y, H₀ * (1 + L₀) < ref.S (ref.ax y) := by
    rintro (_ | _)
    · exact hK.trans_eq he.symm
    · exact hs
  obtain ⟨ρ', hρ', hr'⟩ := SampleDisc.radius row.depth row.S H₀ L₀
  refine ⟨fun y => (axes y).trans_eq (share y).2.2.2.2.2, ρ', hρ', hr', ?_⟩
  intro u hu w l
  have h₁ := (share true).tint_eq x a₀ a₁ 0 t'
  have h₂ := (share false).tint_eq x a₀ a₁ 0 t'
  obtain ⟨-, -, -, -, he₁, hw₁⟩ := share true
  obtain ⟨-, -, -, -, he₂, hw₂⟩ := share false
  exact ticketTags_shared δ v η (j + 3) r f h₀ b x.1.1 θ
    (row.angles (slots.recover r (x, a₁, t'))) u hu hρ small hσ hs (axes false)
    hρ' hr' he₁ he₂ hw₁ hw₂ hκ (ref.ax.injective.ne (by decide))
    (row.ax.injective.ne (by decide)) h₁ h₂ l

end SeedLines
end SectionConjecture.LogBound.TraceCharts
