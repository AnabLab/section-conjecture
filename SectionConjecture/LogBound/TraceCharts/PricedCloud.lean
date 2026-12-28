import SectionConjecture.LogBound.TraceCharts.GermShots
import SectionConjecture.LogBound.PriceChange.ScalarBelt

/-!
# Uniform bounds and both rotations at one H observation

Trmean 190–268 and 316–323. The day cutoff precedes the reference
label, embedding and replica. A registered reference list supplies
the scalar bound. The tags live on its physical period cover, and
remain valid for every ordered list sharing the two moving slots.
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

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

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

local instance pricedCloudSky : InterpolationSystem := recovery.sky

open AlgebraicGeometry CategoryTheory PeriodBoxes Trace TraceRows
open SignedSamples OAI.Analysis.Harmonic
open scoped OAI.Analysis.Harmonic
attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

local notation "N₁" => C.P.Cover B.ring
variable {H₀ L₀ : ℝ} [DecidableEq J]
local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

variable [Fintype Λ₀] [Fintype J] [FiniteDimensional K L]
  {g b₀ : ℕ} (h₀ : 1 ≤ b₀)
  (b : (C.P.Cover B.ring →+* ℂ) → ℂ → R.M.D.R →+* ℂ)

local notation "R₁" => Localization.Away C.P.d
local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd
local notation "count₀" w => R.sheetCount paths frames levels w

section Uniform

variable {F : Type} [Field F] [Algebra F ℂ] {A₀ : AbVar F} {incl : F →+* k}
  (α : SFT.Cart (Sp.map incl) (model G).alg (model A₀).alg)
  (o : Origin A₀ g) {ι₁ : Type} [Fintype ι₁] (cuts : ι₁ → Cut A₀)
  (hg : 0 < g) (i : ι₁)
  (hT : α.hom ⁻¹ᵁ (cuts i).locus ≤ (principalEmb O C.P.d).opensRange)
  (hi : ∀ i, b₀ ≤ levels i) (base : R.M.D.R →+* qbar)

local notation "over" => overPeriod o cuts hg (periodProjection α C)

include hT hi base in
set_option maxHeartbeats 400000 in
/-- The scalar allowance is the envelope constant. Both ordered lists
use the same moving bound and the same complex tags at every lift. -/
theorem priced_clouds {P₀ : ℝ → (R.M.D.R →+* ℂ) → Prop} (hP : Growth P₀)
    (hH : 1 ≤ H₀) (hL : 0 ≤ L₀) {K₀ : ℝ} (hK : H₀ * (1 + L₀) < K₀)
    (hb : ∀ χ, over L₀ χ → R.coverDisc H₀ L₀ b χ ∧
      ∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) → P₀ L₀ (b χ s))
    {κ : ℕ} {C₀ : ℝ} (hk : 2 ≤ (κ : ℝ)) (hl : L₀ ≤ κ) (hC : 0 ≤ C₀)
    (hk' : K₀ ≤ C₀ * κ) (C₁ L₁ : ℕ)
    {J₀ ε' η' : ℝ} (s₀ : SeedEstimates.Program κ η' J₀ ε') :
    ∀ᶠ r in atTop,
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
      (f : ∀ t, R.BeltSource paths frames levels b₀ (SeedEstimates.band ι₀ v.p t)),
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
      (∀ t, (ref.depth (ref.ax false)).val = Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels (f t).i)))) →
      s₀.P.w.s (Emb.ofCompleted none x.1.1) ≤ ref.S (ref.ξ false) →
      let G₀ := R.sheetGraph allPaths allFrames allLevels Prod.snd (ev a₀) hx w₀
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
          ∀ u : Towers →+* ℂ, R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ (b ∘ xb) u →
            ∀ w l, Z.tags u w l = beltTags v η (j + 3) r f h₀ (b ∘ xb) x.1.1 row.depth row.S
              (row.ax true) (row.ax false) ρ (row.angles (slots.recover r (x, a₁, t'))) u l := by
  filter_upwards [R.physical_clouds paths frames levels h₀ b α o cuts hg i hT hi base
    hP hH hL hK hb hk hl hC hk' C₁ L₁, BeltRows.eventually_scalar s₀ hk] with r cloud paid
  intro _ hincl Λ' S I₀ ev a₀ x₀ hx c₀ hdom hE params band N₀ plan y hy j B₀ _ ι₀ _ v f
    size ready η w₀ _ d _ M R₀ m m' hm hm' t C₂ ζ r₀ fit F₁ q₁ hc K₂ hz D₀ hw env cap ε
    strike p₀ _ hε dir norm weight hq slots x Rows ref hσ hs he hκ ink G₀ ma
  let m₀ := (ref.compiled p₀ hε dir).marked norm weight hq
  have scalar := paid v η (j + 3) M w₀ d hm hm' fit F₁ q₁ hc K₂ hz D₀ hw ref x.1.1
  refine (cloud hincl ev a₀ hx c₀ hdom hE plan y hy j v f size ready w₀ d (strike := strike)
    m₀ ref.ax slots x hσ hs he hκ).elim fun ρ h => h.elim fun Z hz' => ?_
  have axes : ∀ a, H₀ * (1 + L₀) < ref.S (ref.ax a) := by
    rintro (_ | _)
    · exact hK.trans_eq he.symm
    · exact hs
  refine ⟨Z, ref.scalarAt_of_ink x.1.1 ink, add_nonneg hz'.2.2.2.1 (zero_le_one.trans env.one),
    hz'.2.2.2.2.1, scalar, fun a₁ t' row share => ?_⟩
  exact compiled_shot_tags (ev := ev a₀) (hx := hx) (slots := slots) h₀ f b row Z x a₀ a₁ t'
    p₀ hε dir norm weight hq m₀ ref.ax hz'.2.2.1 share hz'.1 hz'.2.1 hσ axes hκ

end Uniform
end BlockModel
end SectionConjecture.LogBound.TraceCharts
