import SectionConjecture.LogBound.PriceChange.BeltForms
import SectionConjecture.LogBound.TraceCharts.SheetCover
import SectionConjecture.LogBound.TraceCharts.ShotBounds

/-!
# The collected moving cloud over the physical period domain

Trmean 217–250 and 316–323. The outer observation fixes the reference
slot readings. Each window uses all rotations on the actual page.
The same joint lift and inner rotation give the tag of a second row
whenever its two moving slots agree with the reference.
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
open SeedEstimates.ArchSlice (Moving BeltCloud)
open scoped Grid Alphabet

local instance physicalCloudSky : InterpolationSystem := recovery.sky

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
/-- Choose the day cutoff before the compatible embedding, evaluation,
programme, replica and realised wires. In `BeltInputs`, use `ev a₀` and
the compiled common row at `a₀`. The returned disc and tag statements
are retained for both subsequent local comparisons. -/
theorem physical_clouds {P₀ : ℝ → (R.M.D.R →+* ℂ) → Prop} (hP : Growth P₀)
    (hH : 1 ≤ H₀) (hL : 0 ≤ L₀) {K₀ : ℝ} (hK : H₀ * (1 + L₀) < K₀)
    (hb : ∀ χ, over L₀ χ → R.coverDisc H₀ L₀ b χ ∧
      ∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) → P₀ L₀ (b χ s))
    {κ : ℕ} {C₀ : ℝ} (hk : 2 ≤ (κ : ℝ)) (hl : L₀ ≤ κ) (hC : 0 ≤ C₀)
    (hk' : K₀ ≤ C₀ * κ) (C₁ L₁ : ℕ) :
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
      {J₀ ε : ℝ} (v : Moving ι₀ κ J₀ ε)
      (f : ∀ t, R.BeltSource paths frames levels b₀ (SeedEstimates.band ι₀ v.p t)),
      (∀ t, (f t).l ≤ L₁ ∧ (f t).jets ≤ C₁) → Ready κ v.m v.p →
    ∀ (w₀ : ℕ) (d : ℕ → ℕ) [∀ i, NeZero (d i)] {strike : ℝ}
      (m : MarkedRows hk r j (count₀ w₀) ((units hk r j).R * strike)
        (params.ordinary + params.privateDim))
      (ax : Bool ↪ m.L) (slots : Slots params g) (x : slots.Outer r),
      m.e (ax true) = 1 → H₀ * (1 + L₀) < m.S (ax true) → m.S (ax false) = K₀ →
      (∀ t, (m.e (ax false)).val = Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels (f t).i)))) →
      let η := Flags.Amplitude.dyadic y.val.val.2.2
      let G₀ := R.sheetGraph allPaths allFrames allLevels Prod.snd (ev a₀) hx w₀
      let θ := (InternalSheets.palette m (slots.recover r (x, a₀, 0))).2
      let ma := DiagramBounds.size v.budget.invoice.recipe.pile * movingRate H₀ C₀ (C₁ + 1) L₁
      ∃ (ρ : ℝ) (Z : BeltCloud v η (j + 3) d r G₀), 1 < ρ ∧
        (∀ z ∈ ball (0 : m.L → ℂ) ρ, ∀ t, H₀ * (1 + L₀) < m.S t →
          ‖scale m.e m.S t z‖ ^ (m.e t).val < exp (-H₀ * (1 + L₀))) ∧
        (∀ u w l, Z.tags u w l = beltTags v η (j + 3) r f h₀ (b ∘ xb) x.1.1
          m.e m.S (ax true) (ax false) ρ θ u l) ∧
        0 ≤ ma ∧ Z.A₀ ^ factors v.prep.pile ≤ exp (ma * (units hk r j).R / (units hk r j).lam) ∧
        ∀ z ∈ S, ∀ u : Towers →+* ℂ, (∀ r, u (algebraMap R₁ Towers r) = (ev a₀).ρ hx z r) →
          R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ (b ∘ xb) u := by
  filter_upwards [R.beltTags_bounds paths frames levels h₀ hi base hP hH hL hK hk hl hC hk'
    C₁ L₁] with r h
  intro _ hincl Λ' S I₀ ev a₀ x₀ hx c₀ hdom hE params band N₀ plan y hy j B₀ _ ι₀ _ J₀ ε
    v f size ready w₀ d _ strike m ax slots x hσ hs he hκ η G₀ θ ma
  obtain ⟨ρ₀, hρ₀, hr⟩ := SampleDisc.radius m.e m.S H₀ L₀
  obtain ⟨ρ, hρ, hlt⟩ := exists_between hρ₀
  have small (z : m.L → ℂ) (hz : z ∈ ball 0 ρ) := hr z (ball_subset_ball hlt.le hz)
  have disc (z : Space g) (hz : z ∈ S) (u : Towers →+* ℂ)
      (hu : ∀ r, u (algebraMap R₁ Towers r) = (ev a₀).ρ hx z r) :=
    R.discAt_period α o cuts hg i allPaths allFrames allLevels Prod.snd hincl (ev a₀) hx hT c₀
      hdom hE b (fun χ hχ => (hb χ hχ).1) hz u hu
  have paid := beltPage_invoice v ready hH hC C₁ L₁ hk r j
  have hma : 0 ≤ ma := by
    dsimp only [ma]
    rw [← factors_cast]
    exact mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (movingRate_one hH hC
      (by positivity) L₁))
  let A₁ := exp (movingRate H₀ C₀ (C₁ + 1) L₁ * (units hk r j).R / (units hk r j).lam)
  let T₁ := beltTags (N₀ := w₀ * d r) v η (j + 3) r f h₀ (b ∘ xb) x.1.1
    m.e m.S (ax true) (ax false) ρ θ
  refine ⟨ρ, {
    tags := fun u _ l => T₁ u l
    holo := ?_
    A₀ := A₁
    one := paid.1
    bounds := ?_
  }, hρ, small, fun _ _ _ => rfl, hma, paid.2, disc⟩
  · intro V₀ hV hsub U₁ hu _ l t
    exact beltTags_holo (I₀ := Fin g) (iσ := ax true) (iκ := ax false)
      v η (j + 3) r f h₀ (b ∘ xb) x.1.1 θ U₁ hV
      (fun z hz => (hu z hz).2) (fun z hz => disc z (hsub hz) (U₁ z) (hu z hz).1)
      hρ hlt hr hσ hs (hK.trans_eq he.symm) hκ l t
  · intro z hz u hu _ l t
    have hp := (hb _ (overPeriod_of_evaluation α C o cuts hg i hincl (ev a₀) hx hz (hE z hz)
      c₀ (hdom hz) hT _ (R.coverReading_over allPaths allFrames allLevels Prod.snd u hu))).2
    exact h plan y hy j (η := η) le_rfl v f size m.e m.S (ax true) (ax false) ρ hρ small
      hσ hs he hκ u (b ∘ xb) (disc z hz u hu) hp x.1.1 θ l t

end Uniform

section Shared

variable {R paths frames levels}
  {κ J₀ ε η : ℝ} {hk : 2 ≤ κ} {r j w₀ : ℕ} {d : ℕ → ℕ} [∀ i, NeZero (d i)]
  {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ t, Finite (ι₀ t)]
  (v : Moving ι₀ κ J₀ ε)
  (f : ∀ t, R.BeltSource paths frames levels b₀ (SeedEstimates.band ι₀ v.p t))
  {Λ' : Trace.Basis g} {S : Set (Space g)} {ev : Evaluation C Λ' S} {x₀ : Space g} {hx : x₀ ∈ S}
  {params : RowLaws.Parameters} {strike : ℝ}
  (m m' : MarkedRows hk r j (R.sheetCount paths frames levels w₀) ((units hk r j).R * strike)
    (params.ordinary + params.privateDim))
  (ax : Bool ↪ m.L) (ax' : Bool ↪ m'.L) {slots : Slots params g} (x : slots.Outer r)
  {I₀ : Type} (a₀ a₁ : I₀) (t' : UnitAddTorus (Fin g))

local notation "graph₁" => R.sheetGraph allPaths allFrames allLevels Prod.snd ev hx w₀
local notation "obs₀" => slots.recover r (x, a₀, (0 : UnitAddTorus (Fin g)))
local notation "obs₁" => slots.recover r (x, a₁, t')

omit [∀ i, NeZero (d i)] in
set_option maxHeartbeats 400000 in
/-- Compare the reference tag with the actual rotated tag on the other
alphabet at this lift, window and Fourier index. Use on each of the arc
and common germs before identifying the tag with the wire evaluation. -/
theorem physical_tag_shared {ρ ρ' : ℝ} (Z : BeltCloud v η (j + 3) d r graph₁)
    (hZ : ∀ u w l, Z.tags u w l = beltTags v η (j + 3) r f h₀ (b ∘ xb) x.1.1
      m.e m.S (ax true) (ax false) ρ (InternalSheets.palette m obs₀).2 u l)
    (share : ∀ y, SharedSlot slots m m' (ax y) (ax' y))
    (hρ : 1 < ρ)
    (hr : ∀ z ∈ ball (0 : m.L → ℂ) ρ, ∀ t, H₀ * (1 + L₀) < m.S t →
      ‖scale m.e m.S t z‖ ^ (m.e t).val < exp (-H₀ * (1 + L₀)))
    (hσ : m.e (ax true) = 1) (hs : H₀ * (1 + L₀) < m.S (ax true))
    (hk' : H₀ * (1 + L₀) < m.S (ax false))
    (hκ : ∀ t, (m.e (ax false)).val = Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels (f t).i))))
    (hρ' : 1 < ρ')
    (hr' : ∀ z ∈ ball (0 : m'.L → ℂ) ρ', ∀ t, H₀ * (1 + L₀) < m'.S t →
      ‖scale m'.e m'.S t z‖ ^ (m'.e t).val < exp (-H₀ * (1 + L₀)))
    (u : Towers →+* ℂ)
    (hu : R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ (b ∘ xb) u)
    (w : Fin w₀) (l : Fin (w₀ * d r)) :
    Z.tags u w l = beltTags v η (j + 3) r f h₀ (b ∘ xb) x.1.1
      m'.e m'.S (ax' true) (ax' false) ρ' (InternalSheets.palette m' obs₁).2 u l := by
  have h₁ := (share true).tint_eq x a₀ a₁ 0 t'
  have h₂ := (share false).tint_eq x a₀ a₁ 0 t'
  obtain ⟨-, -, -, -, he, hw⟩ := share true
  obtain ⟨-, -, -, -, he', hw'⟩ := share false
  exact (hZ u w l).trans (beltTags_shared v η (j + 3) r f h₀ (b ∘ xb) x.1.1
    (InternalSheets.palette m obs₀).2 (InternalSheets.palette m' obs₁).2 u hu
    hρ hr hσ hs hk' hρ' hr' he he' hw hw' hκ
    (ax.injective.ne (by decide)) (ax'.injective.ne (by decide)) h₁ h₂ l)

end Shared

end BlockModel
end SectionConjecture.LogBound.TraceCharts
