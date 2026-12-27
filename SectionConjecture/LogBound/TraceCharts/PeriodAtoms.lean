import SectionConjecture.LogBound.TraceCharts.MovingAtoms
import SectionConjecture.LogBound.TraceCharts.SeedModes
import SectionConjecture.LogBound.TraceCharts.PeriodDiscs

/-!
# Moving atoms at physical period points

Trmean 217–250. Restrict the single family of discs to every graph
point above the period domain, retaining both the estimates and
analyticity. Insert the actual order of each programme mode after
the cutoff on the levels and routes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)
open PriceRows
open Schanuel.ThermalPrice Groups FourierGates Arith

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
local notation "Γ" b => GL (Ix × Ix) (ZMod (2 ^ b))
variable {H₀ L₀ : ℝ}

variable [DecidableEq J]

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

open AlgebraicGeometry CategoryTheory PeriodBoxes Trace TraceRows

section Single

variable {F : Type} [Field F] [Algebra F ℂ] {A₀ : AbVar F} {incl : F →+* k}
  (α : SFT.Cart (Sp.map incl) (model G).alg (model A₀).alg)
  {g : ℕ} (o : Origin A₀ g) {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut A₀)
  (hg : 0 < g) (i : ι₀)
  [Algebra k ℂ] (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ)
  {Λ' : Trace.Basis g} {S : Set (Space g)} (ev : Evaluation C Λ' S)
  {x₀ : Space g} (hx : x₀ ∈ S)
  (hT : α.hom ⁻¹ᵁ (cuts i).locus ≤ (principalEmb O C.P.d).opensRange)
  (c₀ : Coordinates A₀ (2 * g))
  (hdom : S ⊆ ((Cut.divisors o cuts hg).sections c₀).region.domain L₀)
  (hE : ∀ u ∈ S, ev.u u = chartValue O (pointAt hincl α o.lie u))
  (b : ((C.P.Cover B.ring) →+* ℂ) → ℂ → R.M.D.R →+* ℂ)

local notation "over" => overPeriod o cuts hg (periodProjection α C)
local notation "R₁" => Localization.Away C.P.d
local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd

variable {b₀ : ℕ} (h₀ : 1 ≤ b₀)

include hT hdom hE in
/-- The condition on analytic lifts in `GraphData.leafCover` holds
for the actual moving factors, on every open part of the domain. -/
theorem moving_atom_holo (hb : ∀ χ, over L₀ χ → R.coverDisc H₀ L₀ b χ)
    (x : R.MovingAtom paths frames levels b₀)
    {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (e : Λ → ℕ+) (W : Λ → ℝ) (iσ iκ : Λ) {ρ ρ₀ : ℝ}
    (hρ : 1 < ρ) (hlt : ρ < ρ₀)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ₀, ∀ j, H₀ * (1 + L₀) < W j →
      ‖scale e W j z‖ ^ (e j).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hκ : (e iκ).val = Nat.card (Γ (levels x.i)))
    (τ : qbar →+* ℂ) (ω : Circle) (θ : Λ → Circle)
    (U₀ : Set (Space g)) (hU : IsOpen U₀) (hu : U₀ ⊆ S)
    (u : Space g → Towers →+* ℂ)
    (he : ∀ z ∈ U₀, (∀ f, u z (algebraMap R₁ Towers f) = ev.ρ hx z f) ∧
      ∀ f, AnalyticAt ℂ (fun z => u z f) z)
    {N₀ d₀ : ℕ} (a : Fin N₀) (r : Fin d₀) :
    Holo U₀ fun z => (x.value h₀ (b ∘ xb) τ ω e W iσ iκ ρ θ (u z) a r).val := by
  refine x.holo h₀ (b ∘ xb) τ ω e W iσ iκ ρ θ u hU (fun z hz => (he z hz).2)
    ?_ hρ hlt hr hσ hs hk hκ a r
  intro z hz
  exact R.discAt_period α o cuts hg i allPaths allFrames allLevels Prod.snd hincl ev hx hT c₀
    hdom hE b hb (hu hz) _ (he z hz).1

end Single

section Uniform

variable {F : Type} [Field F] [Algebra F ℂ] {A₀ : AbVar F} {incl : F →+* k}
  (α : SFT.Cart (Sp.map incl) (model G).alg (model A₀).alg)
  {g : ℕ} (o : Origin A₀ g) {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut A₀)
  (hg : 0 < g) (i : ι₀)
  (hT : α.hom ⁻¹ᵁ (cuts i).locus ≤ (principalEmb O C.P.d).opensRange)
  (b : ((C.P.Cover B.ring) →+* ℂ) → ℂ → R.M.D.R →+* ℂ)

local notation "over" => overPeriod o cuts hg (periodProjection α C)
local notation "R₁" => Localization.Away C.P.d
local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd

variable {b₀ : ℕ} (h₀ : 1 ≤ b₀) [Finite Λ₀] (hi : ∀ i, b₀ ≤ levels i) (v : R.M.D.R →+* qbar)

include hT hi v in
/-- One cutoff suffices for all physical programme modes, all graph
points in the period domain and all the indicated moving atoms. It is
chosen before the period evaluation: uniformly over every complex
embedding of `k` over the ground embedding, every evaluation over the
same translated cover and every system of period coordinates (doubt 4a
of #3672). -/
theorem moving_modes {P₀ : ℝ → (R.M.D.R →+* ℂ) → Prop} (hP : Growth P₀)
    (hH : 1 ≤ H₀) (hL : 0 ≤ L₀) {K₀ : ℝ} (hK : H₀ * (1 + L₀) < K₀)
    (hb : ∀ χ, over L₀ χ → R.coverDisc H₀ L₀ b χ ∧
      ∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) → P₀ L₀ (b χ s))
    {κ : ℕ} {C₀ : ℝ} (hk : 2 ≤ (κ : ℝ)) (hl : L₀ ≤ κ) (hC : 0 ≤ C₀) (hk' : K₀ ≤ C₀ * κ)
    (C₁ L₁ : ℕ) :
    ∀ᶠ b₁ in atTop,
    ∀ [Algebra k ℂ] (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ)
      {Λ' : Trace.Basis g} {S : Set (Space g)} (ev : Evaluation C Λ' S)
      {x₀ : Space g} (hx : x₀ ∈ S) (c₀ : Coordinates A₀ (2 * g)),
      S ⊆ ((Cut.divisors o cuts hg).sections c₀).region.domain L₀ →
      (∀ u ∈ S, ev.u u = chartValue O (pointAt hincl α o.lie u)) →
    ∀ {v : RowLaws.Parameters} {band : Scales.Band} {N : ℕ}
      (P : ProgramModes v band N κ) (y : band.ProgramMode N) (hy : P.orders.start ≤ b₁) (j : ℕ),
    let D := (2 : ℕ) ^ (P.cutoffs y hy j).moving
    ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (e : Λ → ℕ+) (W : Λ → ℝ) (iσ iκ : Λ) (ρ : ℝ), 1 < ρ →
      (∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ j, H₀ * (1 + L₀) < W j →
        ‖scale e W j z‖ ^ (e j).val < exp (-H₀ * (1 + L₀))) →
      e iσ = 1 → H₀ * (1 + L₀) < W iσ → W iκ = K₀ →
      ∀ z ∈ S, ∀ u : Towers →+* ℂ, (∀ f, u (algebraMap R₁ Towers f) = ev.ρ hx z f) →
      ∀ x : R.MovingAtom paths frames levels b₀,
      (e iκ).val = Nat.card (Γ (levels x.i)) → x.l ≤ L₁ →
      x.d = D → ∀ c ≤ C₁, x.m = c * D →
      ∀ (τ : qbar →+* ℂ) (ω : Circle) (θ : Λ → Circle)
        {N₀ d₀ : ℕ} (a : Fin N₀) (r : Fin d₀),
      let V := x.value h₀ (b ∘ xb) τ ω e W iσ iκ ρ θ u a r
      let R := exp (movingRate H₀ C₀ (C₁ + 1) L₁ * (units hk b₁ j).R / (units hk b₁ j).lam)
      Op V.val R ∧ Op V⁻¹.val R := by
  filter_upwards [R.moving_atoms paths frames levels h₀ hi v hP hH hL hK hk hl hC hk'
    (show 0 ≤ (C₁ : ℝ) + 1 by positivity) L₁] with b₁ h
  intro _ hincl Λ' S ev x₀ hx c₀ hdom hE v' band N P y hy j D Λ _ _ e W iσ iκ ρ hρ hr hσ hs he
    z hz u hu x hκ hx₁ hd c hc hm τ ω θ N₀ d₀ a r
  obtain ⟨ho, hG, hp⟩ := mode_orders P y hy j C₁ L₁ 0
  obtain ⟨hd₀, hq⟩ := hb _ (overPeriod_of_evaluation α C o cuts hg i hincl ev hx hz
    (hE z hz) c₀ (hdom hz) hT _ (R.coverReading_over allPaths allFrames allLevels Prod.snd u hu))
  refine h j ho hG e W iσ iκ ρ hρ hr hσ hs he u (b ∘ xb) hd₀ hq x hκ hx₁ ?_ τ ω θ a r
  rw [hd, hm]
  exact (hp c hc).1

end Uniform

end BlockModel
end SectionConjecture.LogBound.TraceCharts
