import SectionConjecture.LogBound.TraceCharts.MovingAtom

/-!
# A simultaneous bound for the moving leaves

Trmark 465–483. Fix the collection of levels and the largest route
length before choosing the cloud cutoff. It then suffices to bound
the sum of the orders. The type and cardinality of the labels can
change at every atom of every window.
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
local notation "levelAt" i => R.lineLevel (frames i) (levels i)
variable {H₀ L₀ : ℝ}

variable [DecidableEq J]

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

variable [Finite Λ₀] {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hi : ∀ i, b₀ ≤ levels i)
  (v : R.M.D.R →+* qbar)

include v hi in
/-- At one cutoff for the whole finite set of levels and all shorter
routes, estimate every occurrence and each inverse on all the discs. -/
theorem moving_atoms {P₀ : ℝ → (R.M.D.R →+* ℂ) → Prop} (hP : Growth P₀)
    (hH : 1 ≤ H₀) (hL : 0 ≤ L₀) {K₀ : ℝ} (hK : H₀ * (1 + L₀) < K₀)
    {κ C₀ V₀ : ℝ} (hk : 2 ≤ κ) (hl : L₀ ≤ κ) (hC : 0 ≤ C₀) (hk' : K₀ ≤ C₀ * κ)
    (hV : 0 ≤ V₀) (L₁ : ℕ) :
    ∀ᶠ b₁ in atTop, ∀ j {D₁ T₁ G₁ : ℝ}, PriceBounds.Orders κ b₁ j D₁ T₁ G₁ → G₁ ≤ κ ^ 8 →
      ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (e : Λ → ℕ+) (W : Λ → ℝ) (iσ iκ : Λ) (ρ : ℝ), 1 < ρ →
      (∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ j, H₀ * (1 + L₀) < W j →
        ‖scale e W j z‖ ^ (e j).val < exp (-H₀ * (1 + L₀))) →
      e iσ = 1 → H₀ * (1 + L₀) < W iσ → W iκ = K₀ →
      ∀ (u : Towers →+* ℂ) (b : (Towers →+* ℂ) → ℂ → R.M.D.R →+* ℂ),
      R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ b u →
      (∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) → P₀ L₀ (b u s)) →
      ∀ x : R.MovingAtom paths frames levels b₀,
      (e iκ).val = Nat.card (Γ (levels x.i)) → x.l ≤ L₁ →
      (x.d + x.m : ℝ) ≤ V₀ * (D₁ + T₁) →
      ∀ (τ : qbar →+* ℂ) (ω : Circle) (θ : Λ → Circle)
        {N₀ d₀ : ℕ} (a : Fin N₀) (r : Fin d₀),
      let V := x.value h₀ b τ ω e W iσ iκ ρ θ u a r
      let B := exp (movingRate H₀ C₀ V₀ L₁ * (units hk b₁ j).R / (units hk b₁ j).lam)
      Op V.val B ∧ Op V⁻¹.val B := by
  have h := fun i (l : Fin (L₁ + 1)) =>
    R.movingSample_cloud paths frames levels i h₀ (hi i) v hP hH hL hK hk hl hC hk' hV l.val
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h i)] with b₁ hb₁
  intro j D₁ T₁ G₁ o hG Λ _ _ e W iσ iκ ρ hρ hr hσ hs he u b hb hQ x hκ hx hd τ ω θ N₀ d₀ a r
  obtain ⟨h₁, h₂⟩ := hb₁ x.i ⟨x.l, Nat.lt_succ_of_le hx⟩ j o hG
    e W iσ iκ ρ hρ hr hσ hs he hκ u b hb hQ x.v x.pr x.g x.q₀ τ x.act x.d x.m x.shear ω θ a r hd
  have hle : movingRate H₀ C₀ V₀ x.l ≤ movingRate H₀ C₀ V₀ L₁ := by
    unfold movingRate
    gcongr
  have hle' := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (units hk b₁ j).R_pos.le) (units hk b₁ j).lam_pos.le)
  exact ⟨h₁.mono hle', h₂.mono hle'⟩

end BlockModel
end SectionConjecture.LogBound.TraceCharts
