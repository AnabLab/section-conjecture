import SectionConjecture.LogBound.TraceCharts.OpSample
import SectionConjecture.LogBound.TraceCharts.GateCloud

/-!
# Both directions of the sampled moving gate on the trace scale

Trmark 465–483 and trmean 217–250. The frame constant precedes
the choice of orders, the representation, the endpoint and all the
sampling data. The cutoff works for the whole family of discs.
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

variable [DecidableEq J] {b₀ : ℕ}

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))
local notation "sample" => R.sampleMark allPaths allFrames allLevels Prod.snd

variable (i : Λ₀) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i) (v : R.M.D.R →+* qbar)

include v in
/-- At fixed scale and level the moving factor in a point leaf
satisfies the common estimate at every sufficiently large cloud. -/
theorem movingSample_cloud {P₀ : ℝ → (R.M.D.R →+* ℂ) → Prop} (hP : Growth P₀)
    (hH : 1 ≤ H₀) (hL : 0 ≤ L₀) {K₀ : ℝ} (hK : H₀ * (1 + L₀) < K₀)
    {κ C₀ V₀ : ℝ} (hk : 2 ≤ κ) (hl : L₀ ≤ κ) (hC : 0 ≤ C₀) (hk' : K₀ ≤ C₀ * κ)
    (hV : 0 ≤ V₀) (l : ℕ) :
    ∀ᶠ b₁ in atTop, ∀ j {D₁ T₁ G₁ : ℝ}, PriceBounds.Orders κ b₁ j D₁ T₁ G₁ → G₁ ≤ κ ^ 8 →
      ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (e : Λ → ℕ+) (W : Λ → ℝ) (iσ iκ : Λ) (ρ : ℝ), 1 < ρ →
      (∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ j, H₀ * (1 + L₀) < W j →
        ‖scale e W j z‖ ^ (e j).val < exp (-H₀ * (1 + L₀))) →
      e iσ = 1 → H₀ * (1 + L₀) < W iσ → W iκ = K₀ →
      (e iκ).val = Nat.card (Γ (levels i)) →
      ∀ (u : Towers →+* ℂ) (b : (Towers →+* ℂ) → ℂ → R.M.D.R →+* ℂ),
      R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ b u →
      (∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) → P₀ L₀ (b u s)) →
      ∀ {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀]
        (v' : R.M.D.R →+* qbar) (pr : Fin (l + 1) → J) (g : J → Γ (levels i))
        (q₀ : (levelAt i).A →+* ℂ)
        (τ : qbar →+* ℂ) (act : (Γ (levels i)) → Equiv.Perm Y₀)
        (d m : ℕ) (shear : Fin (l + 1) → Equiv.Perm Y₀) (ω : Circle)
        (θ : Λ → Circle) {N₀ d₀ : ℕ} (a : Fin N₀) (r : Fin d₀),
      (d + m : ℝ) ≤ V₀ * (D₁ + T₁) →
      let V := R.movingSample paths frames levels b i h₀ hi v' pr g q₀ τ act d m shear ω
        e W iσ iκ ρ θ u a r
      let B := exp (movingRate H₀ C₀ V₀ l * (units hk b₁ j).R / (units hk b₁ j).lam)
      Op V.val B ∧ Op V⁻¹.val B := by
  obtain ⟨B₀, hB₀, h⟩ := R.movingSample_op paths frames levels i h₀ hi v hP hH hL hK
  have hK₀ : 0 ≤ K₀ := le_trans (by positivity) hK.le
  filter_upwards [vertexRate_cloud (R.marked (frames i) h₀ hi v)
    hB₀ hH hL hk hl hC hK₀ hk' hV l] with b₁ hb₁
  intro j D₁ T₁ G₁ o hG Λ _ _ e W iσ iκ ρ hρ hr hσ hs he hκ u b hb hQ
    Y₀ _ _ v' pr g q₀ τ act d m shear ω θ N₀ d₀ a r hd
  obtain ⟨h₁, h₂⟩ := h e W iσ iκ ρ hρ hr hσ hs he hκ u b hb hQ v' pr g q₀ τ act d m shear ω θ a r
  have h₃ := hb₁ j o hG τ d m hd
  exact ⟨h₁.mono h₃, h₂.mono h₃⟩

end BlockModel
end SectionConjecture.LogBound.TraceCharts
