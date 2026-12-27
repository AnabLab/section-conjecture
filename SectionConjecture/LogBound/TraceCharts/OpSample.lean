import SectionConjecture.LogBound.TraceCharts.MovingSample
import SectionConjecture.LogBound.TraceCharts.SamplePath
import SectionConjecture.LogBound.TraceCharts.VertexGates

/-!
# Both operator bounds at the chosen Fourier samples

Trmark 437–483 and trmean 217–250. Read the line coordinate at
each vertex of the sampled gate and after the prescribed change of
marking. The powered displacement at a cusp has norm exp(-K) for
every angle. The frame bound precedes all the sample choices.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)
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
local notation "M₀" => R.marked (frames i) h₀ hi v

/-- The same bound holds at all graph points on the given discs.
Only the cusp depth, level and base family enter the frame constant. -/
theorem movingSample_op {P₀ : ℝ → (R.M.D.R →+* ℂ) → Prop} (hP : Growth P₀)
    (hH : 1 ≤ H₀) (hL : 0 ≤ L₀) {K₀ : ℝ} (hK : H₀ * (1 + L₀) < K₀) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧
      ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (e : Λ → ℕ+) (W : Λ → ℝ) (iσ iκ : Λ) (ρ : ℝ), 1 < ρ →
      (∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ j, H₀ * (1 + L₀) < W j →
        ‖scale e W j z‖ ^ (e j).val < exp (-H₀ * (1 + L₀))) →
      e iσ = 1 → H₀ * (1 + L₀) < W iσ → W iκ = K₀ →
      (e iκ).val = Nat.card (Γ (levels i)) →
      ∀ (u : Towers →+* ℂ) (b : (Towers →+* ℂ) → ℂ → R.M.D.R →+* ℂ),
      R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ b u →
      (∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) → P₀ L₀ (b u s)) →
      ∀ {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀] {l : ℕ}
        (v' : R.M.D.R →+* qbar) (pr : Fin (l + 1) → J) (g : J → Γ (levels i))
        (q₀ : (levelAt i).A →+* ℂ)
        (τ : qbar →+* ℂ) (act : (Γ (levels i)) → Equiv.Perm Y₀)
        (d m : ℕ) (shear : Fin (l + 1) → Equiv.Perm Y₀) (ω : Circle)
        (θ : Λ → Circle) {N₀ d₀ : ℕ} (a : Fin N₀) (r : Fin d₀),
      let V := R.movingSample paths frames levels b i h₀ hi v' pr g q₀ τ act d m shear ω
        e W iσ iκ ρ θ u a r
      let B := 8 * vertexRate M₀ τ d m B₀ (vertexBound H₀ L₀ K₀) ^ (3 * l)
      Op V.val B ∧ Op V⁻¹.val B := by
  let : IsDomain (R.M.D.bottom R.M.line R.M.cusp ((frames i).level b₀)).A := R.M.D.isDomain
  obtain ⟨B₀, hB₀, h⟩ := vertex_gates M₀ R.M.centre hP hH hL hK.le
  refine ⟨B₀, hB₀, ?_⟩
  intro Λ _ _ e W iσ iκ ρ hρ hr hσ hs hk hκ u b hb hQ
    Y₀ _ _ l v' pr g q₀ τ act d m shear ω θ N₀ d₀ a r
  subst K₀
  let θ' := angles iσ a θ
  let ζ := ω ^ r.val
  let γ := fun j => (levelAt i).push (g (pr j))
    (sample b e W iσ iκ ρ (i, pr j) ζ θ' q₀ u)
  have ht : ‖tint e W θ' iσ‖ < exp (-H₀ * (1 + L₀)) := by
    rw [norm_tint, rad, hσ]
    simpa [neg_mul] using hs
  have he (j) := R.sampleMark_base_line allPaths allFrames allLevels Prod.snd u b hb
    hρ hr hσ hs hK (i, pr j) hκ ζ θ' q₀
  refine h τ act d m shear pr γ _ (hQ _ ht) (hb.2 _ ht).2.2
    (fun _ => ((ζ : ℂ) * tint e W θ' iκ) ^ (e iκ).val) ?_ ?_ ?_
  · intro j _
    rw [norm_pow, norm_mul, Circle.norm_coe, one_mul, norm_tint, rad,
      ← Real.exp_nat_mul, mul_neg, mul_div_cancel₀ _ (by exact_mod_cast (e iκ).pos.ne')]
  · intro j
    change ∀ x : R.M.D.R, γ j (Jet.origin R.M.line (levelAt i) x) = b u (tint e W θ' iσ) x
    intro x
    unfold γ
    rw [Torsor.push_apply, Jet.origin, RingHom.comp_apply,
      ((levelAt i).act (g (pr j))⁻¹).commutes]
    exact (he j).1 x
  · intro j
    change γ j (Jet.coord R.M.line (levelAt i)) = _
    unfold γ
    rw [Torsor.push_apply, Jet.coord, ((levelAt i).act (g (pr j))⁻¹).commutes]
    exact (he j).2

end BlockModel
end SectionConjecture.LogBound.TraceCharts
