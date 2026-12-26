import SectionConjecture.LogBound.TraceCharts.VertexFrames

/-!
# Gate bounds on the entire family of moving vertices

Trmark 465–483. Use the actual displacement at each occurrence, zero
at ordinary vertices and on the specified circle at the cusp. No
continuation or choice of sheets is needed for this bound.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open Real (exp)

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open Schanuel.ThermalPrice VolumeComparison Groups FourierGates
open MarkedCharts MovingGates
open scoped Classical

variable {J : Type} {S : Bottom} [IsDomain S.A] (M : MarkedChart S)
  {Q : ℝ → (S.A →+* ℂ) → Prop} (c : J → S.A) {A L K : ℝ}

/-- One step majorant for both directions, increased to at least one. -/
def vertexRate (σ : qbar →+* ℂ) (d m : ℕ) (B E : ℝ) : ℝ :=
  max 1 (stepBound d m
    (max (frameWeight S.C M.F σ M.frame.kit.F) (frameWeight S.C M.F σ M.frame.kit.F')) B (2 * E))

theorem vertex_gates (hQ : Growth Q) (hA : 1 ≤ A) (hL : 0 ≤ L) (hK : A * (1 + L) ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (σ : qbar →+* ℂ) {U : Type} [Fintype U] [DecidableEq U]
        (ρ : M.G → Equiv.Perm U) (d m : ℕ) {n : ℕ} (shear : Fin (n + 1) → Equiv.Perm U)
        (j : Fin (n + 1) → J) (γ : Fin (n + 1) → M.F.A →+* ℂ)
        (y : S.A →+* ℂ), Q L y → VertexBounds c S.C.holes A L y →
      ∀ u : Fin (n + 1) → ℂ, (∀ i, c (j i) ∈ S.C.holes → ‖u i‖ = exp (-K)) →
      (∀ i a, γ i (Jet.origin S.C M.F a) = y a) →
      (∀ i, γ i (Jet.coord S.C M.F) =
        y (c (j i)) + if c (j i) ∈ S.C.holes then u i else 0) →
      let R := 8 * vertexRate M σ d m B (vertexBound A L K) ^ (3 * n)
      Op (gate σ ρ d m shear γ).val R ∧ Op (gate σ ρ d m shear γ)⁻¹.val R := by
  have hn : 0 ≤ K := (mul_nonneg (by linarith : 0 ≤ A) (by positivity : 0 ≤ 1 + L)).trans hK
  obtain ⟨B, hB, hstep⟩ := vertex_steps (c := c) M.frame.kit hQ hA hL hn
  refine ⟨B, hB, fun σ U _ _ ρ d m n shear j γ y hy hv u hu hb he => ?_⟩
  have hx (i) : γ i ∈ vertexFamily M.F Q c A L K :=
    mem_vertexFamily hy hv (j i) _ (hb i) (he i) (fun h => ite_eq_right h)
      (fun h => by rw [ite_eq_left h]; exact hu i h) hK
  have hs (i k) : Op (step σ ρ d m (γ i) (γ k)) (vertexRate M σ d m B (vertexBound A L K)) :=
    (hstep σ ρ d m _ (hx i) _ (hx k)).mono (le_max_right ..)
  exact op_gate_of_steps σ ρ d m shear γ (le_max_left ..)
    (fun i => hs i.castSucc i.succ) (fun i => hs i.succ i.castSucc)

end SectionConjecture.LogBound.TraceCharts
