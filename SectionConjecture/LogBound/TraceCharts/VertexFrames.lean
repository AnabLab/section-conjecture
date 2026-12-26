import SectionConjecture.LogBound.TraceCharts.VertexLine
import SectionConjecture.LogBound.TraceCharts.UniformFrames

/-!
# One step estimate on all sheets of the moving vertices

Trmark 465–483. Use the same bound for the line coordinates and
inverse functions at both ends. The frame constant is taken at a
fixed level, independently of the jet orders and the permutations.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open Real (exp)

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open Schanuel.ThermalPrice VolumeComparison Groups FourierGates

variable {J T G : Type} [CommRing T] [Group G] {D : PuncturedLineData T}
  (F : Torsor D.B G) (Q : ℝ → (T →+* ℂ) → Prop) (c : J → T) (A L K : ℝ)

/-- The line bound has a fixed contribution from the base family and a
separate depth K for the cusp. -/
def vertexBound : ℝ := exp (A * (1 + L) + K)

/-- All sheets at the allowed line points over the displaced family. -/
def vertexFamily : Set (F →+* ℂ) :=
  {x | let y := x.comp (Jet.origin D F)
       Q L y ∧ VertexBounds c D.holes A L y ∧
        ∃ j, AtVertex c D.holes A L K y j (x (Jet.coord D F))}

variable {F Q c A L K}

theorem mem_vertexFamily {x : F →+* ℂ} {y : T →+* ℂ} (hy : Q L y)
    (hv : VertexBounds c D.holes A L y) (j : J) (u : ℂ)
    (hx : ∀ a, x (Jet.origin D F a) = y a)
    (he : x (Jet.coord D F) = y (c j) + u)
    (h₀ : c j ∉ D.holes → u = 0)
    (h₁ : c j ∈ D.holes → ‖u‖ = exp (-K)) (hK : A * (1 + L) ≤ K) :
    x ∈ vertexFamily F Q c A L K := by
  have eq : x.comp (Jet.origin D F) = y := RingHom.ext hx
  simp only [vertexFamily, Set.mem_ofPred_eq, eq, he]
  refine ⟨hy, hv, j, ?_⟩
  by_cases hj : c j ∈ D.holes
  · exact AtVertex.circle hK (h₁ hj)
  · rw [h₀ hj, add_zero]
    exact AtVertex.centre hj

theorem vertexBound_one (hA : 1 ≤ A) (hL : 0 ≤ L) (hK : 0 ≤ K) :
    1 ≤ vertexBound A L K :=
  Real.one_le_exp (add_nonneg (mul_nonneg (by linarith) (by positivity)) hK)

/-- Include the factor of two needed to leave a disc around each endpoint. -/
theorem log_vertexBound (hA : 1 ≤ A) (hL : 0 ≤ L) {k C : ℝ}
    (hk : 0 ≤ k) (hC : 0 ≤ C) :
    Real.log (2 * vertexBound A L (C * k)) ≤ (A + C + 1) * (1 + L + k) := by
  rw [vertexBound, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem vertexFamily_base (hQ : Growth Q) (hL : 0 ≤ L) (a : T) :
    ∃ M : ℝ, ∀ p ∈ vertexFamily F Q c A L K, ‖p (Jet.origin D F a)‖ ≤ M := by
  obtain ⟨B, _, hb⟩ := hQ a
  exact ⟨_, fun p hp => hb L hL (p.comp (Jet.origin D F)) hp.1⟩

theorem vertexFamily_line (hA : 1 ≤ A) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (x : F →+* ℂ) (hx : x ∈ vertexFamily F Q c A L K) :
    ‖x (Jet.coord D F)‖ ≤ vertexBound A L K ∧
      ∀ i (hi : i ∈ D.holes), ‖x (holeInv (F := F) i hi)‖ ≤ vertexBound A L K := by
  obtain ⟨_, hv, j, hj⟩ := hx
  obtain ⟨hw, hi⟩ := hv.line hA hL hK hj
  exact ⟨hw, fun i h => holeInv_le x i h (hi i h)⟩

variable [Fintype G] (fr : Jet.Kit D F)

theorem vertex_frames (hQ : Growth Q) (hA : 1 ≤ A) (hL : 0 ≤ L) (hK : 0 ≤ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ vertexFamily F Q c A L K, ∀ φ : F →+* ℂ,
      (∀ a, φ (Jet.origin D F a) = x (Jet.origin D F a)) →
      ‖φ (Jet.coord D F) - x (Jet.coord D F)‖ < (2 * vertexBound A L K)⁻¹ →
      (∀ i g, ∀ z ∈ fr.F i g, ‖φ z.2‖ ≤ M) ∧
      (∀ i g, ∀ z ∈ fr.F' i g, ‖φ z.2‖ ≤ M) :=
  uniform_frames fr _ (vertexBound_one hA hL hK) (vertexFamily_base hQ hL)
    (fun x hx => (vertexFamily_line hA hL hK x hx).1)
    (fun x hx => (vertexFamily_line hA hL hK x hx).2)

theorem vertex_steps [IsDomain T] (hQ : Growth Q) (hA : 1 ≤ A) (hL : 0 ≤ L) (hK : 0 ≤ K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (σ : qbar →+* ℂ) {U : Type} [Fintype U] [DecidableEq U]
        (ρ : G → Equiv.Perm U) (d m : ℕ), ∀ x ∈ vertexFamily F Q c A L K,
      ∀ y ∈ vertexFamily F Q c A L K,
      Op (Jet.step D F fr σ ρ x y true d m)
        (stepBound d m (max (frameWeight D F σ fr.F) (frameWeight D F σ fr.F')) M
          (2 * vertexBound A L K)) :=
  uniform_steps fr _ (vertexBound_one hA hL hK) (vertexFamily_base hQ hL)
    (fun x hx => (vertexFamily_line hA hL hK x hx).1)
    (fun x hx => (vertexFamily_line hA hL hK x hx).2)

end SectionConjecture.LogBound.TraceCharts
