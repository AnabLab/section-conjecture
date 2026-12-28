import SectionConjecture.LogBound.TraceCharts.RowEndpoint
import SectionConjecture.LogBound.TraceCharts.PriceRay
import SectionConjecture.LogBound.TraceCharts.Endpoints

/-!
# Reading the stored gates on one endpoint fibre

Trmark 309–318 and trmean 217–250. For each leaf and each Fourier phase,
continue the moving formal matrix using its own stored price. The row
injection is common to all these tests, including the inverse matrices.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux
open Filter Topology Metric InternalSheets MovingGates FullRows

variable {U V : Set ℂ}
variable {R D σ I : Type} [CommRing R] [CommRing D] [Algebra R D]
  [Module.Finite R D] [Algebra.Etale R D] [Fintype σ] {S : Set (σ → ℂ)}
  {w : ℕ} {T : I → Type} {X : ∀ i, T i → Type}
  {J : ∀ i, T i → Type} [∀ i t, Fintype (J i t)]
  [∀ i t, Fintype (X i t)] [∀ i t, DecidableEq (X i t)]
  {K : Type} [Field K] [NumberField K]

/-- Equality as a unit follows from equality of the matrix. Absolute
convergence at the final point applies to both directions. -/
theorem continue_gate_values (ho : IsOpen U) (hc : Convex ℝ U) (h₀ : 0 ∈ U) (h₁ : 1 ∈ U)
    (hS : IsOpen S) (ρ : (σ → ℂ) → R →+* ℂ)
    (hρ : ∀ x, ∀ z ∈ S, AnalyticAt ℂ (fun w => ρ w x) z)
    (v : ℂ → σ → ℂ) (hv : DifferentiableOn ℂ v U) (hvs : Set.MapsTo v U S)
    (q : I → ℂ → D →+* ℂ) (s : I → Fin w) (hV : V ∈ 𝓝 0)
    (hq : ∀ i x, ContinuousOn (fun z => q i z x) V)
    (ha : ∀ z ∈ V, ∃ a : I ↪ Sol (ρ (v z)) D × Fin w,
      ∀ i, (a i).1.toRingHom = q i z ∧ (a i).2 = s i)
    (M : ∀ i t, (D →+* ℂ) → (Matrix (X i t) (X i t) ℂ)ˣ)
    (hm : ∀ W, IsOpen W → W ⊆ S → ∀ F : (σ → ℂ) → D →+* ℂ,
      (∀ y ∈ W, (∀ x, F y (algebraMap R D x) = ρ y x) ∧
        ∀ x, AnalyticAt ℂ (fun u => F u x) y) →
      ∀ i t, Holo W (fun y => (M i t (F y)).val))
    (τ : qbar →+* ℂ) (φ : K →+* qbar)
    (d : ∀ i t, Axes (J i t)) (e : ∀ i t, J i t → ℕ+) (A : ∀ i t, J i t → ℝ)
    (B : ∀ i t, GrowthBudget K (e i t)) (G : ∀ i t, Air (J i t) qbar (X i t))
    (hG : ∀ i t, Stored φ (B i t) (G i t))
    (hs : ∀ i t j, (B i t).h none (τ.comp φ) j < A i t j)
    (y : ∀ i t, J i t → ℂ) (hy : ∀ i t j, ‖y i t j‖ = rad (e i t) (A i t) j)
    (he : ∀ i t, ∀ᶠ z in 𝓝 0, let u := ordinaryRay (d i t) (y i t) z
      ∃ h : AbsoluteGate τ u (G i t), M i t (q i z) = evalUnit τ u (G i t) h) :
    ∃ a : I ↪ Sol (ρ (v 1)) D × Fin w, ∀ i, (a i).2 = s i ∧
      ∀ t, ∃ h : AbsoluteGate τ (y i t) (G i t),
        M i t (a i).1.toRingHom = evalUnit τ (y i t) (G i t) h := by
  let N := fun i t z => evalM τ (ordinaryRay (d i t) (y i t) z) (G i t).val
  have hn (i t) : ∃ W, IsOpen W ∧ Convex ℝ W ∧ 0 ∈ W ∧ 1 ∈ W ∧ Holo W (N i t) := by
    obtain ⟨r, hr, h⟩ := holo_evalM (hG i t) τ (d i t) (hs i t) (hy i t)
      (mem_of_mem_nhds (he i t)).choose
    exact ⟨ball 0 r, isOpen_ball, convex_ball _ _, mem_ball_self (by linarith),
      mem_ball_zero_iff.mpr (by simpa), h⟩
  have hloc (i t) : ∀ᶠ z in 𝓝 0, (M i t (q i z)).val = N i t z := by
    filter_upwards [he i t] with z hz
    exact congrArg Units.val hz.choose_spec
  obtain ⟨a, ha'⟩ := continue_row_values (X := X) ho hc h₀ h₁ hS ρ hρ v hv hvs q s hV hq ha
    (fun i t b => (M i t b).val) N hm hn hloc
  refine ⟨a, fun i => ⟨(ha' i).1, fun t => ?_⟩⟩
  refine ⟨absoluteGate_of_stored (hG i t) τ (fun j => (hs i t j).le) (hy i t), Units.ext ?_⟩
  rw [(ha' i).2 t, evalUnit_val]
  simp only [N, ordinaryRay_one]

end SectionConjecture.LogBound.TraceCharts
