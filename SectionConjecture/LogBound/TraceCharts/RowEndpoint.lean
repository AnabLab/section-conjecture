import SectionConjecture.LogBound.TraceCharts.HoloPeriod
import SectionConjecture.LogBound.TraceCharts.ContinueFamily
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The matrix comparison at the end of a displacement

Trmark 309–318 and trmean 217–250. Choose one continuous family for
the rows along a fixed path in period space. Compare each matrix with
its priced evaluation on a domain that may depend on the matrix. The
initial comparison is only a germ. No lower bound on its radius enters
the endpoint comparison.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence Filter Topology InternalSheets

variable {U V : Set ℂ}

/-- The two holomorphic domains need only contain the segment. -/
theorem holo_matrix_endpoint {X : Type} {F G : ℂ → Matrix X X ℂ}
    (ho : IsOpen U) (hc : Convex ℝ U) (h₀ : 0 ∈ U) (h₁ : 1 ∈ U) (hf : Holo U F)
    (ho' : IsOpen V) (hc' : Convex ℝ V) (h₀' : 0 ∈ V) (h₁' : 1 ∈ V) (hg : Holo V G)
    (he : ∀ᶠ z in 𝓝 0, F z = G z) : F 1 = G 1 := by
  ext i j
  have ha := ((hf i j).analyticOnNhd ho).mono (Set.inter_subset_left (t := V))
  have hb := ((hg i j).analyticOnNhd ho').mono (Set.inter_subset_right (s := U))
  exact ha.eqOn_of_preconnected_of_eventuallyEq hb (hc.inter hc').isPreconnected
    ⟨h₀, h₀'⟩ (he.mono fun _ h => congrArg (fun f => f i j) h) ⟨h₁, h₁'⟩

variable {R D σ I : Type} [CommRing R] [CommRing D] [Algebra R D]
  [Module.Finite R D] [Algebra.Etale R D] [Fintype σ] {S : Set (σ → ℂ)}
  {w : ℕ} {T : I → Type} {X : ∀ i, T i → Type}

/-- One injection at the endpoint works simultaneously for every
tested matrix. The geometric matrices are holomorphic on local
sheets, and the formal ones are holomorphic along the displacement. -/
theorem continue_row_values (ho : IsOpen U) (hc : Convex ℝ U) (h₀ : 0 ∈ U) (h₁ : 1 ∈ U)
    (hS : IsOpen S) (ρ : (σ → ℂ) → R →+* ℂ)
    (hρ : ∀ x, ∀ z ∈ S, AnalyticAt ℂ (fun w => ρ w x) z)
    (v : ℂ → σ → ℂ) (hv : DifferentiableOn ℂ v U) (hvs : Set.MapsTo v U S)
    (q : I → ℂ → D →+* ℂ) (s : I → Fin w) (hV : V ∈ 𝓝 0)
    (hq : ∀ i x, ContinuousOn (fun z => q i z x) V)
    (ha : ∀ z ∈ V, ∃ a : I ↪ Sol (ρ (v z)) D × Fin w,
      ∀ i, (a i).1.toRingHom = q i z ∧ (a i).2 = s i)
    (M : ∀ i t, (D →+* ℂ) → Matrix (X i t) (X i t) ℂ)
    (N : ∀ i t, ℂ → Matrix (X i t) (X i t) ℂ)
    (hm : ∀ W, IsOpen W → W ⊆ S → ∀ F : (σ → ℂ) → D →+* ℂ,
      (∀ y ∈ W, (∀ x, F y (algebraMap R D x) = ρ y x) ∧
        ∀ x, AnalyticAt ℂ (fun u => F u x) y) →
      ∀ i t, Holo W (fun y => M i t (F y)))
    (hn : ∀ i t, ∃ W, IsOpen W ∧ Convex ℝ W ∧ 0 ∈ W ∧ 1 ∈ W ∧ Holo W (N i t))
    (he : ∀ i t, ∀ᶠ z in 𝓝 0, M i t (q i z) = N i t z) :
    ∃ a : I ↪ Sol (ρ (v 1)) D × Fin w,
      ∀ i, (a i).2 = s i ∧ ∀ t, M i t (a i).1.toRingHom = N i t 1 := by
  have hp (x : R) : ContinuousOn (fun z => ρ (v z) x) U :=
    fun z hz => (hρ x _ (hvs hz)).continuousAt.comp_continuousWithinAt
      (hv.continuousOn z hz)
  obtain ⟨Q, hQ₀, hQ, h⟩ := continue_sheet_family ho hc h₀ (fun z => ρ (v z)) hp q s hV hq ha
  have hb (i z) (hz : z ∈ U) (x : R) : Q i z (algebraMap R D x) = ρ (v z) x := by
    obtain ⟨a, he⟩ := h z hz
    rw [← (he i).1]
    exact (a i).1.commutes x
  obtain ⟨a, hₐ⟩ := h 1 h₁
  refine ⟨a, fun i => ⟨(hₐ i).2, fun t => ?_⟩⟩
  rw [(hₐ i).1]
  obtain ⟨W, hW, hWc, hW₀, hW₁, hn'⟩ := hn i t
  have hm' := holo_along_period_lift ho hS ρ hρ v hv hvs (Q i) (hQ i) (hb i) (M i t)
    (fun W ho hS F hf => hm W ho hS F hf i t)
  refine holo_matrix_endpoint ho hc h₀ h₁ hm' hW hWc hW₀ hW₁ hn' ?_
  filter_upwards [hQ₀, he i t] with z hz hez
  exact (congrArg (M i t) (hz i)).trans hez

end SectionConjecture.LogBound.TraceCharts
