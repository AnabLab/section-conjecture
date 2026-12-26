import SectionConjecture.LogBound.TraceCharts.EtaleLift
import SectionConjecture.LogBound.InternalSheets.Holo

/-!
# Holomorphic evaluation along a continued period lift

Trmark 309–318. A continuous lift through the finite covering agrees
locally with the holomorphic lift on a neighbourhood in period space.
Thus the same local matrix criterion as for the leaf cover applies
on the entire displacement.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence Filter Topology InternalSheets

variable {R D σ X Y : Type} [CommRing R] [CommRing D] [Algebra R D]
  [Algebra.Etale R D] [Fintype σ] {U : Set ℂ} {S : Set (σ → ℂ)}

/-- Evaluate any matrix holomorphic in the local sheets on a continuous
lift of a holomorphic period path. -/
theorem holo_along_period_lift (ho : IsOpen U) (hS : IsOpen S)
    (ρ : (σ → ℂ) → R →+* ℂ) (hρ : ∀ x, ∀ z ∈ S, AnalyticAt ℂ (fun w => ρ w x) z)
    (v : ℂ → σ → ℂ) (hv : DifferentiableOn ℂ v U) (hvs : Set.MapsTo v U S)
    (Q : ℂ → D →+* ℂ) (hQ : ∀ x, ContinuousOn (fun z => Q z x) U)
    (hb : ∀ z ∈ U, ∀ x, Q z (algebraMap R D x) = ρ (v z) x)
    (M : (D →+* ℂ) → Matrix X Y ℂ)
    (hm : ∀ V, IsOpen V → V ⊆ S → ∀ F : (σ → ℂ) → D →+* ℂ,
      (∀ y ∈ V, (∀ x, F y (algebraMap R D x) = ρ y x) ∧
        ∀ x, AnalyticAt ℂ (fun u => F u x) y) →
      Holo V (fun y => M (F y))) :
    Holo U (fun z => M (Q z)) := by
  intro a b z hz
  have hn := ho.mem_nhds hz
  have hs := hS.mem_nhds (hvs hz)
  obtain ⟨F, -, hF, hu⟩ := EtaleLift.exists_lift (P := R) (T := D) (p := ρ)
    (Filter.mem_of_superset hs fun w hw x => hρ x w hw) (Q z) (hb z hz)
  obtain ⟨V, hV, hVo, hy⟩ := mem_nhds_iff.mp (inter_mem hs hF)
  have he := hu v Q z (hv.continuousOn.continuousAt hn) rfl
    (fun d => (hQ d).continuousAt hn) rfl (Filter.mem_of_superset hn hb)
  have hd := (hm V hVo (fun _ h => (hV h).1) F (fun _ h => (hV h).2) a b).differentiableAt
    (hVo.mem_nhds hy)
  refine ((hd.comp z (hv.differentiableAt hn)).congr_of_eventuallyEq ?_).differentiableWithinAt
  exact he.mono fun t ht => congrArg (fun f => M f a b) ht

end SectionConjecture.LogBound.TraceCharts
