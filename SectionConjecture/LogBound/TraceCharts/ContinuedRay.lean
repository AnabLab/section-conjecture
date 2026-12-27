import SectionConjecture.LogBound.TraceCharts.ContinuedMarks
import SectionConjecture.LogBound.TraceCharts.MovingWindow

/-!
# Agreement of continued markings on two angular rays

Trmark 437–466 and trmean 316–323. The two disks may use different
variables and radii. Along rays with the same base points the sheets
through the same central point give the same endpoint marking.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts.RoomMarks

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Metric SampleDisc

variable {A G : Type} [CommRing A] [Group G] {C : PuncturedLineData A} {c : A}
  {F : Torsor C.B G} {e : ℕ+} (r : Room c F e)
  {κ κ' : Type} [Fintype κ] [Fintype κ']
  {P : (κ → ℂ) → r.D →+* ℂ} {P' : (κ' → ℂ) → r.D →+* ℂ} {ρ ρ' : ℝ}

/-- Only the central lift and the base along the closed unit disk
are needed to compare endpoint markings. -/
theorem continued_ray_congr
    (S : DiskSheets r.E (0 : κ → ℂ) ρ P) (S' : DiskSheets r.E (0 : κ' → ℂ) ρ' P')
    (hρ : 1 < ρ) (hρ' : 1 < ρ') (δ : r.E →+* ℂ)
    (hδ : ∀ x, δ (algebraMap r.D r.E x) = P 0 x)
    (hδ' : ∀ x, δ (algebraMap r.D r.E x) = P' 0 x)
    (q₀ : F →+* ℂ) (θ : κ → Circle) (θ' : κ' → Circle)
    (hP : ∀ t : ℂ, ‖t‖ ≤ 1 → P (ray θ t) = P' (ray θ' t)) :
    continued r P ρ δ q₀ (ray θ 1) = continued r P' ρ' δ q₀ (ray θ' 1) := by
  have h₁ : (1 : ℂ) ∈ closedBall 0 1 := by simp
  have h := zero_lt_one.trans hρ
  have h' := zero_lt_one.trans hρ'
  let v := S.b (S.through h δ hδ) ∘ ray θ
  let v' := S'.b (S'.through h' δ hδ') ∘ ray θ'
  rw [continued_eq_sheetMarks r S h δ hδ q₀ (maps_ray θ hρ h₁),
    continued_eq_sheetMarks r S' h' δ hδ' q₀ (maps_ray θ' hρ' h₁)]
  apply markFamily_congr r (H₁ := v) (H₂ := v') q₀ (t := 1)
  refine EtaleLift.eqOn_of_isPreconnected (P := r.D)
    (convex_closedBall (0 : ℂ) 1).isPreconnected (v := v) (v' := v') ?_ ?_ ?_
    (show (0 : ℂ) ∈ closedBall 0 1 by simp) ?_ h₁
  · exact fun x => (S.analyticOnNhd_through h δ hδ x).continuousOn.comp
      (analytic_ray θ).continuousOn (maps_ray θ hρ)
  · exact fun x => (S'.analyticOnNhd_through h' δ hδ' x).continuousOn.comp
      (analytic_ray θ').continuousOn (maps_ray θ' hρ')
  · intro t ht x
    exact (S.above _ (maps_ray θ hρ ht) x).trans
      ((RingHom.congr_fun (hP t (by simpa using ht)) x).trans
        (S'.above _ (maps_ray θ' hρ' ht) x).symm)
  · have hz : ray θ 0 = 0 := by ext; simp [ray]
    have hz' : ray θ' 0 = 0 := by ext; simp [ray]
    unfold v v'
    rw [Function.comp_apply, hz, DiskSheets.b_through,
      Function.comp_apply, hz', DiskSheets.b_through]

end SectionConjecture.LogBound.TraceCharts.RoomMarks
