import SectionConjecture.LogBound.PlaneAnchor.StripRay
import SectionConjecture.LogBound.CurveAnchor.ScaledLimit

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.MarkedStrip

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients
open Filter Matrix Set CurveAnchor
open scoped Topology unitInterval Matrix.Norms.Elementwise

/-- An asymptotic logarithm suffices to divide both the period and its inverse
in the original ray marking. Correct its exponential on a final interval
before taking the constant change to the marking on the strip. -/
theorem scaled {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {X : Type*} [TopologicalSpace X] {V : Panel 2 H n} {x : X} {w : X → ℂ}
    (S : MarkedStrip V x w) (overlap : ConstantChanges V)
    (a : I → H.Mark) (y : I → X) (z : I → ℂ)
    (hy : Tendsto y (𝓝[>] 0) (𝓝 x))
    (cy : ∀ᶠ i in 𝓝[>] (0 : I), ContinuousAt y i)
    (cz : ContinuousOn z (Ioi 0)) (hq : Tendsto z (𝓝[>] 0) high)
    (hr : Tendsto (fun i => Puiseux.q (z i) / w (y i)) (𝓝[>] 0) (𝓝 1))
    (hw : ∀ᶠ i in 𝓝[>] (0 : I), ContinuousAt (w ∘ y) i)
    (hl : ∀ᶠ i in 𝓝[>] (0 : I), ∀ t, Puiseux.q t = w (y i) →
      H.loc (a i) = H.loc (S.mark (y i) t))
    (ha : ∀ᶠ i in 𝓝[>] (0 : I), ContinuousAt (fun r => (V.P (a r)).val) i) :
    (∃ M, Tendsto (fun i => (z i)⁻¹ • (V.P (a i)).val) (𝓝[>] 0) (𝓝 M)) ∧
    (∃ M, Tendsto (fun i => (z i)⁻¹ • (V.P (a i))⁻¹.val) (𝓝[>] 0) (𝓝 M)) := by
  let r i := Puiseux.q (z i) / w (y i)
  let v i := z i - offset 0 (r i)
  have hc : 1 / Complex.exp 0 ∈ Complex.slitPlane := by simp
  have hoff : Tendsto (fun i => offset 0 (r i)) (𝓝[>] 0) (𝓝 (offset 0 1)) :=
    (offset_cont 0 hc).tendsto.comp hr
  have hn : ∀ᶠ i in 𝓝[>] (0 : I), r i ≠ 0 := hr.eventually (isOpen_ne.mem_nhds one_ne_zero)
  have eq : ∀ᶠ i in 𝓝[>] (0 : I), Puiseux.q (v i) = w (y i) := by
    filter_upwards [hn] with i hi
    calc
      Puiseux.q (v i) = Puiseux.q (z i) / r i := by
        rw [eq_div_iff hi, ← q_offset 0 hi, ← Puiseux.q_add, show v i + offset 0 (r i) = z i
          from sub_add_cancel _ _]
      _ = w (y i) := div_div_cancel₀ (Puiseux.q_ne _)
  have cv : ∀ᶠ i in 𝓝[>] (0 : I), ContinuousAt v i := by
    filter_upwards [self_mem_nhdsWithin, hw, hn,
      (hr.div_const (Complex.exp 0)).eventually (Complex.isOpen_slitPlane.mem_nhds hc)]
      with i hi hwi ni hs
    have nz : w (y i) ≠ 0 := fun e => ni (by simp [r, e])
    have zi := cz.continuousAt (isOpen_Ioi.mem_nhds hi)
    have cr : ContinuousAt r i := (Puiseux.continuous_q.continuousAt.comp zi).div hwi nz
    exact zi.sub ((offset_cont 0 (u := r i) hs).comp cr)
  obtain ⟨B, _, hb⟩ := S.ray_change overlap a y v hy cy cv eq
    ((hl.and eq).mono fun i h => h.1 _ h.2) ha
  refine LegendreTest.scaled_period (fun i => V.P (a i))
    (GeneralLinearGroup.map (algebraMap ℚ ℂ) B) _ S.square_map (S.U ∘ y)
    (C := S.unit.unit) (S.limits hy).1 hq hoff.neg ?_
  filter_upwards [hb] with i hi
  rw [← sub_eq_add_neg]
  exact hi.1

end SectionConjecture.LogBound.PlaneAnchor.MarkedStrip
