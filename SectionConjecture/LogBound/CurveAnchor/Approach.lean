import SectionConjecture.LogBound.CurveAnchor.AnchorMaps
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.HorizontalComparison
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Meridian

/-!
# Interior and boundary approaches to the Kummer chart

In the interior a marking converges by local triviality of the cover
on a final connected interval. On the zero section the two coordinate
ratios converge to c and cy, respectively.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LegendreTest

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients LegendreFamily
open Asymptotics Filter Set
open scoped unitInterval Topology Matrix.Norms.Elementwise

variable {S : Hall} {b : CurveInduction S}
    (p : I → b.star.U.H.Mark) (z : I → ℂ) {x : b.Y.Pt}

theorem interior {n : Type} [Fintype n] [DecidableEq n] {L : Coeff b.star.U.H n}
    (h : L.Good) (hp : ContinuousOn p (Ioi 0))
    (lim : Tendsto (fun i => b.star.loc.pt (b.star.U.H.loc (p i))) (𝓝[>] 0) (𝓝 x))
    (ne : x b.t ≠ 0) :
    (fun i => (L.P (p i)).val) =O[𝓝[>] 0] (fun i => (1 + ‖z i‖)^2) ∧
    (fun i => (L.P (p i))⁻¹.val) =O[𝓝[>] 0] (fun i => (1 + ‖z i‖)^2) := by
  obtain ⟨x,rfl⟩ : x ∈ range b.star.loc.pt := by rw [b.star.range_pt]; exact ne
  have basis := nhdsGT_basis_Ioc_of_exists_gt ⟨(1:I), zero_lt_one⟩
  have := basis.neBot_iff.mpr (fun h => nonempty_Ioc.mpr h)
  obtain ⟨s,_,hs⟩ := mark_tendsto (a := p) (by
      intro t m
      obtain ⟨u,hu,e⟩ := basis.mem_iff.mp m
      exact ⟨_,basis.mem_of_mem hu,isPreconnected_Ioc,e⟩)
    (eventually_nhdsWithin_of_forall (isOpen_Ioi.continuousOn_iff.mp hp))
    (b.star.openImm.isOpenEmbedding.tendsto_nhds_iff.mpr lim)
  have ht := (h.cont.tendsto s).comp hs
  have hb : (fun _ => (1 : ℝ)) =O[𝓝[>] (0 : I)] (fun i => (1 + ‖z i‖)^2) := by
    refine isBigO_of_le _ fun i => ?_
    rw [norm_one, Real.norm_of_nonneg (sq_nonneg _)]
    exact one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  exact ⟨(((Units.continuous_val.tendsto _).comp ht).isBigO_one ℝ).trans hb,
    (((Units.continuous_val.tendsto _).comp ht.inv).isBigO_one ℝ).trans hb⟩

variable {y : S.Aˣ} {c : S.E} {f₁ f₂ : Pass b.star.U.H (line S.E).H}

/-- Both ratios use the very same exponential, including when the
supplied logarithm is only asymptotic. -/
theorem ratios (m : Maps y c b f₁ f₂)
    (lim : Tendsto (fun i => b.star.loc.pt (b.star.U.H.loc (p i))) (𝓝[>] 0) (𝓝 x))
    (hx : x b.t = 0)
    (rat : Tendsto (fun i => Puiseux.q (z i) / b.star.U.H.eval (p i) (b.star.loc.ψ b.t))
      (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun i => Puiseux.q (z i)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun i => coord (f₁.lift (p i)) / Puiseux.q (z i)) (𝓝[>] 0) (𝓝 (c : ℂ)) ∧
    Tendsto (fun i => coord (f₂.lift (p i)) / Puiseux.q (z i)) (𝓝[>] 0)
      (𝓝 ((c : ℂ) * x (b.x.ψ y))) := by
  let q i := Puiseux.q (z i)
  let r i := b.star.U.H.eval (p i)
  let w i := r i (b.star.loc.ψ b.t)
  let u := b.x.ψ y
  let d := 1 + (u-1)*b.t
  let v := algebraMap S.E b.Y.A c * b.t
  have eval (t : b.Y.A) : Tendsto (fun i => r i (b.star.loc.ψ t)) (𝓝[>] 0) (𝓝 (x t)) :=
    ((Sol.continuous_apply t).tendsto x).comp lim
  have wn (i) : w i ≠ 0 := (b.star.inlet.unit.map (r i)).ne_zero
  have wd : x d = 1 := by
    change x.toRingHom (1 + (u-1)*b.t) = 1
    rw [map_add, map_one, map_mul, show x.toRingHom b.t = 0 from hx, mul_zero, add_zero]
  have hq := rat.mul (eval b.t)
  rw [hx,mul_zero] at hq
  have hw : Tendsto (fun i => w i / q i) (𝓝[>] 0) (𝓝 1) := by
    simpa only [inv_div, inv_one] using rat.inv₀ one_ne_zero
  have hv : Tendsto (fun i => r i (b.star.loc.ψ v) / q i) (𝓝[>] 0) (𝓝 (c : ℂ)) := by
    have h := hw.const_mul (c : ℂ)
    rw [mul_one] at h
    refine h.congr fun i => ?_
    dsimp only [v]
    rw [map_mul, map_mul, mul_div_assoc]
    exact congrArg (fun k : ℂ => k * (w i / q i))
      ((b.star.loc.pt (b.star.U.H.loc (p i))).commutes c).symm
  obtain ⟨hd,_,_,h₁,h₂⟩ := m
  refine ⟨hq.congr fun i => div_mul_cancel₀ _ (wn i), ?_, ?_⟩
  · refine hv.congr fun i => ?_
    rw [coord, f₁.eval_lift, RingHom.comp_apply, h₁]
  · have ht := (hv.mul (eval u)).div (eval d) (by rw [wd]; exact one_ne_zero)
    rw [wd, div_one] at ht
    refine ht.congr fun i => ?_
    have e : coord (f₂.lift (p i)) * r i (b.star.loc.ψ d) =
        r i (b.star.loc.ψ v) * r i (b.star.loc.ψ u) := by
      rw [coord, f₂.eval_lift, RingHom.comp_apply]
      change r i _ * _ = _
      rw [← map_mul, h₂, map_mul, map_mul]
    rw [Pi.div_apply, ← mul_div_right_comm, ← e, div_right_comm, mul_div_cancel_right₀ _
      ((hd.map b.star.loc.ψ).map (r i)).ne_zero]

end SectionConjecture.LogBound.LegendreTest
