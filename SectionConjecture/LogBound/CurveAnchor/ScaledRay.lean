import SectionConjecture.LogBound.CurveAnchor.ScaledLimit
import SectionConjecture.LogBound.CurveAnchor.LegendreComparison

/-!
# A logarithmic sector on a path with an asymptotic logarithm

The exponential of the given logarithm need only agree with the
parameter up to a factor tending to one. For each projection correct
by the logarithm of the actual ratio to the exponential. The ratio
tends to a nonzero number, and the corresponding marking change is
constant on a final interval.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LegendreTest

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily
open Filter Matrix CurveAnchor
open scoped unitInterval Topology Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {V : Panel 2 (line E).H Ix}

/-- Control the period and its inverse in the original marking.
The coordinate divided by the common exponential has a nonzero limit. -/
theorem along (F : Legendre.Frame V)
    (p : I → (line E).H.Mark) (hp : ContinuousOn p (Set.Ioi 0))
    (z : I → ℂ) (hz : ContinuousOn z (Set.Ioi 0)) (hq : Tendsto z (𝓝[>] 0) high)
    {d : ℂ} (hd : d ≠ 0)
    (lim : Tendsto (fun i => coord (p i) / Puiseux.q (z i)) (𝓝[>] 0) (𝓝 d)) :
    (∃ M, Tendsto (fun i => (z i)⁻¹ • (V.P (p i)).val) (𝓝[>] 0) (𝓝 M)) ∧
    (∃ M, Tendsto (fun i => (z i)⁻¹ • (V.P (p i))⁻¹.val) (𝓝[>] 0) (𝓝 M)) := by
  let u i := coord (p i) / Puiseux.q (z i)
  let c := Complex.log d
  let v i := z i + offset c (u i)
  have hc : d / Complex.exp c ∈ Complex.slitPlane := by
    rw [show Complex.exp c = d from Complex.exp_log hd, div_self hd]
    exact Complex.one_mem_slitPlane
  have hoff : Tendsto (fun i => offset c (u i)) (𝓝[>] 0) (𝓝 (offset c d)) :=
    (offset_cont c hc).tendsto.comp lim
  have eq (i) : Puiseux.q (v i) = coord (p i) := by
    have h : u i ≠ 0 := div_ne_zero (LegendreFamily.good _).1 (Puiseux.q_ne _)
    unfold v
    rw [Puiseux.q_add, q_offset _ h]
    exact mul_div_cancel₀ _ (Puiseux.q_ne _)
  have hv : Tendsto v (𝓝[>] 0) high := by
    apply high_of_q
    have qz : Tendsto (fun i => Puiseux.q (z i)) (𝓝[>] 0) (𝓝 0) :=
      ((tendsto_q.comp hq).mono_right nhdsWithin_le_nhds).congr fun i => q_eq_exp _
    have ht := lim.mul qz
    rw [mul_zero] at ht
    refine ht.congr fun i => ?_
    rw [eq, div_mul_cancel₀ _ (Puiseux.q_ne _)]
  have hp' : ∀ᶠ i in 𝓝[>] (0 : I), ContinuousAt p i :=
    eventually_nhdsWithin_of_forall (isOpen_Ioi.continuousOn_iff.mp hp)
  have cv : ∀ᶠ i in 𝓝[>] (0 : I), ContinuousAt (F.A.mark ∘ v) i := by
    have cu : ContinuousOn u (Set.Ioi 0) :=
      (((Sol.continuous_apply ((line E).X ())).comp (line E).H.loc.continuous).comp_continuousOn
        hp).div (Puiseux.continuous_q.comp_continuousOn hz) (fun _ _ => Puiseux.q_ne _)
    filter_upwards [hv.eventually F.A.cont,
      (lim.div_const (Complex.exp c)).eventually (Complex.isOpen_slitPlane.mem_nhds hc),
      self_mem_nhdsWithin] with i m h hi
    refine m.comp ((hz.continuousAt (isOpen_Ioi.mem_nhds hi)).add ?_)
    exact (offset_cont c (u := u i) h).comp (f := u) (cu.continuousAt (isOpen_Ioi.mem_nhds hi))
  obtain ⟨B,hB⟩ := final_shift V.toArithmeticSystem p (F.A.mark ∘ v) hp' cv
    ((hv.eventually F.coord_eq).mono fun i hi => loc_of_eq ((eq i).symm.trans hi.symm))
  refine scaled_period (fun i => V.P (p i)) (GeneralLinearGroup.map (algebraMap ℚ ℂ) B)
    F.A.N F.A.square (F.A.reg ∘ v) (C := F.A.C) (F.A.limit.comp hv) hq hoff ?_
  filter_upwards [hB, hv.eventually F.A.period] with i hi he
  obtain ⟨e,rfl⟩ := hi
  exact (congrArg Units.val (V.P_eq _ _ e)).symm.trans he

end SectionConjecture.LogBound.LegendreTest
