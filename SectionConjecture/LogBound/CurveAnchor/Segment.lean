import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Meridian
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Setting

/-!
# Interpolating two logarithms approaching the cusp

A whole segment stays above any prescribed height once both
endpoints do. Consequently the exponential of the interpolation
is jointly continuous at the boundary after setting it to zero,
without any restriction on the real parts.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open Filter Set
open scoped unitInterval Topology

/-- Linear interpolation in the logarithm plane. -/
def blend (i : I) (a b : ℂ) : ℂ := (1 - (i : ℝ)) • a + (i : ℝ) • b

@[simp] lemma blend_zero (a b : ℂ) : blend 0 a b = a := by simp [blend]
@[simp] lemma blend_one (a b : ℂ) : blend 1 a b = b := by simp [blend]

@[fun_prop] lemma continuous_blend : Continuous (fun p : I × ℂ × ℂ => blend p.1 p.2.1 p.2.2) := by
  unfold blend
  fun_prop

variable {a b : I → ℂ}

/-- Any eventual property on a high half-plane holds eventually
for the whole segment, with one cutoff for all its points. -/
theorem high_blend (ha : Tendsto a (𝓝[>] 0) high) (hb : Tendsto b (𝓝[>] 0) high)
    {P : ℂ → Prop} (h : ∀ᶠ z in high, P z) :
    ∀ᶠ j in 𝓝[>] (0 : I), ∀ i : I, P (blend i (a j) (b j)) := by
  obtain ⟨r,_,hr⟩ := high_basis.eventually_iff.mp h
  have H : {z : ℂ | r < z.im} ∈ high := high_basis.mem_of_mem trivial
  filter_upwards [ha.eventually H, hb.eventually H] with j aj bj i
  exact hr ((convex_halfSpace_im_gt r) aj bj (sub_nonneg.mpr i.2.2) i.2.1 (sub_add_cancel _ _))

/-- Exponentiate the segment with zero boundary value. -/
def diskSegment (a b : I → ℂ) (i j : I) : ℂ :=
  if j = 0 then 0 else Puiseux.q (blend i (a j) (b j))

private lemma interior (ca : ContinuousOn a (Ioi 0)) (cb : ContinuousOn b (Ioi 0)) :
    ContinuousOn (fun p : I × I => diskSegment a b p.1 p.2) {v | 0 < v.2} := by
  let w (v : I × I) := (v.1, a v.2, b v.2)
  have cw : ContinuousOn w {v | 0 < v.2} :=
    continuous_fst.continuousOn.prodMk
      ((ca.comp continuous_snd.continuousOn (fun _ hv => hv)).prodMk
       (cb.comp continuous_snd.continuousOn (fun _ hv => hv)))
  apply ((Puiseux.continuous_q.comp continuous_blend).comp_continuousOn cw).congr
  intro v hv
  simp [diskSegment, (show v.2 ≠ 0 from ne_of_gt hv), w]

/-- Continuity includes all points of the closed edge at ray time zero. -/
theorem diskSegment_cont (ha : Tendsto a (𝓝[>] 0) high) (hb : Tendsto b (𝓝[>] 0) high)
    (ca : ContinuousOn a (Ioi 0)) (cb : ContinuousOn b (Ioi 0)) :
    Continuous (fun p : I × I => diskSegment a b p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨i,j⟩
  rcases eq_or_lt_of_le (show (0 : I) ≤ j from bot_le) with h | h
  · subst j
    have lim : Tendsto Puiseux.q high (𝓝 0) :=
      (tendsto_q.mono_right nhdsWithin_le_nhds).congr (fun z => q_eq_exp z)
    change Tendsto _ _ (𝓝 (diskSegment a b i 0))
    rw [show diskSegment a b i 0 = 0 by simp [diskSegment]]
    apply tendsto_def.mpr
    intro s hs
    have hu := high_blend ha hb (lim.eventually (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ s from hs))
    have H := continuous_snd.continuousAt (x := (i, (0 : I))) |>.tendsto.eventually
      (eventually_nhdsWithin_iff.mp hu)
    filter_upwards [H] with v hv
    change diskSegment a b v.1 v.2 ∈ s
    rcases eq_or_lt_of_le (show (0 : I) ≤ v.2 from bot_le) with h' | h'
    · simpa only [diskSegment, ← h', ↓reduceIte] using mem_of_mem_nhds hs
    simpa [diskSegment, h'.ne'] using hv h' v.1
  exact (interior ca cb).continuousAt (continuous_snd.continuousAt.eventually
    (isOpen_Ioi.mem_nhds h))

end SectionConjecture.LogBound.CurveAnchor
