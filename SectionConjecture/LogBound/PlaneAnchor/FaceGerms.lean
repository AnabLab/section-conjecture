import SectionConjecture.LogBound.PlaneAnchor.CentredExpansions
import SectionConjecture.LogBound.PlaneAnchor.GermValues

/-!
# Comparing expansions along the whole central face

The two parameter origins need not agree. The restrictions of the two
families of densities to the face must agree as germs, together with the
initial logarithms and the restrictions of their exponentials.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology

variable {X : Type} [TopologicalSpace X] {x : X}

/-- Two continuous choices of logarithm with the same value at one point agree
there as germs as soon as their exponentials do. -/
theorem log_germ {l l' : X → ℂ}
    (hl : ContinuousAt l x) (hl' : ContinuousAt l' x) (h : l x = l' x)
    (he : ∀ᶠ t in 𝓝 x, Complex.exp (l t) = Complex.exp (l' t)) :
    ∀ᶠ t in 𝓝 x, l t = l' t := by
  have ht := (Complex.continuous_im.tendsto _).comp (hl.tendsto.sub hl'.tendsto)
  rw [h, sub_self, Complex.zero_im] at ht
  filter_upwards [he, ht.eventually (lt_mem_nhds (neg_lt_zero.mpr Real.pi_pos)),
    ht.eventually (gt_mem_nhds Real.pi_pos)] with t e h₁ h₂
  apply sub_eq_zero.mp
  apply Complex.exp_inj_of_neg_pi_lt_of_le_pi h₁ (le_of_lt h₂)
    (by simpa using Real.pi_pos) (by simpa using Real.pi_pos.le)
  rw [Complex.exp_sub, e, div_self (Complex.exp_ne_zero _), Complex.exp_zero]

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {ι : Type} [Fintype ι] {e : Y ≃L[ℂ] (ι → ℂ)}
    {p p' : Y} {f f' : Y × ℂ × ℂ → ℂ}

/-- Along a common face the finite parts and logarithmic coefficients agree
at every nearby parameter for the same cuts and the same choice of logarithm. -/
theorem Split.pulled_face (D : Split (pulled e p f)) (D' : Split (pulled e p' f'))
    {a b : ℂ} (ha : ‖a‖ < min D.r D'.r) (hb : ‖b‖ < min D.r D'.r)
    {u u' : X → Y} (hu : Tendsto u (𝓝 x) (𝓝 p)) (hu' : Tendsto u' (𝓝 x) (𝓝 p'))
    (he : ∀ᶠ t in 𝓝 (x, (0 : ℂ × ℂ)), f (u t.1, t.2) = f' (u' t.1, t.2)) :
    ∀ᶠ t in 𝓝 x, ∀ l : ℂ,
      D.finitePart (e (u t - p)) a b 0 l = D'.finitePart (e (u' t - p')) a b 0 l ∧
      D.slope (e (u t - p)) 0 = D'.slope (e (u' t - p')) 0 := by
  have small {v : X → Y} {q : Y} (hv : Tendsto v (𝓝 x) (𝓝 q)) {r : ℝ} (hr : 0 < r) :
      ∀ᶠ t in 𝓝 x, ‖e (v t - q)‖ < r := by
    have h := (e.continuous.tendsto _ |>.comp (hv.sub (tendsto_const_nhds (x := q)))).norm
    simpa using h.eventually (gt_mem_nhds (by simpa using hr : ‖e (q - q)‖ < r))
  rw [nhds_prod_eq] at he
  filter_upwards [small hu D.pos, small hu' D'.pos, he.curry] with t ht ht' heq
  have eq : ∀ᶠ z : ℂ × ℂ in 𝓝 0,
      pulled e p f (e (u t - p), z) = pulled e p' f' (e (u' t - p'), z) := by
    simpa only [pulled_apply] using heq
  intro l
  obtain ⟨h, h'⟩ := D.face_of_germ D' ht ht' ha hb eq l l
  exact ⟨sub_eq_zero.mp (by simpa only [sub_self, zero_mul] using h), h'⟩

end SectionConjecture.LogBound.PlaneAnchor.Node
