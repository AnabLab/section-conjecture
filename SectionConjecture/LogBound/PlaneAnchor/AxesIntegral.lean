import SectionConjecture.LogBound.PlaneAnchor.BranchPrimitive

/-!
# Integration through a nodal chart

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. Project the path to
each of the two axes separately. One projection is constant wherever
the other is away from the node. At the node the two evaluations agree.
This also covers a path with infinitely many visits to the node.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Metric Topology MeasureTheory Set MvPolynomial

private lemma axis_term {x y z : ℝ → Fin 2 → ℂ} {o : Fin 2 → ℂ} {t : ℝ}
    (h : ∀ᶠ s in 𝓝 t, (x s = z s ∧ y s = o) ∨ (y s = z s ∧ x s = o))
    (hy : ContinuousAt y t) (f : (Fin 2 → ℂ) → ℂ) (k : Fin 2) :
    f (z t) * deriv (fun s => x s k) t = f (x t) * deriv (fun s => x s k) t := by
  by_cases hz : x t = z t
  · rw [hz]
  have ne : y t ≠ o := by
    obtain h | h := h.self_of_nhds
    · exact (hz h.1).elim
    · exact fun e => hz (h.2.trans (e.symm.trans h.1))
  have flat : HasDerivAt (fun s => x s k) 0 t := by
    refine (hasDerivAt_const t (o k)).congr_of_eventuallyEq ?_
    filter_upwards [h, hy.eventually_ne ne] with s hs ns
    exact congrFun ((hs.resolve_left (fun e => ns e.2)).2) k
  rw [flat.deriv, mul_zero, mul_zero]

private lemma axes_add {x y z : ℝ → Fin 2 → ℂ} {o : Fin 2 → ℂ} {t : ℝ}
    (h : ∀ᶠ s in 𝓝 t, (x s = z s ∧ y s = o) ∨ (y s = z s ∧ x s = o))
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t)
    (f : (Fin 2 → ℂ) → ℂ) (k : Fin 2) :
    f (z t) * deriv (fun s => z s k) t =
      f (x t) * deriv (fun s => x s k) t + f (y t) * deriv (fun s => y s k) t := by
  have hd : HasDerivAt (fun s => z s k)
      (deriv (fun s => x s k) t + deriv (fun s => y s k) t) t := by
    refine (((differentiableAt_pi.mp hx k).hasDerivAt.add
      (differentiableAt_pi.mp hy k).hasDerivAt).sub_const (o k)).congr_of_eventuallyEq ?_
    filter_upwards [h] with s hs
    change z s k = x s k + y s k - o k
    rcases hs with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;> abel
  rw [hd.deriv, mul_add, axis_term h hy.continuousAt]
  exact congrArg (_ + ·) (axis_term (x := y) (y := x) (z := z) (o := o)
    (h.mono fun _ he => he.symm) hx.continuousAt f k)

/-- Evaluate an ordinary path integral in a union of two discs with
the same centre. Each axis parameter is zero off its own branch. -/
theorem axes_integral {P Q : MvPolynomial (Fin 2) ℂ}
    {X Y : ℂ → ℂ × ℂ} {U V : ℂ → ℂ} {r : ℝ} {a b : ℝ}
    (hX : AnalyticOnNhd ℂ X (ball 0 r)) (hY : AnalyticOnNhd ℂ Y (ball 0 r))
    (same : X 0 = Y 0)
    (hU : ∀ z ∈ ball 0 r, HasDerivAt U (branchForm P Q X z) z)
    (hV : ∀ z ∈ ball 0 r, HasDerivAt V (branchForm P Q Y z) z)
    {u v : ℝ → ℂ} (hu : ContDiffOn ℝ 1 u (uIcc a b)) (hv : ContDiffOn ℝ 1 v (uIcc a b))
    (mu : MapsTo u (uIcc a b) (ball 0 r)) (mv : MapsTo v (uIcc a b) (ball 0 r))
    {xy : ℝ → Fin 2 → ℂ} (he : ∀ t ∈ uIoo a b,
      (xy t = ![(X (u t)).1, (X (u t)).2] ∧ v t = 0) ∨
      (xy t = ![(Y (v t)).1, (Y (v t)).2] ∧ u t = 0)) :
    let f := fun t => eval (xy t) P * deriv (fun s => xy s 0) t +
      eval (xy t) Q * deriv (fun s => xy s 1) t
    IntervalIntegrable f volume a b ∧
      (∫ t in a..b, f t) = (U (u b) - U (u a)) + (V (v b) - V (v a)) := by
  intro f
  let x := fun t => ![(X (u t)).1, (X (u t)).2]
  let y := fun t => ![(Y (v t)).1, (Y (v t)).2]
  let o := ![(X 0).1, (X 0).2]
  let form := fun (w : ℝ → Fin 2 → ℂ) t =>
    eval (w t) P * deriv (fun s => w s 0) t + eval (w t) Q * deriv (fun s => w s 1) t
  obtain ⟨ix, ex⟩ := branch_integral (xy := x) hX hU hu mu (fun _ _ => rfl)
  obtain ⟨iy, ey⟩ := branch_integral (xy := y) hY hV hv mv (fun _ _ => rfl)
  have eq : EqOn f (fun t => form x t + form y t) (uIoo a b) := by
    intro t ht
    have h : ∀ᶠ s in 𝓝 t, (x s = xy s ∧ y s = o) ∨ (y s = xy s ∧ x s = o) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rcases he s hs with ⟨e, z⟩ | ⟨e, z⟩
      · exact .inl ⟨e.symm, by simp only [y, o, z, same]⟩
      · exact .inr ⟨e.symm, by simp only [x, o, z]⟩
    have at_t {Z : ℂ → ℂ × ℂ} {w : ℝ → ℂ}
        (hZ : AnalyticOnNhd ℂ Z (ball 0 r)) (hw : ContDiffOn ℝ 1 w (uIcc a b))
        (mw : MapsTo w (uIcc a b) (ball 0 r)) :
        DifferentiableAt ℝ (fun s => ![(Z (w s)).1, (Z (w s)).2]) t := by
      have ht' := Ioo_subset_Icc_self ht
      have dw := (hw.differentiableOn one_ne_zero t ht').differentiableAt (Icc_mem_nhds ht.1 ht.2)
      have dz := ((hZ _ (mw ht')).differentiableAt.restrictScalars ℝ).comp t dw
      apply differentiableAt_pi.mpr
      intro k
      fin_cases k
      · exact dz.fst
      · exact dz.snd
    have split := axes_add h (at_t hX hu mu) (at_t hY hv mv)
    dsimp only [f, form]
    rw [split (fun z => eval z P) 0, split (fun z => eval z Q) 1, add_add_add_comm]
  refine ⟨(ix.add iy).congr_uIoo eq.symm, ?_⟩
  rw [intervalIntegral.integral_congr_uIoo eq, intervalIntegral.integral_add ix iy, ex, ey]

end SectionConjecture.LogBound.PlaneAnchor.Node
