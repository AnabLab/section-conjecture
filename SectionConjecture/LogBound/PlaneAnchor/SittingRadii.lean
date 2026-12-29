import SectionConjecture.LogBound.PlaneAnchor.SmoothClock
import SectionConjecture.LogBound.PlaneAnchor.BranchParameters
import OAI.NumberTheory.Transcendence.Curves.Integrals.Piecewise

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence Analytic Filter Topology

/-- A path given on the unit interval by a formula that is smooth on all of `ℝ` and constant
before time `1 / 4` and after time `3 / 4` sits at both ends. -/
private lemma sits_of_formula {J : Type} [TopologicalSpace J] [Plots J] {x y : J}
    (p : Path x y) (f : ℝ → J) (hf : ∀ t, SmoothAt f t) (hp : ∀ t : unitInterval, p t = f t)
    (h0 : ∀ t : ℝ, t ≤ 1 / 4 → f t = x) (h1 : ∀ t : ℝ, 3 / 4 ≤ t → f t = y) :
    Curves.Sits p := by
  obtain rfl : p.extend = f := by
    funext t
    rcases le_or_gt t 0 with ht | ht
    · rw [p.extend_of_le_zero ht, h0 t (by linarith)]
    rcases le_or_gt 1 t with ht' | ht'
    · rw [p.extend_of_one_le ht', h1 t (by linarith)]
    rw [p.extend_apply ⟨ht.le, ht'.le⟩, hp]
  exact ⟨hf, (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)).mono fun t ht => h0 t ht.le,
    (lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)).mono fun t ht => h1 t ht.le⟩

/-- C2.5 and C2.16 of #2721, trperiod, Lemma `lem:gen`.
Use precisely the clock of the two lifted halves of a crossing.
Both orientations of the radial arc have sitting instants. -/
theorem sitting_radii {J : Type} [TopologicalSpace J] [Plots J]
    {S : Set J} [Finite S] (b : S → ℂ → J)
    (center : ∀ i : S, b i 0 = i.val) (germ : ∀ i, HolIsoAt (b i) 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i : S, ∃ p : Path i.val (b i r),
      Curves.Sits p ∧ Curves.Sits p.symm ∧
      ∀ t : unitInterval, p t = b i (r * (Clock.param (t : ℝ) : ℂ)) ∧
        p.symm t = b i (r * (Clock.param (1 - (t : ℝ)) : ℂ)) := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp (germ i).holAt.eventually
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hin (s : ℝ) : dist ((r : ℂ) * (Clock.param s : ℂ)) 0 < ε := by
    have h1 := (Clock.mem s).1
    have h2 := (Clock.mem s).2
    rw [dist_zero_right, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hr.1.le h1)]
    nlinarith [hr.1, hr.2]
  have hsm (g : ℝ → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (t : ℝ) :
      SmoothAt (fun s => b i (r * (Clock.param (g s) : ℂ))) t :=
    (hb (hin (g t))).smoothAt.comp (f := fun s => (r : ℂ) * (Clock.param (g s) : ℂ))
      (smoothAt_of_contDiff
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (Clock.smooth.comp hg))))
  let f : ℝ → J := fun s => b i (r * (Clock.param s : ℂ))
  have cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun t => (hsm (fun s => s) contDiff_id t).continuousAt
  let p : Path i.val (b i r) :=
    { toFun := fun t => f t
      continuous_toFun := cont.comp continuous_subtype_val
      source' := by simp [f, center]
      target' := by simp [f] }
  have hsymm (t : unitInterval) : p.symm t = b i (r * (Clock.param (1 - (t : ℝ)) : ℂ)) := by
    change f ((unitInterval.symm t : unitInterval) : ℝ) = _
    rw [unitInterval.coe_symm_eq]
  refine ⟨p, sits_of_formula p f (hsm (fun s => s) contDiff_id) (fun t => rfl) ?_ ?_,
    sits_of_formula p.symm (fun s => b i (r * (Clock.param (1 - s) : ℂ)))
      (hsm (fun s => 1 - s) (contDiff_const.sub contDiff_id)) hsymm ?_ ?_,
    fun t => ⟨rfl, hsymm t⟩⟩
  · intro t ht
    simp [f, Clock.left ht, center]
  · intro t ht
    simp [f, Clock.right ht]
  · intro t ht
    simp [Clock.right (show 3 / 4 ≤ 1 - t by linarith)]
  · intro t ht
    simp [Clock.left (show 1 - t ≤ 1 / 4 by linarith), center]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
