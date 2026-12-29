import SectionConjecture.LogBound.PlaneAnchor.FibreInverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open Filter Topology

/-- Keep the second fibre coordinate fixed in the two-coordinate inverse.
The Jacobian is then just the given derivative in the root variable. -/
private theorem leg_solution {F : ℂ × ℂ → ℂ} {y : ℝ → ℂ} {t : ℝ}
    (hy : ContinuousWithinAt y (Set.Icc 0 1) t)
    (ha : AnalyticAt ℂ F (t, y t)) (hz : F (t, y t) = 0)
    (hd : deriv (fun z => F (t, z)) (y t) ≠ 0)
    (roots : ∀ u ∈ Set.Icc (0 : ℝ) 1, F (u, y u) = 0) :
    ∃ g : ℝ → ℂ, AnalyticAt ℝ g t ∧
      (∀ᶠ u : ℝ in 𝓝 t, F (u, g u) = 0) ∧ g =ᶠ[𝓝[Set.Icc 0 1] t] y := by
  let z : ℂ × ℂ × ℂ := (t, y t, 0)
  let U (p : ℂ × ℂ × ℂ) := F (p.1, p.2.1)
  let V (p : ℂ × ℂ × ℂ) := p.2.2
  have hU : AnalyticAt ℂ U z :=
    ha.comp_of_eq (f := fun p : ℂ × ℂ × ℂ => (p.1, p.2.1))
      (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)) rfl
  have hV : AnalyticAt ℂ V z := analyticAt_snd.comp analyticAt_snd
  have h₁ : deriv (fun w => F (t, w)) (y t) = fderiv ℂ U z (0, 1, 0) := by
    have line : HasDerivAt (fun w : ℂ => ((t : ℂ), w, (0 : ℂ))) (0, 1, 0) (y t) :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
    exact (hU.differentiableAt.hasFDerivAt.comp_hasDerivAt _ line).deriv
  have h₂ : fderiv ℂ V z = _ :=
    (hasFDerivAt_snd.comp z hasFDerivAt_snd).fderiv
  have inj := Node.fibre_injective hU hV (by
    rw [← h₁, h₂]
    change _ * (1 : ℂ) - _ * 0 ≠ 0
    simpa using hd)
  obtain ⟨G, hG, left, right⟩ := Node.fibre_inverse (hU.prod hV) inj
  have val : (z.1, U z, V z) = ((t : ℂ), 0, 0) := Prod.ext rfl (Prod.ext hz rfl)
  rw [val] at hG right
  let a (u : ℝ) : ℂ × ℂ × ℂ := (u, 0, 0)
  have ha' : AnalyticAt ℝ a t :=
    (Complex.ofRealCLM.analyticAt t).prod (analyticAt_const.prod analyticAt_const)
  have realG : AnalyticAt ℝ G (t, 0, 0) := hG.restrictScalars
  refine ⟨fun u => (G (a u)).1, analyticAt_fst.comp (realG.comp_of_eq ha' rfl), ?_, ?_⟩
  · filter_upwards [ha'.continuousAt.tendsto.eventually right] with u hu
    exact congrArg Prod.fst hu
  · have near : Tendsto (fun u : ℝ => ((u : ℂ), y u, (0 : ℂ))) (𝓝[Set.Icc 0 1] t) (𝓝 z) :=
      (Complex.continuous_ofReal.continuousWithinAt.prodMk
        (hy.prodMk continuousWithinAt_const)).tendsto
    filter_upwards [near.eventually left, self_mem_nhdsWithin] with u hu hi
    change G (u, F (u, y u), 0) = (y u, 0) at hu
    rw [roots u hi] at hu
    exact congrArg Prod.fst hu

/-- A continuous choice of simple roots on a closed leg has analytic
extensions through its two endpoints, for the same equation. -/
theorem regular_leg (F : ℂ × ℂ → ℂ) (y : ℝ → ℂ)
    (hy : ContinuousOn y (Set.Icc 0 1))
    (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ F (t, y t))
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, F (t, y t) = 0)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv (fun z => F (t, z)) (y t) ≠ 0) :
    ∃ w : ℝ → ℂ, Set.EqOn w y (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℝ w t ∧ ∀ᶠ u : ℝ in 𝓝 t, F (u, w u) = 0 := by
  have local_solution (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :=
    leg_solution (hy t ht) (ha t ht) (hz t ht) (hd t ht) hz
  choose! g hg root agree using local_solution
  let w (u : ℝ) := if u < 0 then g 0 u else if 1 < u then g 1 u else y u
  have inside : Set.EqOn w y (Set.Icc 0 1) := by
    intro u hu
    simp [w, not_lt.mpr hu.1, not_lt.mpr hu.2]
  refine ⟨w, inside, fun t ht => ?_⟩
  have left : ∀ᶠ u in 𝓝 t, u < 0 → t = 0 := by
    rcases ht.1.eq_or_lt with h | h
    · exact .of_forall fun _ _ => h.symm
    · exact (lt_mem_nhds h).mono fun _ hu h' => (hu.not_gt h').elim
  have right : ∀ᶠ u in 𝓝 t, 1 < u → t = 1 := by
    rcases ht.2.eq_or_lt with h | h
    · exact .of_forall fun _ _ => h
    · exact (gt_mem_nhds h).mono fun _ hu h' => (hu.not_gt h').elim
  have eq : g t =ᶠ[𝓝 t] w := by
    filter_upwards [left, right, eventually_nhdsWithin_iff.mp (agree t ht)] with u hl hr he
    by_cases h : u < 0
    · simp [w, h, hl h]
    by_cases h' : 1 < u
    · simp [w, h, h', hr h']
    · have hu : u ∈ Set.Icc (0 : ℝ) 1 := ⟨not_lt.mp h, not_lt.mp h'⟩
      exact (he hu).trans (inside hu).symm
  refine ⟨(hg t ht).congr eq, ?_⟩
  filter_upwards [eq, root t ht] with u hu hr
  rwa [← hu]

end SectionConjecture.LogBound.PlaneAnchor.Comb
