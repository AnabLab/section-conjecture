import SectionConjecture.LogBound.PlaneAnchor.LegReadings
import SectionConjecture.LogBound.PlaneAnchor.RegularLeg
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Analytic extensions on the prescribed lifts of the test polygon

Every abscissa on a leg avoids the branch values, including the endpoints.
The extension of the ordinate agrees with the chosen sheet on the closed leg.
-/

set_option autoImplicit false
noncomputable section

attribute [local fun_prop] analyticAt_fst analyticAt_snd

namespace SectionConjecture.LogBound.PlaneAnchor.Comb.Vertical

open Filter Topology Polynomial
open scoped unitInterval

variable {T : Type} [TopologicalSpace T] {m d : ℕ} {c : ℝ} {V : Vertical T m d}
  {i : Fin m} {k : Fin 7}

/-- Simplicity at a specified sheet follows from the same derivative resultant
as the count of sheets. -/
theorem simple_sheet (q : V.Tests c) (z : q.Curve) :
    (V.P (q.val.1, q.abscissa z.val.1)).derivative.eval z.val.2 ≠ 0 := by
  let t := (q.val.1, q.abscissa z.val.1)
  have nz : (V.P t).resultant (V.P t).derivative d (d - 1) ≠ 0 :=
    (V.eval t).symm.trans_ne (q.regular z.val.1)
  have h := Polynomial.resultant_eq_prod_eval (V.P t) (V.P t).derivative (d - 1)
    (by simpa only [V.deg] using Polynomial.natDegree_derivative_le (V.P t)) (IsAlgClosed.splits _)
  rw [V.deg] at h
  have mem := (Polynomial.mem_roots (V.monic t).ne_zero).mpr
    (show (V.P t).IsRoot z.val.2 from z.property)
  intro he
  exact nz (h.trans (by rw [Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨_, mem, he⟩), mul_zero]))

omit [TopologicalSpace T] in
private lemma segment (q : Data T m d) (i : Fin m) (k : Fin 7) (u : ℝ) :
    testLeg q i k u = testLeg q i k 0 + u * testSpeed q i k := by
  rcases q with ⟨x, z, a, R, r, y⟩
  simp only [testLeg, testSpeed, leg, Complex.ofReal_zero]
  ring

omit [TopologicalSpace T] in
theorem speed_at (q : Data T m d) (i : Fin m) (k : Fin 7) (u : ℝ) :
    HasDerivAt (testLeg q i k) (testSpeed q i k) u := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := by
    simpa using! Complex.ofRealCLM.hasDerivAt (x := u)
  rw [funext (segment q i k)]
  simpa only [one_mul] using (h.mul_const (testSpeed q i k)).const_add (testLeg q i k 0)

/-- The same analytic root at each point, with extensions at the endpoints. -/
theorem Lift.germ (l : Lift V c i k)
    (ha : ∀ t z, AnalyticAt ℂ (fun p : ℂ × ℂ => V.equation (t, p)) z) :
    let a := testLeg l.q.val i k
    let t := l.q.val.1
    ∃ w : ℝ → ℂ, Set.EqOn w (ordinate l.p) (Set.Icc 0 1) ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℝ w u ∧ AnalyticAt ℝ a u ∧
        (∀ᶠ r : ℝ in 𝓝 u, V.equation (t, a r, w r) = 0) ∧
        (V.P (t, a u)).derivative.eval (w u) ≠ 0 := by
  let a := testLeg l.q.val i k
  let t := l.q.val.1
  let b : ℂ → ℂ := fun z => a 0 + z * testSpeed l.q.val i k
  have eq (u : ℝ) : b u = a u := (segment _ _ _ u).symm
  have reg (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      V.equation (t, b u, ordinate l.p u) = 0 ∧
      (V.P (t, b u)).derivative.eval (ordinate l.p u) ≠ 0 := by
    rw [eq, show a u = l.q.abscissa (l.q.project (l.p ⟨u, hu⟩)) from
      (l.projects ⟨u, hu⟩).symm, ordinate, Set.projIcc_of_mem _ hu]
    exact ⟨(l.p ⟨u, hu⟩).property, simple_sheet l.q _⟩
  obtain ⟨w, ew, hw⟩ := regular_leg
    (fun z => V.equation (t, b z.1, z.2)) (ordinate l.p)
    (by unfold ordinate; fun_prop)
    (fun u _ => (ha t _).comp (f := fun z : ℂ × ℂ => (b z.1, z.2)) (by unfold b; fun_prop))
    (fun u h => (reg u h).1) (by
      intro u h
      change deriv (fun z => (V.P (t, b u)).eval z) _ ≠ 0
      rw [Polynomial.deriv]
      exact (reg u h).2)
  refine ⟨w, ew, fun u h => ⟨(hw u h).1, ?_, ?_, ?_⟩⟩
  · change AnalyticAt ℝ a u
    rw [← funext eq]
    exact analyticAt_const.add ((Complex.ofRealCLM.analyticAt u).mul analyticAt_const)
  · exact (hw u h).2.mono fun r hr => by
      change V.equation (t, a r, w r) = 0
      rw [← eq]
      exact hr
  · change (V.P (t, a u)).derivative.eval (w u) ≠ 0
    rw [← eq, ew h]
    exact (reg u h).2

end SectionConjecture.LogBound.PlaneAnchor.Comb.Vertical
