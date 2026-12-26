import SectionConjecture.LogBound.PlaneAnchor.PencilCentre
import SectionConjecture.LogBound.PlaneAnchor.AxisAgreement
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Common tangent data for the nodal charts

The quadratic coefficients on the face agree as functions in both fibre
coordinates. Their values at the origin are determined by the Hessian.
Thus a single choice of root at the labelled node works for every free
coefficient and every choice of the nearby critical section.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Pencil

open Filter Topology

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ S] [FiniteDimensional ℂ G]
  {F : Pencil S G} {p : S} {a : S → ℂ × ℂ} {g : G}

/-- On the face the higher vertical terms are common as well as the tangent lines. -/
theorem Centre.second_face (C : F.Centre p a g) (T : F.Centre p a 0) (D : F.Nodal p a) :
    ∀ᶠ z in 𝓝 ((p, g), (0 : ℂ × ℂ)), ∀ v w,
      second C.translate ((z.1.1, z.1.2, 0), z.2) v w =
        second T.translate ((z.1.1, 0, 0), z.2) v w := by
  let P := fun t : S × G => (t.1, t.2, (0 : ℂ))
  let Q := fun t : S × G => (t.1, (0 : G), (0 : ℂ))
  refine second_agree (i₀ := (p,g)) (P := P) (Q := Q)
    (C.translate_analytic D) (T.translate_analytic D) (by unfold P; fun_prop)
    (by unfold Q; fun_prop) ?_
  have hs := continuous_fst.tendsto ((p,g), (0 : ℂ × ℂ))
  have ht := (continuous_fst.fst.prodMk (continuous_const (y := (0 : G)))).tendsto
    ((p,g), (0 : ℂ × ℂ))
  filter_upwards [hs.eventually C.translate_face, ht.eventually T.translate_face] with z h h'
  exact (h z.2).trans (h' z.2).symm

/-- Read the ordinary-node condition in the three actual coefficients. -/
theorem Centre.discriminant (C : F.Centre p a g) (D : F.Nodal p a) :
    let z := ((p, g, (0 : ℂ)), (0 : ℂ × ℂ))
    qc C.translate z ≠ 0 ∧
      qb C.translate z ^ 2 - 4 * qa C.translate z * qc C.translate z ≠ 0 := by
  intro z
  have ht := C.translate_analytic D
  have t : AnalyticAt ℂ (fun v : ℂ × ℂ => ((p, g, (0 : ℂ)), v)) 0 :=
    analyticAt_const.prod analyticAt_id
  have he := t.continuousAt.tendsto.eventually
    (quadratic_expansion ht (C.translate_critical D))
  let f := fun v => C.translate ((p, g, 0), v)
  have e : ordinary f := by
    rw [show f = (fun v => F.central (p, a p + v)) from
      funext C.translate_face.self_of_nhds]
    exact D.transverse
  obtain ⟨xx, yy, xy, yx⟩ := hessian_entries (f := f)
    ((analyticAt_qa ht).comp_of_eq t rfl) ((analyticAt_qb ht).comp_of_eq t rfl)
    ((analyticAt_qc ht).comp_of_eq t rfl) he
  unfold ordinary at e
  dsimp only at e
  rw [xx, yy, xy, yx] at e
  refine ⟨right_ne_zero_of_mul e.1, fun h => e.2 ?_⟩
  change 2 * qa C.translate z * (2 * qc C.translate z) -
    qb C.translate z * qb C.translate z = 0
  linear_combination -h

/-- Choose a root once, before choosing a direction. -/
theorem Nodal.common_root (D : F.Nodal p a) (C : ∀ g, F.Centre p a g) :
    ∃ r : ℂ, r ≠ 0 ∧ ∀ g,
      let f := (C g).translate
      let z := ((p, g, (0 : ℂ)), (0 : ℂ × ℂ))
      r ^ 2 = qb f z ^ 2 - 4 * qa f z * qc f z := by
  let f := (C 0).translate
  let z := ((p, (0 : G), (0 : ℂ)), (0 : ℂ × ℂ))
  let d := qb f z ^ 2 - 4 * qa f z * qc f z
  have hn : d ≠ 0 := ((C 0).discriminant D).2
  refine ⟨Complex.exp (Complex.log d / 2), Complex.exp_ne_zero _, fun g => ?_⟩
  have e : ∀ u v, second (C g).translate ((p, g, 0), 0) u v = second f z u v :=
    ((C g).second_face (C 0) D).self_of_nhds
  rw [pow_two, ← Complex.exp_add, add_halves, Complex.exp_log hn]
  simp only [qa, qb, qc, e]
  rfl

end SectionConjecture.LogBound.PlaneAnchor.Node.Pencil
