import SectionConjecture.LogBound.PlaneAnchor.AnalyticPencil
import SectionConjecture.LogBound.PlaneAnchor.PencilModels
import SectionConjecture.LogBound.PlaneAnchor.Rechart

/-!
# Read the algebraic pencil in local analytic coordinates

Choose one base chart at the marking before reading any node.
The analytic equation at every point above that chart is the actual
fibre equation, including time zero and all the free coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry Filter Topology MvPolynomial
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi

variable {ι : Type} [Fintype ι] {H : Hall} {d : ℕ}

/-- Use the inverse of the chosen étale chart at the specified point. -/
theorem chart_reading {z : ι → H.A} (hz : Charted H.E z) (s : H.Pt) :
    let x := s ∘ z
    ∃ f : (ι → ℂ) → H.Pt, f x = s ∧
      (∀ a, AnalyticAt ℂ (fun t => f t a) x) ∧
      (∀ᶠ t in 𝓝 x, f t ∘ z = t) ∧ ∀ᶠ u : H.Pt in 𝓝 s, f (u ∘ z) = u := by
  intro x
  obtain ⟨f, hf, hl, hr⟩ := (hz.iso s).exists_inverse
  exact ⟨f, hl.self_of_nhds, fun a => ((Sol.regAt_apply _ a).comp hf).analyticAt, hr, hl⟩

variable {S : Type} {z : ι → H.A} {F : MvPolynomial (Option (Terms d)) H.A}

omit [Fintype ι] in
/-- Specialize the unscaled homogeneous equation, with the actual time
and all coefficient coordinates. -/
theorem pencil_read (P : PlaneChart (asAffine H) z F) (a b : Terms d → H.A)
    (e : S → H.A →+* ℂ) (s : S) (v : P.Y.A →+* ℂ)
    (he : ∀ r, v (P.x.ψ r) = e s r) (x y : ℂ) :
    eval ![y, 1, x] (form (v ∘ pencil P a b)) =
      (analyticPencil e a b).equation
        ((s, fun i => v (P.p (X (some i))), v (P.p (X none))), x, y) := by
  have c (r) : v (P.p (C r)) = e s r := by rw [← P.coeff]; exact he r
  simp only [Node.Pencil.equation, analyticPencil, form, map_sum, eval_monomial,
    Function.comp_apply, pencil, _root_.map_add, _root_.map_mul, _root_.map_pow,
    c, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- One choice of local base chart for every labelled node, with the
actual fibre equation in these coordinates and the same initial
variation on the entire free-coefficient face. -/
theorem local_pencil {N : Type} {a b : Terms d → H.A} {v : N → Fin 3 → H.A}
    (P : PlaneChart (asAffine H) z F) (hz : Charted H.E z)
    (hn : ∀ e : H.A →+* ℂ, NodalForm (e ∘ a) (fun i => e ∘ v i))
    (hu : ∀ i, IsUnit (eval (v i) (form b))) (s : H.Pt) :
    let x := s ∘ z
    ∃ f : (ι → ℂ) → H.Pt, f x = s ∧
      (∀ a, AnalyticAt ℂ (fun t => f t a) x) ∧
      (∀ᶠ t in 𝓝 x, f t ∘ z = t) ∧
      (∀ i, let G := analyticPencil (fun t => (f t).toRingHom) a b
            let c := fun t => (f t (v i 2), f t (v i 0))
            G.Nodal x c ∧ Nonempty (Node.Charts G x c)) ∧
      ∀ᶠ u : H.Pt in 𝓝 s, ∀ w : P.Y.H.Pt, P.x.pt w = u → ∀ r t : ℂ,
        eval ![t, 1, r] (form (w ∘ pencil P a b)) =
          (analyticPencil (fun y => (f y).toRingHom) a b).equation
            ((u ∘ z, fun i => w (P.p (X (some i))), w (P.p (X none))), r, t) := by
  intro x
  obtain ⟨f, start, hol, right, left⟩ := chart_reading hz s
  refine ⟨f, start, hol, right, fun i =>
    analytic_nodes (p := x) (fun t => (f t).toRingHom) hol a b v hn hu i, ?_⟩
  filter_upwards [left] with u h
  intro w hw r t
  apply pencil_read P a b (fun y => (f y).toRingHom) (u ∘ z) w.toRingHom
  intro c
  rw [h, ← hw]
  rfl

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
