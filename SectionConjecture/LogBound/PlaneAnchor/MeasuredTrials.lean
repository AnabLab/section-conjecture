import SectionConjecture.LogBound.PlaneAnchor.NormalizedPolar
import SectionConjecture.LogBound.PlaneAnchor.PlaneEmbedding
import SectionConjecture.LogBound.PlaneAnchor.PlaneEvaluation
import SectionConjecture.LogBound.PlaneAnchor.PlaneGenerators
import SectionConjecture.LogBound.PlaneAnchor.PlaneSolutions
import SectionConjecture.LogBound.PlaneAnchor.ProjectedPeriods
import SectionConjecture.LogBound.PlaneAnchor.SheetReadings

/-!
# Growth trials for the actual marked period matrix

Choose the coordinates of each affine chart once. On any good direction
the chart is read at exactly the same points in the shifted coordinates.
The growth bound is for the matrix defined by the original loops.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open AlgebraicGeometry PSpace MvPolynomial
open OAI.NumberTheory.Transcendence Geo PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open PlaneAnchor PlaneAnchor.Comb

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] (P : MarkedPlane H n)
  (F : MvPolynomial (Fin 2) H.A)

/-- Geometry of the two integration coordinates before choosing a projection. -/
structure Presentation where
  aff : IsAffine P.V.X
  gen : Function.Surjective (eval₂Hom (Sp.adj P.V.π) ![P.x, P.y])
  ker : RingHom.ker (eval₂Hom (Sp.adj P.V.π) ![P.x, P.y]) = Ideal.span {F}
  xdir : P.p = planeEval P.V P.x P.y (pderiv 1 F)
  ydir : P.q = -planeEval P.V P.x P.y (pderiv 0 F)
  num : ∀ k, ∃ B, P.A k = planeEval P.V P.x P.y B
  project : ∀ t, ∃ j : C(P.X.pt (Sp.pt (H.eval t)), (PSpace (Fin 3)).pt ℂ),
    Function.Injective j ∧ Set.Finite {p | ¬ InChart (j p) 1} ∧
    (∀ p a b, Rep (j p) ![b, 1, a] → eval₂ (H.eval t) ![a, b] F = 0) ∧
    ∀ z : P.V.pt (Sp.pt (H.eval t)), Rep (j (P.j.an _ z))
      ![z.val.evalΓ P.y, 1, z.val.evalΓ P.x]

namespace Presentation

variable {P F} (D : Presentation P F)
  {d : ℕ} {T : Type} [TopologicalSpace T] (x : T → H.Mark) (l : H.A) (i : ℕ)
  (V : Vertical T (d * (d - 1)) d)
  (hV : V.P = (fun u => normalizedSlice l (shear (i : H.A) F) (H.eval (x u.1)) u.2))

include D hV in
/-- Put all tests on the same smooth open of the given marked model. -/
theorem charts (nz : ∀ t, H.eval (x t) l ≠ 0) :
    Nonempty (Vertical.SheetCharts P x V i) := by
  have := D.aff
  have emb := plane_embedding P.V P.x P.y D.gen
  choose j inj fin curve rep using D.project
  have eq (t : T) (a b : ℂ) : V.equation (t, a, b) =
      (H.eval (x t) l)⁻¹ * eval₂ (H.eval (x t)) ![a - i * b, b] F := by
    rw [Vertical.equation, hV]
    simpa only [map_natCast] using normalized_eval l i F (H.eval (x t)) a b
  have atPoint (t : T) (z : ℂ × ℂ) :
      z ∈ {u | eval₂ (H.eval (x t)) ![u.1, u.2] F = 0} ↔
        ∃ v : P.V.pt (Sp.pt (H.eval (x t))), v.val.evalΓ P.x = z.1 ∧ v.val.evalΓ P.y = z.2 := by
    simpa only [Set.mem_ofPred_eq, Sp.toRingHom_pt] using
      plane_solutions P.V P.x P.y F D.gen D.ker (Sp.pt (H.eval (x t))) z.1 z.2
  choose e coord using fun t => locus_chart (P.cart (x t)) (P.loops (x t)).h
    P.x P.y emb _ (atPoint t)
  let g (t : T) : C({z : ℂ × ℂ // V.equation (t, z) = 0},
      {u : ℂ × ℂ // eval₂ (H.eval (x t)) ![u.1, u.2] F = 0}) :=
    ⟨fun z => ⟨(z.val.1 - i * z.val.2, z.val.2), (mul_eq_zero.mp
      ((eq t _ _).symm.trans z.property)).resolve_left (inv_ne_zero (nz t))⟩, by fun_prop⟩
  refine ⟨⟨emb, fun t => ⟨e t ∘ g t, (e t).continuous.comp (g t).continuous⟩,
    fun t z => Prod.mk.inj (coord t (g t z)), fun t => j (x t), fun t => inj (x t),
    fun t => fin (x t), ?_, ?_⟩⟩
  · intro t p u v hv
    rw [eq, add_sub_cancel_right, curve (x t) p u v hv, mul_zero]
  intro t z
  let y := (P.cart (x t)).ptHomeo (P.loops (x t)).h (e t (g t z))
  have co : (y.val.evalΓ P.x, y.val.evalΓ P.y) = (z.val.1 - i * z.val.2, z.val.2) :=
    coord t (g t z)
  obtain ⟨hx, hy⟩ := Prod.mk.inj co
  exact hx ▸ hy ▸ rep (x t) y

include D in
/-- Every choice of semialgebraic marks admits common spanning period tests. -/
theorem trials [Comparison] [GeometricPeriods.Tin] [Smooth P.X.π]
    (dim : ∀ p, P.X.π.rdim p = 1)
    (L : Polynomial H.A) (hd : 3 ≤ d) (reg : ∀ s, RegularSlice L F d s)
    (h : ∀ s, IsUnit (P.matrix s))
    {X : Type} [SACoord X] [TopologicalSpace X] [SASpace Set.univ X]
    (y : X → H.Mark) (cy : Continuous y) (sy : SemialgebraicMark y)
    (g : Growth X) (hy : g.marks y) :
    Nonempty (Trials g (fun t => (h (y t)).unit)) := by
  refine projected_periods L F hd reg (fun s => (h s).unit) ?_ y cy sy g hy
  intro T _ _ _ x cx _ g hx i l Q nl pay V hV paid branch equation
  obtain ⟨A⟩ := D.charts x l i V hV nl
  have := D.aff
  have gen (t : T) := plane_generators (H.eval (x t)) (P.cart (x t)) P.x P.y D.gen
  refine paid.trials branch equation (fun t => (h (x t)).unit) ?_
  intro c hc _
  refine ⟨A.classes, A.independent dim, A.moving cx, ?_⟩
  intro k
  obtain ⟨B, hB⟩ := D.num k
  obtain ⟨J, fin, a, r, b, cost, num⟩ :=
    paid_numerator (fun t => H.eval (x t)) hx l i pay B
  refine A.column ?_ (fun t => (gen t).1) (fun t => (gen t).2)
    k (fun t => (H.eval (x t) l)⁻¹) (fun t => inv_ne_zero (nl t)) ?_ a r b cost ?_
  · intro t z
    unfold Vertical.equation
    rw [hV]
    exact normalized_analytic l i F (H.eval (x t)) z
  · intro t u
    let a := P.atFibre (x t) P.x u
    let b := P.atFibre (x t) P.y u
    have ev (G) := eval_plane_cart (P.cart (x t)) (P.loops (x t)).h P.x P.y u G
    dsimp only [atFibre]
    rw [D.xdir, D.ydir, map_neg, map_neg, ev, ev, hV]
    simpa only [map_natCast] using! normalized_polar l i F (H.eval (x t)) a b
  · intro t u
    have e := num t (P.atFibre (x t) P.x u + i * P.atFibre (x t) P.y u) (P.atFibre (x t) P.y u)
    simp only [map_natCast, add_sub_cancel_right] at e
    dsimp only [atFibre]
    rw [hB, eval_plane_cart (P.cart (x t)) (P.loops (x t)).h]
    exact e

end Presentation

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
