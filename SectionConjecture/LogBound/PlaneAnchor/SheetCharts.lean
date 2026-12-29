import SectionConjecture.LogBound.PlaneAnchor.CountableRead
import SectionConjecture.LogBound.PlaneAnchor.LocusChart
import SectionConjecture.LogBound.PlaneAnchor.MeasuredPaths
import SectionConjecture.LogBound.PlaneAnchor.ShearedChart
import SectionConjecture.LogBound.PlaneAnchor.SurfaceMark
import SectionConjecture.LogBound.PlaneAnchor.VerticalSheets

/-!
# Reading a single marking on the rotating punctured lines

The abscissa is rotated only on the individual fibres. Use the original
coordinates on the surface of a path of tests, so the charts on these
fibres need not have been chosen continuously.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb.Vertical

open AlgebraicGeometry PSpace PlaneTest Topology
open OAI.NumberTheory.Transcendence Analytic Geo Betti PeriodBounds MarkedSystems GeometricFamilies
open scoped unitInterval

variable {T : Type} [TopologicalSpace T] {m d : ℕ} {c : ℝ} {H : Hall} {n : Type}
  [DecidableEq n] [Fintype n] (P : MarkedPlane H n) (x : T → H.Mark) (V : Vertical T m d)

/-- All the coordinates refer to the given affine open of the marked plane.
The complete fibre has only finitely many points at infinity. -/
structure SheetCharts (s : ℂ) where
  emb : IsEmbedding (fun u : P.V.X.pt ℂ => (P.V.π.pt u, u.evalΓ P.x, u.evalΓ P.y))
  place : ∀ t, C({z : ℂ × ℂ // V.equation (t, z) = 0}, (P.loops (x t)).Y.ratPt)
  read : ∀ t z, P.atFibre (x t) P.x (place t z) = z.val.1 - s * z.val.2 ∧
    P.atFibre (x t) P.y (place t z) = z.val.2
  j : ∀ t, C(P.X.pt (Sp.pt (H.eval (x t))), (PSpace (Fin 3)).pt ℂ)
  inj : ∀ t, Function.Injective (j t)
  inf : ∀ t, Set.Finite {p | ¬ InChart (j t p) 1}
  curve : ∀ t p u v, Rep (j t p) ![v, 1, u] → V.equation (t, u + s * v, v) = 0
  rep : ∀ t z, Rep (j t (P.toFull (x t) (place t z)))
    ![z.val.2, 1, z.val.1 - s * z.val.2]

namespace SheetCharts

variable {P x V} {s : ℂ} (A : SheetCharts P x V s)

/-- Use the actual rotated coordinate when restricting to a single test. -/
def affine (q : V.Tests c) : C(q.Curve, (P.loops (x q.val.1)).Y.ratPt) :=
  (A.place q.val.1).comp ⟨fun z => ⟨(q.abscissa z.val.1, z.val.2), z.property⟩,
    by unfold Label.abscissa; fun_prop⟩

/-- The same complexified marking, restricted to a single test. -/
def classes (q : V.Tests c) (i : n) : cohom ℂ q.Curve 1 :=
  (pull ℂ ((P.toFull (x q.val.1)).comp (A.affine q))).H 1 (P.fullClass (x q.val.1) i)

theorem independent [Cell.HBFinite] [Smooth P.X.π] (hd : ∀ p, P.X.π.rdim p = 1)
    (q : V.Tests c) : LinearIndependent ℂ (A.classes q) := by
  let t := q.val.1
  let f := (P.toFull (x t)).comp (A.affine q)
  have hr : q.val.2.2.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [q.property.2.2.1]; simp)
  obtain ⟨ind, fin⟩ := sheared_chart (A.j t) (A.inj t) (A.inf t) s _ (star_ne_zero.mpr hr)
    (fun z => V.P (t, z)) (fun z => (V.monic _).ne_zero) (A.curve t) _
    (Set.finite_range q.holes) f (fun z => A.rep t _)
  have dim (u : P.X.pt (Sp.pt (H.eval (x t)))) : 0 < cdim u := by
    rw [P.X.π.cdim_an, hd]
    exact zero_lt_one
  have hb := (cast_basis (P.m.b (x t))).linearIndependent
  have hc := hb.map' (Cell.singleB _ ℂ 1 P.X).toLinearMap
    (LinearMap.ker_eq_bot.mpr (Cell.singleB _ ℂ 1 P.X).injective)
  exact hc.map' (pullH ℂ f 1) (LinearMap.ker_eq_bot.mpr (countable_read dim f ind fin.countable))

/-- Common classes on the entire path of tests in the given marking. -/
theorem moving (cx : Continuous x) (a : C(I, V.Tests c)) :
    ∃ w : n → cohom ℂ (Label.Surface a) 1, ∀ t k,
      A.classes (a t) k = (pull ℂ (Label.includeAt a t)).H 1 (w k) := by
  let time : C(Label.Surface a, I) := ⟨fun u => u.val.1.val.1, by fun_prop⟩
  let b : C(I, H.Mark) := ⟨fun t => x (a t).val.1, by fun_prop⟩
  let u (z : Label.Surface a) : P.V.pt (Sp.pt (H.eval (b (time z)))) :=
    (P.cart _).ptHomeo (P.loops _).h
      (A.place _ ⟨(z.val.1.val.2, z.val.2), z.property⟩)
  have cont : Continuous fun z => (u z).val := by
    apply continuous_plane_points P.x P.y A.emb
    · exact (H.seat.continuous.comp (H.loc.continuous.comp
        (b.continuous.comp time.continuous))).congr fun z => (u z).property.symm
    · have h : Continuous fun z : Label.Surface a => z.val.1.val.2 - s * z.val.2 := by fun_prop
      exact h.congr fun z => (A.read _ ⟨_, z.property⟩).1.symm
    · have h : Continuous fun z : Label.Surface a => z.val.2 := by fun_prop
      exact h.congr fun z => (A.read _ ⟨_, z.property⟩).2.symm
  let F : C(Label.Surface a, P.X.X.pt ℂ) :=
    ⟨fun z => P.j.hom.pt (u z).val, by fun_prop⟩
  exact surface_mark P.m b time F (fun z => (P.j.an _ (u z)).property)
    (fun t => (a t).Curve) (Label.includeAt a)
    (fun t => (P.toFull _).comp (A.affine (a t))) (fun _ _ => rfl) (fun _ _ => rfl)

end SheetCharts

end SectionConjecture.LogBound.PlaneAnchor.Comb.Vertical
