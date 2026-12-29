import SectionConjecture.LogBound.PlaneAnchor.CompleteReading
import SectionConjecture.LogBound.PlaneAnchor.PathColumn
import SectionConjecture.LogBound.PlaneAnchor.ShearDensity

/-!
# Projected paths on the fibre of the original period matrix

Represent each column once, using the same cartesian projection and the
same differential generator as the loops of the marked plane. All
projected paths may be tested against this common cochain.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Analytic Geo Betti PeriodBounds MarkedSystems
open scoped unitInterval

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] (P : MarkedPlane H n) (s : H.Mark)

/-- Read a regular function on the selected complex fibre. -/
def atFibre (a : Γ(P.V.X, ⊤)) (u : (P.loops s).Y.ratPt) : ℂ :=
  u.val.evalΓ ((P.cart s).hom.appTop.hom a)

/-- The original complex marking on the complete fibre. -/
def fullClass (i : n) : cohom ℂ (P.X.pt (Sp.pt (H.eval s))) 1 :=
  Cell.singleB _ ℂ 1 P.X ((Cell.single P.X).castB _ 1 ℚ ℂ (P.m.b s i))

/-- The map to the complete smooth fibre from the chart of integration. -/
def toFull : C((P.loops s).Y.ratPt, P.X.pt (Sp.pt (H.eval s))) :=
  (P.j.an _).comp ((P.cart s).an (P.loops s).h)

/-- The same representative measures every shear on this fibre. -/
theorem measured_paths [Comparison] (k : n) :
    let Y := (P.loops s).Y.ratPt
    let r := P.atFibre s
    ∃ z : (cochain ℂ Y).E 1, (cochain ℂ Y).Cycle z ∧
      (cochain ℂ Y).cl z = ∑ i, P.matrix s i k •
        (pull ℂ (P.toFull s)).H 1 (P.fullClass s i) ∧
      ∀ {x y : Y} (p : Path x y) (f : ℝ → Y), SmoothOn f (Set.Icc 0 1) →
        (∀ u : I, f u = p u) → ∀ a v : ℂ,
        (∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (r P.x ∘ f) t ∧
          DifferentiableAt ℝ (r P.y ∘ f) t ∧
          HasDerivAt (fun u => r P.x (f u) + a * r P.y (f u)) v t ∧
          r P.p (f t) + a * r P.q (f t) ≠ 0) →
        pathEval p z = ∫ t in (0 : ℝ)..1,
          r (P.A k) (f t) * v / (r P.p (f t) + a * r P.q (f t)) := by
  have := P.smooth
  obtain ⟨z, cycle, cl, read⟩ := P.readings.path_column s k
  refine ⟨z, cycle, ?_, ?_⟩
  · refine cl.trans (Finset.sum_congr rfl fun i _ => congrArg (P.matrix s i k • ·) ?_)
    change Cell.singleB _ ℂ 1 (P.loops s).Y ((P.loops s).v.pullB ℂ 1 (P.loops s).h
      (Cell.pullB _ ℂ 1 (Cell.singleMap P.j) ((Cell.single P.X).castB _ 1 ℚ ℂ (P.m.b s i)))) = _
    rw [P.projection, Cell.Along.singleB_pullB_cart, Cell.singleB_pullB, ← pullH_comp_apply]
    rfl
  intro x y p f smooth hp a v hv
  obtain ⟨w, hx, hy, hw⟩ := generator_of_ring P.hd (P.readings.fib s) (P.cart s)
    (P.projection s) P.x P.y P.p P.q P.A P.w P.hx P.hy k
  change (P.readings.forms s k).ω = _ at hw
  refine (read x y p f smooth hp).trans ?_
  rw [hw]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  obtain ⟨dx, dy, speed, reg⟩ := hv t ht
  let b := (P.cart s).hom.appTop.hom
  exact shear_density (Y := (P.readings.fib s).Y) (f := f) (smooth ht)
    (b P.x) (b P.y) (b P.p) (b P.q) (b (P.A k)) w hx hy a v dx dy speed reg

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
