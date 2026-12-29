import SectionConjecture.LogBound.PlaneAnchor.MarkedTurn

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo Betti
open OAI.NumberTheory.Transcendence.Analytic

variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {X U : Cell (SchFT H.A)} {j : U ⟶ X} {m : Marking H n X 1} {a : n → U.HN 1}

/-- One cochain for all the paths, with the period column of the original marking. -/
theorem Readings.path_column [Comparison] (r : Readings j m a) (s : H.Mark) (k : n) :
    let F := r.fib s
    let b := Sp.pt (H.eval s)
    let W := F.Y.pt (Sp.pt (RingHom.id ℂ))
    ∃ z : (cochain ℂ W).E 1, (cochain ℂ W).Cycle z ∧
      (cochain ℂ W).cl z = ∑ i, r.matrix j m a s i k •
        Cell.singleB _ ℂ 1 F.Y (F.v.pullB ℂ 1 F.h
          (Cell.pullB b ℂ 1 j (X.castB b 1 ℚ ℂ (m.b s i)))) ∧
      ∀ (x y : W) (p : Path x y) (g : ℝ → W), SmoothOn g (Set.Icc 0 1) →
        (∀ t : unitInterval, g t = p t) →
        pathEval p z = ∫ u in (0 : ℝ)..1, Analytic.Ext.eval (fun _ : Fin 1 => (1 : ℝ))
          ((asForm (RingHom.id ℂ) (r.forms s k).ω).eval g u) := by
  let := (r.fib s).smooth
  obtain ⟨z, cycle, cl, integral⟩ := Betti.exists_integral_rep
    (asForm_closed (RingHom.id ℂ) (r.forms s k).closed)
    (Cell.restrictSmooth_period_formsD _ (r.forms s k).closed)
  refine ⟨z, cycle, ?_, fun _ _ p _ hg hp => Betti.pathEval_of_integral integral p hg hp⟩
  have column : X.periodN (H.eval s) 1 (r.lift k) =
      ∑ i, r.matrix j m a s i k • X.castB (Sp.pt (H.eval s)) 1 ℚ ℂ (m.b s i) :=
    (r.expresses s).eq k
  rw [cl, ← (r.forms s k).rep, ← Cell.periodN_field, period_along (r.fib s).v (r.fib s).h,
    ← r.restrict k, IteratedPeriods.periodN_pullN_vertical, column]
  simp only [map_sum, map_smul]

end SectionConjecture.LogBound.PlaneTest
