import SectionConjecture.LogBound.PlaneAnchor.SweptStiff

/-!
# Returning the fixed-space test to the initial marked fibre

The loop on the middle fibre is the endpoint of the very sweep
used to compare the two readings.
-/

set_option autoImplicit false
namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing
open AlgebraicGeometry OAI.NumberTheory.Transcendence Betti IteratedPeriods.Etale
open scoped unitInterval

theorem return_test {S : Scheme.{0}} (A : SFT S) (h : BettiStiff (Cell.single A))
    {B : Type} [TopologicalSpace B] (j : C(B, S.pt ℂ))
    {x y : B} (a : Path x y) (b : Path y y)
    {u : A.pt (j x)} {v : A.pt (j y)}
    (p : Path u u) (q : Path v v)
    (F : C(I × I, A.X.pt ℂ)) (hf : ∀ t i, A.π.pt (F (t, i)) = j (a t))
    (hp : ∀ i, F (0, i) = (p i).val) (hq : ∀ i, F (1, i) = (q i).val)
    (closed : ∀ t, F (t, 1) = F (t, 0))
    (G : C(I × A.pt (j y), A.X.pt ℂ)) (T : C(A.pt (j y), A.pt (j y)))
    (hg : ∀ t z, A.π.pt (G (t,z)) = j (b t))
    (gin : ∀ z, G (0,z) = z.val) (gout : ∀ z, G (1,z) = (T z).val)
    (fix : ∀ w : cohom ℚ (A.pt (j y)) 1, (pull ℚ T).H 1 w = w ↔ loopValue q w = 0)
    (w : (Cell.single A).HB (j x) ℚ 1) :
    h.tr ℚ 1 ((Path.Homotopic.Quotient.mk ((a.trans b).trans a.symm)).map j) w = w ↔
      loopValue p (Cell.singleB (j x) ℚ 1 A w) = 0 := by
  have hv := swept_stiff A h (a.map j.continuous) w p q F hf hp hq closed
  have hw := swept_fixed_iff A h (b.map j.continuous) T G hg gin gout
    (h.tr ℚ 1 (.mk (a.map j.continuous)) w)
  rw [hv, ← fix, ← hw, ← Path.Homotopic.Quotient.mk_map, Path.map_trans, Path.map_trans,
    ← Path.map_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Cell.Stiff.tr_trans, Cell.Stiff.tr_trans,
    Cell.Stiff.tr_symm]
  exact LinearEquiv.symm_apply_eq _

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
