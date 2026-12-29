import SectionConjecture.LogBound.PlaneAnchor.CentralCone
import SectionConjecture.LogBound.PlaneAnchor.JoiningPeriod

/-!
# The periods of central paths in the incidence marking

Use the signed path reading on the original Betti basis of the
reduced cone. For zero boundary difference the whole row is the
ordinary integral on the normalization, from the second mark to
the first. This includes paths with coincident endpoints.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.CentralCone

open AlgebraicGeometry CategoryTheory Matrix
open OAI.NumberTheory.Transcendence Cell SFT Geo PeriodBounds MarkedSystems GeometricFamilies
open SectionConjecture.LogBound.AbelianPanel.TwoMarks
open OAI.NumberTheory.Transcendence.Analytic

local notation "φ" => algebraMap ℚ ℂ

variable {H : Hall} (J : CentralCone H) (s : H.Mark)
    {X : SchFT ℂ} {x : Option Unit → (SFT.base (Sp ℂ) ⟶ X)}
    {V : Cell (SchFT H.A)} (f : V ⟶ cone J.g)
    (g : Along (cell x) V (Sp.map (H.eval s)))
    (p : Route x (Sp.pt (RingHom.id ℂ)))

/-- Compute a row of the central period product from the reading of the
same path on the marked rational basis. -/
theorem row_value [Geo.Comparison] {n : Type} (A : Matrix n J.c ℚ) (i : n)
    (row : ∀ l, A i l = -reading f g p ℚ (J.m.b s l)) (k : J.c) :
    (A.map φ *ᵥ (J.C₀.P s).val.col k) i =
      -reading f g p ℂ ((cone J.g).periodN (H.eval s) 1 (J.D k)) := by
  have e := (FitsPeriod.expresses (s := H.eval s) (J.frame.period s)).eq k
  simp only [Function.comp_apply] at e
  rw [e, map_sum, ← Finset.sum_neg_distrib]
  unfold Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, smul_eq_mul]
  change φ (A i l) * (J.C₀.P s).val l k =
    -((J.C₀.P s).val l k * reading f g p ℂ
      ((cone J.g).coeffB (Sp.pt (H.eval s)) 1 φ (J.m.b s l)))
  have he : φ (A i l) = -reading f g p ℂ
      ((cone J.g).coeffB (Sp.pt (H.eval s)) 1 φ (J.m.b s l)) := by
    refine (congrArg φ (row l)).trans ((map_neg _ _).trans ?_)
    exact congrArg Neg.neg (reading_cast f g p (J.m.b s l)).symm
  refine (congrArg (· * (J.C₀.P s).val l k) he).trans ?_
  rw [neg_mul, mul_comm]

/-- The reduced cone column is represented on the affine normalization by
the form ω with equal values at the two endpoints of the boundary term. -/
theorem row_integral [Geo.Comparison] [Smooth X.π]
    {n : Type} (A : Matrix n J.c ℚ) (i : n)
    (row : ∀ l, A i l = -reading f g p ℚ (J.m.b s l)) (k : J.c)
    (ω : X.AlgForms.E 1) (b : (markObj (Sp ℂ) (Option Unit)).AlgForms.E (1-1))
    (cycle : PairFormCycle (i := 1) (markMap x) ω b)
    (rep : (cell x).fromN 1 (g.pullN 1 (pullN 1 f (J.D k))) =
      pullD 1 (toMarks x) (pairForm (markMap x) 1 ω b))
    (hb : let value := fun j => (asForm (RingHom.id ℂ) b).value
            (markPt (Sp.pt (RingHom.id ℂ)) (Option Unit) j)
          value (some ()) = value none)
    (F : ℝ → X.pt (Sp.pt (RingHom.id ℂ)))
    (smooth : SmoothOn F (Set.Icc 0 1))
    (path : ∀ t : unitInterval, F t = p.symm t) :
    (A.map φ *ᵥ (J.C₀.P s).val.col k) i =
      ∫ t in (0 : ℝ)..1, Analytic.Ext.eval (fun _ : Fin 1 => (1 : ℝ))
        ((asForm (RingHom.id ℂ) ω).eval F t) := by
  rw [J.row_value s f g p A i row k]
  simpa only [sub_self, add_zero] using
    joining_period f g p (J.D k) ω b cycle rep 0 0 0 0
      (by dsimp only at hb ⊢; simp only [hb, sub_self, add_zero]) F smooth path

end SectionConjecture.LogBound.PlaneAnchor.Relative.CentralCone
