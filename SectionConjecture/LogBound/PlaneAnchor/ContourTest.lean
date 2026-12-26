import SectionConjecture.LogBound.PlaneAnchor.Disc

/-!
# Growth tests on a common marking of the contour

Pass from a test on the section to its product with the real contour
parameter, keeping the same growth base. Both inverses appearing in the
coordinate ring of the punctured chart are then polynomially bounded.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Face

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Geo
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients
open OAI.AlgebraicGeometry.ZilberPink.Transport MvPolynomial

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    {P : PlaneChart S z F} {c : Contour} {X : Type} {x : X → S.H.Mark}

/-- Evaluate a polynomial on the section with time given by a controlled function. -/
lemma test_polynomial [SACoord X] {g : Growth X} {w : X → ℂ}
    (ha : SemialgebraicMark x) (hx : g.marks x) (hs : SA Set.univ w) (hw : g.Bound w)
    (f : MvPolynomial (Option τ) S.A) :
    SA Set.univ (fun t => evalTime (S.H.loc (x t)) (w t) f) ∧
      g.Bound (fun t => evalTime (S.H.loc (x t)) (w t) f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [evalTime_C]
    exact ⟨ha a, hx a⟩
  | add f g hf hg =>
    simp only [map_add]
    exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  | mul_X f i hf =>
    simp only [map_mul, evalTime_X]
    cases i
    · exact ⟨hf.1.mul hs, hf.2.mul hw⟩
    · exact ⟨hf.1.mul SA.zero, hf.2.mul (Growth.const 0)⟩

namespace Lift

variable (V : Lift P c)

lemma fraction (D : Disc F) (a : P.star.U.A) :
    ∃ (f : MvPolynomial (Option τ) S.A) (i j : ℕ), ∀ (s : S.H.Mark) (t : ℝ),
      let w := c.time (radius F s) t
      P.star.U.H.eval (V.v (s, t)) a =
        evalTime (S.H.loc s) w f * (evalTime (S.H.loc s) w F)⁻¹ ^ i * w⁻¹ ^ j := by
  obtain ⟨f, i, j, he⟩ := timePoint_fraction P a
  refine ⟨f, i, j, fun s t => ?_⟩
  have hl := timePoint_unique P (S.H.loc s) _ (D.time_ne c s t)
    (D.avoids _ _ (D.time_le c s t)) (P.star.U.H.loc (V.v (s,t))) (V.eval (s,t))
  change P.star.U.H.loc (V.v (s,t)) a = _
  rw [hl, he]

/-- The same lifted marking works for every test on the section. -/
theorem test [SACoord X] (D : Disc F) (ha : SemialgebraicMark x)
    {g : Growth X} (hx : g.marks x) :
    let y := fun t : X × ℝ => V.v (x t.1, t.2)
    SemialgebraicMark y ∧ (liftBound g).marks y := by
  obtain ⟨hr, hi, -⟩ := D.growth g x hx
  have ht := c.sa_time (sa_radius F ha)
  have hb := c.bound_time hr
  have ha' : SemialgebraicMark (fun t : X × ℝ => x t.1) := fun a => (ha a).pre_fst
  have hx' : (liftBound g).marks (fun t : X × ℝ => x t.1) := by
    intro a
    obtain ⟨k, hk⟩ := hx a
    exact ⟨k, fun t => hk t.1⟩
  have poly := test_polynomial (τ := τ) ha' hx' ht hb
  have hF := D.inv_bound hx c
  have hw := c.bound_time_inv hi
  constructor
  · intro a
    obtain ⟨f, i, j, e⟩ := V.fraction D a
    simp only [e]
    exact ((poly f).1.mul ((poly F).1.inv.pow i)).mul (ht.inv.pow j)
  · intro a
    obtain ⟨f, i, j, e⟩ := V.fraction D a
    simp only [e]
    exact ((poly f).2.mul (Growth.bound_iff_soft.mpr (hF.soft.pow i))).mul
      (Growth.bound_iff_soft.mpr (hw.soft.pow j))

end Lift

end SectionConjecture.LogBound.PlaneAnchor.Face
