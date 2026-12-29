import SectionConjecture.LogBound.PlaneAnchor.CentralForms
import SectionConjecture.LogBound.PlaneAnchor.CentralWitness
import SectionConjecture.LogBound.PlaneAnchor.PlaneEvaluation
import SectionConjecture.LogBound.AbelianPanel.Fibres

/-!
# Reading on the affine inverse image of the return path

All the maps here use the same affine open of the normalization and
the same path in its complex fibre. The integral runs from the second
label to the first.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

open AlgebraicGeometry CategoryTheory Matrix LimitWeight LinkFrame
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Cell SFT Geo LogFam Analytic PlaneTest PeriodBounds.FlagInterpolation
open SectionConjecture.LogBound.AbelianPanel.TwoMarks

variable {H : Hall} {I : IncidenceSpread H} {o a B : Type}
  [Fintype o] [Fintype a] [Fintype B] [DecidableEq o] [DecidableEq a] [DecidableEq B]
  {Y : I.Face o a B} {s : H.Mark} {U : AffinePart Y} {r : Return I s (Y.view s)}

local notation "pt₀" => Sp.pt (RingHom.id ℂ)

/-- A lift of the *given* return to the fibre of the affine open,
including the ordered parameter and the two affine coordinates. -/
structure Return.Lift (U : AffinePart Y) (r : Return I s (Y.view s)) where
  X : SchFT ℂ
  [smoothX : Smooth X.π]
  c : SFT.Cart (Sp.map (H.eval s)) X U.V
  x : Option Unit → (SFT.base (Sp ℂ) ⟶ X)
  p : Route x pt₀
  F : ℝ → X.pt pt₀
  smooth : SmoothOn F (Set.Icc 0 1)
  path : ∀ t : unitInterval, F t = p.symm t
  liesOver : ∀ t : unitInterval,
    U.j.an (H.seat (H.loc s)) (c.ptEquiv' r.seat_eq (F t)) = r.atCurve t
  xval : ∀ t : unitInterval, (F t).val.evalΓ (c.hom.appTop.hom U.x) = r.xy t 0
  yval : ∀ t : unitInterval, (F t).val.evalΓ (c.hom.appTop.hom U.y) = r.xy t 1

attribute [instance] Return.Lift.smoothX

/-- Use the cartesian fibre of U.V. The inverse of the open immersion
is smooth on its image, which contains the path by cover. Lift on an
open neighborhood of the closed interval. Take the two complex sections
at the endpoints in reverse order. Comparing the middle homogeneous
coordinate 1 in the two representatives gives xval and yval.
See trperiod, Lemma `lem:gen`. -/
theorem Return.lift_affine (U : AffinePart Y) (r : Return I s (Y.view s)) :
    Nonempty (r.Lift U) := by
  sorry

/-- Use the pullbacks of the two original coefficients, prior to
evaluating them on the analytic path. -/
def Return.Lift.form (L : r.Lift U) (P Q : MvPolynomial (Fin 2) H.A) : L.X.AlgForms.E 1 :=
  let f := L.c.hom.appTop.hom
  let D := rd (Sp.adj L.X.π)
  (toNΓ L.X).f 1 (f (planeEval U.V U.x U.y P) • D.dx₁ (f U.x) +
    f (planeEval U.V U.x U.y Q) • D.dx₁ (f U.y))

/-- Specialize the actual zero-boundary representative via Along.pull_cone
and the one-form computation of SpecializedIntegral.lean. On the two
marks use pullD_pairForm_zero. Work with the cycle in Represents itself,
so no vanishing of one-forms on all the label schemes is needed.
See trperiod, Lemma `lem:gen`. -/
theorem AffinePart.Represents.on_lift [Geo.Comparison]
    {P Q : MvPolynomial (Fin 2) H.A} {z : (Cell.cone I.cone).HN 1}
    (h : U.Represents P Q z) (L : r.Lift U)
    (i : Along (single (SFT.base (Sp ℂ)))
      (((single I.O).plus (single I.A)).plus (single (SFT.base (Sp H.A)))) (Sp.map (H.eval s)))
    (e : i.Comm (Along.singleCart L.c) (diff L.x) U.g) :
    let V : Cell (SchFT H.A) := Cell.cone U.g
    let f : V ⟶ Cell.cone I.cone := coneMap U.g I.cone (𝟙 _) (singleMap U.j) U.sq
    let g : Along (cell L.x) V (Sp.map (H.eval s)) :=
      Along.cone (diff L.x) U.g i (Along.singleCart L.c) e
    PairFormCycle (i := 1) (markMap L.x) (L.form P Q) 0 ∧
    (cell L.x).fromN 1 (g.pullN 1 (pullN 1 f z)) =
      pullD 1 (toMarks L.x) (pairForm (markMap L.x) 1 (L.form P Q) 0) := by
  sorry

/-- The density along a plot is additive in the algebraic one-form. -/
private theorem density_add {X : SchFT ℂ} (f : ℝ → X.pt (Sp.pt (RingHom.id ℂ))) (t : ℝ)
    (v w : (rd (Sp.adj X.π)).cdga.Piece 1) :
    PlotDifferential.density f t (v + w) =
      PlotDifferential.density f t v + PlotDifferential.density f t w := by
  simp only [PlotDifferential.density, map_add, Form.eval_add]

/-- At a smooth point of a plot, the density of `a dx + b dy` is
`a (f t) * (x ∘ f)' t + b (f t) * (y ∘ f)' t`. -/
private theorem density_pair {X : SchFT ℂ} {f : ℝ → X.pt (Sp.pt (RingHom.id ℂ))} {t : ℝ}
    (hf : SmoothAt f t) (a b x y : Γ(X.X, ⊤)) :
    PlotDifferential.density f t
        (a • (rd (Sp.adj X.π)).dx₁ x + b • (rd (Sp.adj X.π)).dx₁ y) =
      (f t).val.evalΓ a * deriv (fun u => (f u).val.evalΓ x) t +
        (f t).val.evalΓ b * deriv (fun u => (f u).val.evalΓ y) t := by
  rw [density_add, PlotDifferential.density_smul hf, PlotDifferential.density_smul hf,
    PlotDifferential.density_diff hf, PlotDifferential.density_diff hf]

set_option linter.unusedSectionVars false in
/-- Evaluate each pulled coefficient by eval_plane_cart and the two
differentials by differentiation of the evaluated sections. Use xval
and yval only on the open interval when taking derivatives. Equality
almost everywhere suffices for the integral.
See trperiod, Lemma `lem:gen`. -/
theorem Return.Lift.integrate (L : r.Lift U) (P Q : MvPolynomial (Fin 2) H.A) :
    (∫ t in (0 : ℝ)..1, Analytic.Ext.eval (fun _ : Fin 1 => (1 : ℝ))
      ((asForm (RingHom.id ℂ) (L.form P Q)).eval L.F t)) =
      r.integral (MvPolynomial.map (H.eval s) P) (MvPolynomial.map (H.eval s) Q) := by
  rw [Return.integral]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (1 : ℝ)] with t h1 ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  have hI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  -- `t` lies in the open interval, so `[0, 1]` is a neighbourhood of it.
  have near : Set.Icc (0 : ℝ) 1 ∈ nhds t := Icc_mem_nhds ht.1 (lt_of_le_of_ne ht.2 h1)
  have hxy : ![(L.F t).val.evalΓ (L.c.hom.appTop.hom U.x),
      (L.F t).val.evalΓ (L.c.hom.appTop.hom U.y)] = r.xy t := by
    rw [L.xval ⟨t, hI⟩, L.yval ⟨t, hI⟩]
    funext i
    fin_cases i <;> rfl
  have dx : deriv (fun u => (L.F u).val.evalΓ (L.c.hom.appTop.hom U.x)) t =
      deriv (fun v => r.xy v 0) t := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [near] with u hu
    exact L.xval ⟨u, hu⟩
  have dy : deriv (fun u => (L.F u).val.evalΓ (L.c.hom.appTop.hom U.y)) t =
      deriv (fun v => r.xy v 1) t := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [near] with u hu
    exact L.yval ⟨u, hu⟩
  change PlotDifferential.density L.F t
    (L.c.hom.appTop.hom (planeEval U.V U.x U.y P) •
        (rd (Sp.adj L.X.π)).dx₁ (L.c.hom.appTop.hom U.x) +
      L.c.hom.appTop.hom (planeEval U.V U.x U.y Q) •
        (rd (Sp.adj L.X.π)).dx₁ (L.c.hom.appTop.hom U.y)) = _
  rw [density_pair (L.smooth hI), dx, dy, eval_plane_cart L.c r.seat_eq,
    eval_plane_cart L.c r.seat_eq, hxy, MvPolynomial.eval_map, MvPolynomial.eval_map]

end SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread
