import SectionConjecture.LogBound.PlaneAnchor.AdjointTransition
import SectionConjecture.LogBound.PlaneAnchor.NodalChart
import SectionConjecture.LogBound.PlaneAnchor.PlaneDifferential

/-!
# Adjoint forms past infinity

Trperiod, Lemma `lem:gen`. The plane has the charts [y,1,x] and [r,t,1], where x t = 1 and
t y = r on the overlap. A form P dx + Q dy whose numerator is a combination of the columns of the
adjoint frame extends to the second chart up to an exact form, as long as the partial in r is a
unit there. The low columns extend themselves. This uses only the equation and its partials, so
the curve may be singular in the first chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

open MvPolynomial PlaneTest OAI.AlgebraicGeometry.Foundations.Scheme.HomogeneousEvalMap
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.LogFam (rd)

variable {A B R M : Type} [CommRing A] [CommRing B] [CommRing R] [AddCommGroup M] [Module R M]
  {φ : A →+* R} {ψ : A →+* B} {β : B →+* R}

/-- The dehomogenized polynomial at (x,y) is the form at the vector [y,1,x]. -/
private theorem eval_affine_chart (φ : A →+* R) (x y : R) (P : MvPolynomial (Fin 3) A) :
    eval₂Hom φ ![x, y] (dehom P) = eval₂Hom φ ![y, 1, x] P := by
  rw [coe_eval₂Hom, coe_eval₂Hom, eval₂_eq_eval_map, eval₂_eq_eval_map, map_dehom,
    PlaneEquation.eval_affine]
  rfl

/-- A ring map carries values in the chart X = 1 to values at the image coordinates. -/
private theorem eval_opposite_chart (hβ : β.comp ψ = φ) (r t : B)
    (P : MvPolynomial (Fin 3) A) :
    β (eval₂Hom ψ ![r, t, 1] P) = eval₂Hom φ ![β r, β t, 1] P := by
  rw [map_eval₂Hom, hβ]
  apply eval₂Hom_congr rfl _ rfl
  funext k
  fin_cases k <;> simp

/-- If the partial in Y is a unit in the chart X = 1, it is a unit in the chart Z = 1 too. -/
private theorem unit_partial {F : MvPolynomial (Fin 3) A} {d : ℕ} (hF : F.IsHomogeneous d)
    {x y r t : R} (xt : x * t = 1) (ty : t * y = r)
    (h : IsUnit (eval₂Hom φ ![r, t, 1] (pderiv 0 F))) :
    IsUnit (eval₂Hom φ ![y, 1, x] (pderiv 0 F)) := by
  have hv : (fun i => t * ![y, 1, x] i) = ![r, t, 1] := by
    funext i
    fin_cases i <;> simp [ty, mul_comm t x, xt]
  have e : eval₂Hom φ ![r, t, 1] (pderiv 0 F) =
      t ^ (d - 1) * eval₂Hom φ ![y, 1, x] (pderiv 0 F) := by
    rw [← hv]
    exact eval₂_mul_of_isHomogeneous (hF.pderiv (i := (0 : Fin 3))) φ t ![y, 1, x]
  rw [e] at h
  exact isUnit_of_mul_isUnit_right h

/-- A relation s dx + p dy = 0 with p a unit has the generator w with dx = p w, dy = -s w. -/
private theorem generator_of_unit {p s : R} (hp : IsUnit p) {dx dy : M}
    (rel : s • dx + p • dy = 0) :
    IsCoprime p (-s) ∧ ∃ w : M, dx = p • w ∧ dy = (-s) • w := by
  obtain ⟨b, hb⟩ := hp.exists_left_inv
  have cop : IsCoprime p (-s) := ⟨b, 0, by rw [hb, zero_mul, add_zero]⟩
  refine ⟨cop, (plane_generator cop (dx := dx) (dy := dy) ?_).exists⟩
  rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]
  exact rel

/-- The generator η with dt = G_r η and dr = -G_t η where the r-partial is a unit. -/
theorem opposite_generator (ψ : A →+* B) {F : MvPolynomial (Fin 3) A} {r t : B}
    (eq : eval₂Hom ψ ![r, t, 1] F = 0)
    (unit : IsUnit (eval₂Hom ψ ![r, t, 1] (pderiv 0 F))) :
    ∃ η : (rd ψ).cdga.Piece 1,
      (rd ψ).dx₁ t = eval₂Hom ψ ![r, t, 1] (pderiv 0 F) • η ∧
      (rd ψ).dx₁ r = (-eval₂Hom ψ ![r, t, 1] (pderiv 1 F)) • η := by
  have chart (P : MvPolynomial (Fin 3) A) :
      eval₂Hom ψ ![t, r] (eval₂Hom C ![X 1, X 0, 1] P : MvPolynomial (Fin 2) A) =
        eval₂Hom ψ ![r, t, 1] P := by
    rw [map_eval₂Hom, eval₂Hom_comp_C]
    apply eval₂Hom_congr rfl _ rfl
    funext k
    fin_cases k <;> simp
  have rel := dx₁_plane_eval ψ t r (eval₂Hom C ![X 1, X 0, 1] F)
  rw [affine_partial F ![X 1, X 0, 1] 1 0 (by intro k; fin_cases k <;> simp [pderiv_X]),
    affine_partial F ![X 1, X 0, 1] 0 1 (by intro k; fin_cases k <;> simp [pderiv_X]),
    chart, chart, chart, eq, map_zero] at rel
  exact (generator_of_unit unit rel.symm).2

/-- Each column of the frame has a form in the other chart and a primitive of the difference on
the overlap. The primitive of a low column is zero. Here β restricts the chart X = 1. -/
private theorem frame_transition (hβ : β.comp ψ = φ) (D : R →+ M)
    (mul : ∀ z w, D (z * w) = z • D w + w • D z)
    {F : MvPolynomial (Fin 3) A} {d : ℕ} (hd : 3 ≤ d) (hF : F.IsHomogeneous d)
    {x y : R} {r t : B} (xt : x * β t = 1) (ty : β t * y = β r)
    (eq : eval₂Hom φ ![y, 1, x] F = 0) {ω η : M}
    (dx : D x = eval₂Hom φ ![y, 1, x] (pderiv 0 F) • ω)
    (dy : D y = (-eval₂Hom φ ![y, 1, x] (pderiv 2 F)) • ω)
    (dt : D (β t) = eval₂Hom φ ![β r, β t, 1] (pderiv 0 F) • η)
    (dr : D (β r) = (-eval₂Hom φ ![β r, β t, 1] (pderiv 1 F)) • η)
    (cop : IsCoprime (eval₂Hom φ ![y, 1, x] (pderiv 0 F))
      (-eval₂Hom φ ![y, 1, x] (pderiv 2 F)))
    (N : Splits F d) :
    ∃ (q : FrameLabels d → B) (h : FrameLabels d → R), (∀ i, h (Sum.inl i) = 0) ∧
      ∀ i, eval₂Hom φ ![x, y] (frameColumn N i) • ω - β (q i) • η = D (h i) := by
  refine ⟨Sum.elim
      (fun j : PlaneEquation.Terms (d - 3) =>
        -(t ^ (d - 3 - (j.val 2 + j.val 0)) * r ^ j.val 0))
      (fun j : PlaneEquation.Terms (d - 3) => -eval₂Hom ψ ![r, t, 1] (N j).R),
    Sum.elim (fun _ => 0)
      (fun j : PlaneEquation.Terms (d - 3) =>
        β t ^ (j.val 2 + 1) * y ^ (j.val 2 + 1 + (j.val 0 + 1))),
    fun _ => rfl, ?_⟩
  rintro (j | j)
  · have bound : j.val 2 + j.val 0 ≤ d - 3 := by
      have h := j.property
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at h
      omega
    have low := (low_transition D mul hd hF xt ty eq dx dy dt dr cop).2 _ _ bound
    have col : eval₂Hom φ ![x, y] (frameColumn N (Sum.inl j)) =
        x ^ j.val 2 * y ^ j.val 0 := by
      change eval₂ φ ![x, y] (monomial (lowExp (d := d) j) (1 : A)) = _
      rw [eval₂_monomial, map_one, one_mul]
      simp [Finsupp.prod_fintype, Fin.prod_univ_two, lowExp]
    rw [col, low]
    simp only [Sum.elim_inl, map_neg, map_mul, map_pow, map_zero, sub_self]
  · have high := high_transition D mul hd hF xt ty eq dx dy dt dr cop (N j) (Nat.succ_pos _)
    have col : eval₂Hom φ ![x, y] (frameColumn N (Sum.inr j)) =
        -eval₂Hom φ ![y, 1, x] (N j).L :=
      (eval_affine_chart φ x y (-(N j).L)).trans (map_neg _ _)
    have opp : β (-eval₂Hom ψ ![r, t, 1] (N j).R) =
        -eval₂Hom φ ![β r, β t, 1] (N j).R := by
      rw [map_neg, eval_opposite_chart hβ]
    simp only [Sum.elim_inr]
    rw [col, opp]
    exact high

/-- Add up the columns with constant weights a. The numerator of P dx + Q dy in terms of ω is
the weighted sum of the columns, and the primitives add up with the same weights. -/
private theorem combine_columns (hβ : β.comp ψ = φ) (D : R →+ M)
    (mul : ∀ z w, D (z * w) = z • D w + w • D z) (const : ∀ a, D (φ a) = 0)
    {x y p s P Q : R} {ω η : M} (dx : D x = p • ω) (dy : D y = (-s) • ω)
    {ι : Type} [Fintype ι] (a : ι → A) {col h : ι → R} {q : ι → B}
    (num : (∑ l, φ (a l) * col l) = P * p - Q * s)
    (tr : ∀ l, col l • ω - β (q l) • η = D (h l)) :
    P • D x + Q • D y - β (∑ l, ψ (a l) * q l) • η = D (∑ l, φ (a l) * h l) := by
  have numer : P • D x + Q • D y = (∑ l, φ (a l) * col l) • ω := by
    rw [num, dx, dy, sub_smul, mul_smul, mul_smul, neg_smul, smul_neg, sub_eq_add_neg]
  have opp : β (∑ l, ψ (a l) * q l) = ∑ l, φ (a l) * β (q l) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => by
      rw [map_mul, show β (ψ (a l)) = φ (a l) from RingHom.congr_fun hβ (a l)]
  rw [numer, opp, map_sum, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul, const, smul_zero, add_zero, ← tr, smul_sub, mul_smul, mul_smul]

/-- The transition for relative differentials over A. The ring R is the overlap of the chart
Z = 1, with coordinates x and y, and of a chart X = 1 with ring B, where the r-partial is a unit.
Forms whose numerators are combinations of the frame columns with weights in A extend to B up to
an exact form. The primitive vanishes if all weights of high columns vanish. -/
theorem overlap_forms (hβ : β.comp ψ = φ)
    {F : MvPolynomial (Fin 3) A} {d : ℕ} (hd : 3 ≤ d) (hF : F.IsHomogeneous d)
    {x y : R} {r t : B} (xt : x * β t = 1) (ty : β t * y = β r)
    (eq : eval₂Hom φ ![x, y] (dehom F) = 0)
    (unit : IsUnit (eval₂Hom ψ ![r, t, 1] (pderiv 0 F))) {η : (rd φ).cdga.Piece 1}
    (dt : (rd φ).dx₁ (β t) = β (eval₂Hom ψ ![r, t, 1] (pderiv 0 F)) • η)
    (dr : (rd φ).dx₁ (β r) = β (-eval₂Hom ψ ![r, t, 1] (pderiv 1 F)) • η)
    (N : Splits F d) {ι κ : Type} [Fintype ι] (e : ι → FrameLabels d) (w : ι → κ → A)
    {P Q S : κ → MvPolynomial (Fin 2) A}
    (eqn : ∀ k, (∑ l, C (w l k) * frameColumn N (e l)) =
      P k * pderiv 1 (dehom F) - Q k * pderiv 0 (dehom F) + S k * dehom F) :
    ∃ (q : κ → B) (h : κ → R),
      (∀ k, eval₂Hom φ ![x, y] (P k) • (rd φ).dx₁ x +
        eval₂Hom φ ![x, y] (Q k) • (rd φ).dx₁ y - β (q k) • η = (rd φ).dx₁ (h k)) ∧
      ∀ k, (∀ l i, e l = Sum.inr i → w l k = 0) → h k = 0 := by
  have mul (z v : R) : (rd φ).dx₁ (z * v) = z • (rd φ).dx₁ v + v • (rd φ).dx₁ z := by
    simpa only [map_add, map_smul, Diff.gen_dx] using
      congrArg (rd φ).gen (Diff.dx_mul (rd φ) z v)
  have const (a : A) : (rd φ).dx₁ (φ a) = 0 := by
    simpa only [map_zero, Diff.gen_dx] using
      congrArg (rd φ).gen (Diff.over_dx (Prelog.triv R) φ a)
  have chart := eval_affine_chart φ x y
  have back := eval_opposite_chart hβ r t
  have zero : eval₂Hom φ ![y, 1, x] F = 0 := (chart F).symm.trans eq
  have Fx := PlaneEquation.pderiv_x_dehom F
  have Fy := PlaneEquation.pderiv_y_dehom F
  have rel := dx₁_plane_eval φ x y (dehom F)
  rw [Fx, Fy, chart, chart, chart, zero, map_zero] at rel
  rw [back] at dt
  rw [map_neg, back] at dr
  have hu := unit.map β
  rw [back] at hu
  obtain ⟨cop, ω, dx, dy⟩ := generator_of_unit (unit_partial hF xt ty hu) rel.symm
  obtain ⟨q, h, low, tr⟩ := frame_transition hβ (rd φ).dx₁ mul hd hF xt ty zero
    dx dy dt dr cop N
  refine ⟨fun k => ∑ l, ψ (w l k) * q (e l), fun k => ∑ l, φ (w l k) * h (e l),
    fun k => ?_, fun k hk => Finset.sum_eq_zero fun l _ => ?_⟩
  · have num : (∑ l, φ (w l k) * eval₂Hom φ ![x, y] (frameColumn N (e l))) =
        eval₂Hom φ ![x, y] (P k) * eval₂Hom φ ![y, 1, x] (pderiv 0 F) -
          eval₂Hom φ ![x, y] (Q k) * eval₂Hom φ ![y, 1, x] (pderiv 2 F) := by
      simpa only [map_sum, map_add, map_sub, map_mul, eval₂Hom_C, Fx, Fy, chart, zero,
        mul_zero, add_zero] using congrArg (eval₂Hom φ ![x, y]) (eqn k)
    exact combine_columns hβ (rd φ).dx₁ mul const dx dy (fun l => w l k) num
      fun l => tr (e l)
  · change φ (w l k) * h (e l) = 0
    rcases hl : e l with i | i
    · rw [low, mul_zero]
    · rw [hk l i hl, map_zero, zero_mul]

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
