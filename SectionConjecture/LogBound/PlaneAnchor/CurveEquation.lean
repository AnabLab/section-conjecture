import SectionConjecture.LogBound.PlaneAnchor.CentralSource
import SectionConjecture.LogBound.PlaneAnchor.NodalChart
import SectionConjecture.LogBound.PlaneAnchor.ShearEquation

/-!
# The curve component of the joined plane curve

The complex equation of a central source is a form of degree `d` in the coordinates `y`, `z`, `x`
(indices 0, 1, 2). It vanishes on the joining line `y = 0`, so it is `y` times a form of degree
`d - 1`, the equation of the curve component. The affine equation of this form in the chart `z = 1`
is irreducible.

Suppose that the affine equation is a product `A * B` of factors that are monic and of positive
degree in `y`. Homogenize both. The complex curve is irreducible, and at each of its points
`z * y * A` or `z * y * B` vanishes. Both conditions are closed, so one of them, say the one for
`A`, holds on the whole curve. Every zero of the equation off the joining line is a point of the
curve. Over each abscissa `x` the factor `B` has a root `y`. There `y * A` vanishes as well, so the
full equation `y * A * B` is singular at this point. But the singular points are nodes, and there
are only finitely many nodes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial PlaneTest

/-! ### The affine equation as a polynomial in the ordinate -/

section

variable {R : Type} [CommRing R]

private theorem shear_dehom_monomial (m : Fin 3 →₀ ℕ) (r : R) :
    Comb.shear (0 : R) (dehom (monomial m r)) =
      Polynomial.C (Polynomial.C r * Polynomial.X ^ m 2) * Polynomial.X ^ m 0 := by
  have h₀ : Comb.shear (0 : R) (X 0) = Polynomial.C Polynomial.X := by
    simp [Comb.shear, Polynomial.CC]
  have h₁ : Comb.shear (0 : R) (X 1) = Polynomial.X := by simp [Comb.shear]
  have hC : Comb.shear (0 : R) (C r) = Polynomial.C (Polynomial.C r) := by simp [Comb.shear]
  unfold dehom
  rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  change Comb.shear (0 : R) (C r * (X 1 ^ m 0 * 1 ^ m 1 * X 0 ^ m 2)) = _
  rw [one_pow, mul_one, map_mul, map_mul, map_pow, map_pow, h₀, h₁, hC, map_mul, map_pow]
  ring

private theorem exponents {n : ℕ} (m : Terms n) : m.val 0 + m.val 1 + m.val 2 = n := by
  have h := m.property
  rwa [Finsupp.degree_eq_sum, Fin.sum_univ_three] at h

/-- For a form of degree `n`, the coefficient of the `k`-th power of the ordinate has degree at
most `n - k` in the abscissa. -/
theorem natDegree_coeff_shear_dehom {n : ℕ} (c : Terms n → R) (k : ℕ) :
    ((Comb.shear (0 : R) (dehom (form c))).coeff k).natDegree ≤ n - k := by
  simp only [form, map_sum, Polynomial.finsetSum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
  rw [shear_dehom_monomial, Polynomial.coeff_C_mul_X_pow]
  have hm := exponents m
  split_ifs with h
  · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · rw [Polynomial.natDegree_zero]
    exact Nat.zero_le _

/-- The affine equation of a form of degree `n` has degree at most `n` in the ordinate, and its
coefficient in degree `n` is the value of the form at `[1, 0, 0]`. -/
private theorem shear_dehom_form {n : ℕ} (c : Terms n → R) :
    (Comb.shear (0 : R) (dehom (form c))).natDegree ≤ n ∧
      (Comb.shear (0 : R) (dehom (form c))).coeff n =
        Polynomial.C (eval ![1, 0, 0] (form c)) := by
  constructor
  · simp only [form, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
    rw [shear_dehom_monomial]
    have hm := exponents m
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · simp only [form, map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [shear_dehom_monomial, Polynomial.coeff_C_mul_X_pow, eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
    change _ = Polynomial.C (c m * (1 ^ m.val 0 * 0 ^ m.val 1 * 0 ^ m.val 2))
    have hm := exponents m
    by_cases h : n = m.val 0
    · have h₁ : m.val 1 = 0 := by omega
      have h₂ : m.val 2 = 0 := by omega
      rw [ite_eq_left h, h₁, h₂]
      simp
    · have h₀ : (0 : R) ^ m.val 1 * 0 ^ m.val 2 = 0 := by
        rw [← pow_add]
        exact zero_pow (by omega)
      rw [ite_eq_right h, mul_assoc, h₀, mul_zero, mul_zero, map_zero]

/-- The affine equation of a form of degree `n` with value one at `[1, 0, 0]` is monic of degree
`n` in the ordinate. -/
theorem monic_shear_dehom [Nontrivial R] {n : ℕ} {c : Terms n → R}
    (h : eval ![1, 0, 0] (form c) = 1) :
    (Comb.shear (0 : R) (dehom (form c))).Monic ∧
      (Comb.shear (0 : R) (dehom (form c))).natDegree = n := by
  obtain ⟨h₁, h₂⟩ := shear_dehom_form c
  rw [h, map_one] at h₂
  exact ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one n h₁ h₂,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero h₁ (by rw [h₂]; exact one_ne_zero)⟩

end

/-- If a nodal form is `y` times a form, the second factor takes the value one at `[1, 0, 0]`. -/
theorem NodalForm.monic_component {d n : ℕ} {N : Type} {a : Terms d → ℂ} {v : N → Fin 3 → ℂ}
    (h : NodalForm a v) {c : Terms n → ℂ} (hc : form a = X 0 * form c) :
    eval ![1, 0, 0] (form c) = 1 := by
  have top := h.monic
  rw [hc, MvPolynomial.eval_mul, eval_X] at top
  exact (one_mul (eval ![1, 0, 0] (form c))).symm.trans top

private theorem dehom_X (i : Fin 3) : dehom (X i : MvPolynomial (Fin 3) ℂ) =
    (![X 1, 1, X 0] : Fin 3 → MvPolynomial (Fin 2) ℂ) i :=
  eval₂Hom_X' _ _ _

/-- Every polynomial in the two affine coordinates is the affine equation of a form. -/
private theorem exists_homogenization (P : MvPolynomial (Fin 2) ℂ) :
    ∃ (e : ℕ) (G : MvPolynomial (Fin 3) ℂ), G.IsHomogeneous e ∧ dehom G = P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, isHomogeneous_C _ _, eval₂Hom_C _ _ _⟩
  | add p q hp hq =>
    obtain ⟨m, F, hF, rfl⟩ := hp
    obtain ⟨n, G, hG, rfl⟩ := hq
    have h : dehom (X 1 : MvPolynomial (Fin 3) ℂ) = 1 := dehom_X 1
    refine ⟨m + n, F * X 1 ^ n + X 1 ^ m * G,
      (hF.mul (isHomogeneous_X_pow 1 n)).add ((isHomogeneous_X_pow 1 m).mul hG), ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, h, one_pow, one_pow, mul_one, one_mul]
  | mul_X p i hp =>
    obtain ⟨m, F, hF, rfl⟩ := hp
    have h : dehom (X ((![2, 0] : Fin 2 → Fin 3) i) : MvPolynomial (Fin 3) ℂ) = X i := by
      rw [dehom_X]
      fin_cases i <;> rfl
    exact ⟨m + 1, F * X ((![2, 0] : Fin 2 → Fin 3) i), hF.mul (isHomogeneous_X _ _),
      by rw [map_mul, h]⟩

/-- At slope zero the shear only regards a polynomial in two variables as a polynomial in the
ordinate with coefficients in the abscissa. -/
private theorem shear_bijective : Function.Bijective (Comb.shear (0 : ℂ)) := by
  have key (p : MvPolynomial (Fin 2) ℂ) :
      Polynomial.Bivariate.equivMvPolynomial ℂ (Comb.shear (0 : ℂ) p) = p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [Comb.shear]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp]
      congr 1
      fin_cases i <;> simp [Comb.shear, Polynomial.CC]
  refine ⟨fun p q h => ?_, fun q => ⟨Polynomial.Bivariate.equivMvPolynomial ℂ q, ?_⟩⟩
  · rw [← key p, h, key]
  · exact (Polynomial.Bivariate.equivMvPolynomial ℂ).injective (key _)

private theorem exists_root_of_monic {P : MvPolynomial (Fin 2) ℂ}
    (hP : (Comb.shear (0 : ℂ) P).Monic) (h₀ : (Comb.shear (0 : ℂ) P).natDegree ≠ 0) (x : ℂ) :
    ∃ y, eval ![x, y] P = 0 := by
  have hdeg : ((Comb.shear (0 : ℂ) P).map (Polynomial.evalRingHom x)).degree ≠ 0 := by
    rw [hP.degree_map]
    exact (Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h₀)).ne'
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root _ hdeg
  have h := Comb.eval_shear (0 : ℂ) P x y
  rw [zero_mul, sub_zero] at h
  exact ⟨y, h.symm.trans hy⟩

private theorem eval_dehom_scale {G : MvPolynomial (Fin 3) ℂ} {e : ℕ} (hG : G.IsHomogeneous e)
    (v : Fin 3 → ℂ) (h₁ : v 1 ≠ 0) :
    eval v G = v 1 ^ e * eval ![v 2 / v 1, v 0 / v 1] (dehom G) := by
  rw [eval_affine]
  refine AlgebraicGeometry.PSpace.hom_eval_scale hG (eval v) (eval _) (v 1)
    (fun r => by rw [eval_C, eval_C]) fun i => ?_
  rw [eval_X, eval_X]
  fin_cases i
  · exact (mul_div_cancel₀ (v 0) h₁).symm
  · exact (mul_one (v 1)).symm
  · exact (mul_div_cancel₀ (v 2) h₁).symm

/-! ### Irreducibility from finitely many singular points -/

/-- If the affine equation is `y * A * B`, if `B` has a root over every abscissa and if `z * y * A`
vanishes at all zeros off the line `y = 0`, then there are infinitely many singular points. -/
private theorem false_of_vanishing {N : Type} [Finite N] {F A B : MvPolynomial (Fin 3) ℂ}
    {ν : N → Fin 3 → ℂ}
    (off : ∀ x y : ℂ, eval ![y, 1, x] F = 0 → eval ![y, 1, x] (pderiv 0 F) = 0 →
      eval ![y, 1, x] (pderiv 2 F) = 0 → ∃ e, ν e = ![y, 1, x])
    (hF : dehom F = X 1 * (dehom A * dehom B))
    (root : ∀ x : ℂ, ∃ y, eval ![x, y] (dehom B) = 0)
    (van : ∀ v : Fin 3 → ℂ, v 0 ≠ 0 → eval v F = 0 → eval v (X 1 * X 0 * A) = 0) : False := by
  have chart (G : MvPolynomial (Fin 3) ℂ) (x y : ℂ) :
      eval ![y, 1, x] G = eval ![x, y] (dehom G) := (eval_affine G ![x, y]).symm
  have hF' : dehom F = X 1 * dehom A * dehom B := hF.trans (mul_assoc _ _ _).symm
  have cover : Function.Surjective fun e : N => ν e 2 := fun x => by
    obtain ⟨y, hB⟩ := root x
    have zero : eval ![y, 1, x] F = 0 := by
      rw [chart, hF', MvPolynomial.eval_mul, hB, mul_zero]
    have hA : y * eval ![y, 1, x] A = 0 := by
      by_cases hy : y = 0
      · rw [hy, zero_mul]
      · have h := van ![y, 1, x] hy zero
        rw [MvPolynomial.eval_mul, MvPolynomial.eval_mul, eval_X, eval_X] at h
        change 1 * y * eval ![y, 1, x] A = 0 at h
        rwa [one_mul] at h
    have hP : eval ![x, y] (X 1 * dehom A) = 0 := by
      rw [MvPolynomial.eval_mul, eval_X, ← chart]
      exact hA
    have grad (i : Fin 2) : eval ![x, y] (pderiv i (dehom F)) = 0 := by
      rw [hF', pderiv_mul, map_add, MvPolynomial.eval_mul, MvPolynomial.eval_mul, hB, hP,
        mul_zero, zero_mul, add_zero]
    obtain ⟨e, he⟩ := off x y zero (by rw [chart, ← pderiv_y_dehom, grad])
      (by rw [chart, ← pderiv_x_dehom, grad])
    exact ⟨e, congrFun he 2⟩
  have := Finite.of_surjective _ cover
  exact not_finite ℂ

/-- Let `y * c` be a form with finitely many singular points in the chart `z = 1`, where `c` takes
the value one at `[1, 0, 0]`. If its zeros off the line `y = 0` cannot be covered by two forms
unless one of the two vanishes on all of them, then the affine equation of `c` is irreducible. -/
private theorem irreducible_of_prime {N : Type} [Finite N] {n : ℕ} (hn : 0 < n)
    {c : Terms n → ℂ} (mon : eval ![1, 0, 0] (form c) = 1) {ν : N → Fin 3 → ℂ}
    (off : ∀ x y : ℂ, eval ![y, 1, x] (X 0 * form c) = 0 →
      eval ![y, 1, x] (pderiv 0 (X 0 * form c)) = 0 →
      eval ![y, 1, x] (pderiv 2 (X 0 * form c)) = 0 → ∃ e, ν e = ![y, 1, x])
    (prime : ∀ (G₁ G₂ : MvPolynomial (Fin 3) ℂ) (e₁ e₂ : ℕ),
      G₁.IsHomogeneous e₁ → G₂.IsHomogeneous e₂ →
      (∀ v : Fin 3 → ℂ, eval v (X 0 * form c) = 0 → eval v G₁ = 0 ∨ eval v G₂ = 0) →
      (∀ v : Fin 3 → ℂ, v 0 ≠ 0 → eval v (X 0 * form c) = 0 → eval v G₁ = 0) ∨
        ∀ v : Fin 3 → ℂ, v 0 ≠ 0 → eval v (X 0 * form c) = 0 → eval v G₂ = 0) :
    Irreducible (Comb.shear (0 : ℂ) (dehom (form c))) := by
  obtain ⟨hm, hdeg⟩ := monic_shear_dehom mon
  refine hm.irreducible_iff_natDegree.mpr ⟨fun h₁ => ?_, fun f g hf hg hfg => ?_⟩
  · rw [h₁, Polynomial.natDegree_one] at hdeg
    omega
  obtain ⟨P, rfl⟩ := shear_bijective.2 f
  obtain ⟨Q, rfl⟩ := shear_bijective.2 g
  have hPQ : P * Q = dehom (form c) :=
    shear_bijective.1 ((map_mul (Comb.shear (0 : ℂ)) P Q).trans hfg)
  by_contra hne
  obtain ⟨hP₀, hQ₀⟩ := not_or.mp hne
  obtain ⟨e₁, A, hA, rfl⟩ := exists_homogenization P
  obtain ⟨e₂, B, hB, rfl⟩ := exists_homogenization Q
  have hF : dehom (X 0 * form c) = X 1 * (dehom A * dehom B) := by
    have h₀ : dehom (X 0 : MvPolynomial (Fin 3) ℂ) = X 1 := dehom_X 0
    rw [map_mul, h₀, hPQ]
  have both (v : Fin 3 → ℂ) (hv : eval v (X 0 * form c) = 0) :
      eval v (X 1 * X 0 * A) = 0 ∨ eval v (X 1 * X 0 * B) = 0 := by
    simp only [MvPolynomial.eval_mul, eval_X] at hv ⊢
    by_cases h₁ : v 1 = 0
    · exact .inl (by rw [h₁, zero_mul, zero_mul])
    rcases mul_eq_zero.mp hv with h₀ | hc
    · exact .inl (by rw [h₀, mul_zero, zero_mul])
    rw [eval_dehom_scale (homogeneous c) v h₁, ← hPQ, MvPolynomial.eval_mul] at hc
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ h₁)) with h | h
    · exact .inl (mul_eq_zero_of_right _ (by rw [eval_dehom_scale hA v h₁, h, mul_zero]))
    · exact .inr (mul_eq_zero_of_right _ (by rw [eval_dehom_scale hB v h₁, h, mul_zero]))
  have shift {G : MvPolynomial (Fin 3) ℂ} {e : ℕ} (hG : G.IsHomogeneous e) :
      (X 1 * X 0 * G : MvPolynomial (Fin 3) ℂ).IsHomogeneous (1 + 1 + e) :=
    ((isHomogeneous_X ℂ (1 : Fin 3)).mul (isHomogeneous_X ℂ (0 : Fin 3))).mul hG
  rcases prime _ _ _ _ (shift hA) (shift hB) both with h | h
  · exact false_of_vanishing off hF (exists_root_of_monic hg hQ₀) h
  · exact false_of_vanishing off (by rw [hF, mul_comm (dehom A)])
      (exists_root_of_monic hf hP₀) h

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory MvPolynomial PlaneEquation
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

/-! ### Forms on the image of an irreducible complex curve -/

/-- The complex base change of a smooth curve with path connected complex points is irreducible. -/
private theorem irreducible_of_cart {R : Type} [CommRing R] {x : R →+* ℂ} {C : SchFT R}
    [Smooth C.π] [PathConnectedSpace (C.pt (Sp.pt x))] {D : SchFT ℂ}
    (a : SFT.Cart (Sp.map x) D C) : IrreducibleSpace D.X := by
  have := a.smooth_π
  let e := a.ptHomeo (s := Sp.pt (.id ℂ)) (t := Sp.pt x)
    (by rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp])
  have : ConnectedSpace (D.pt (Sp.pt (.id ℂ))) := e.connectedSpace_iff.mpr inferInstance
  exact D.irreducibleSpace_of_complex (Sp.pt (.id ℂ))

private theorem mem_range_iff (Z : PSpace.Embedded (Sp ℂ) (Fin 3))
    (y : (PSpace.rel (Fin 3) (Sp ℂ)).ratPt) :
    y.val.support ∈ Set.range (PSpace.relLift Z.sft Z.j).hom ↔
      PSpace.relPt y ∈ Z.image (Sp.pt (.id ℂ)) := by
  have key : y ∈ Set.range (PSpace.relLift Z.sft Z.j).pt ↔
      y.val.support ∈ Set.range (PSpace.relLift Z.sft Z.j).hom :=
    (PSpace.relLift Z.sft Z.j).ratPt_mem_range y
  refine key.symm.trans ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, (PSpace.relPt_relLift (X := Z.sft) Z.j x).symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, PSpace.relPt_injective (s := Sp.pt (.id ℂ))
      ((PSpace.relPt_relLift (X := Z.sft) Z.j x).trans hx)⟩

private theorem mem_model {R : Type} [CommRing R] {d : ℕ} (a : Terms d → R) (x : R →+* ℂ)
    {y : (PSpace (Fin 3)).pt ℂ} {v : Fin 3 → ℂ} (hv : PSpace.Rep y v) :
    y ∈ (model a).image (Sp.pt x) ↔ eval v (form (x ∘ a)) = 0 := by
  rw [point_iff a _ hv, Sp.toRingHom_pt, eval₂_eq_eval_map, map_form]

/-- The points of `D` over the zeros of a form are the complex points of a closed set. -/
private theorem exists_closed {D : SchFT ℂ} (u : D ⟶ PSpace.rel (Fin 3) (Sp ℂ))
    {G : MvPolynomial (Fin 3) ℂ} {e : ℕ} (hG : G.IsHomogeneous e) :
    ∃ K : Set D.X, IsClosed K ∧ ∀ (y : D.ratPt) (v : Fin 3 → ℂ),
      PSpace.Rep (PSpace.relPt (u.pt y)) v → (y.val.support ∈ K ↔ eval v G = 0) := by
  obtain ⟨a, rfl⟩ : ∃ a : Terms e → ℂ, form a = G := ⟨_, form_coeff hG⟩
  have : IsClosedImmersion (PSpace.relLift (model a).sft (model a).j).hom := (model a).closed
  refine ⟨u.hom ⁻¹' Set.range (PSpace.relLift (model a).sft (model a).j).hom,
    (PSpace.relLift (model a).sft (model a).j).hom.isClosedEmbedding.isClosed_range.preimage
      u.hom.continuous, fun y v hv => ?_⟩
  have h := (mem_range_iff (model a) (u.pt y)).trans (mem_model a (.id ℂ) hv)
  rw [RingHom.coe_id, Function.id_comp] at h
  exact h

/-- If at each point of an irreducible curve in the plane one of two forms vanishes, then one of
the two vanishes at all points of the curve. -/
private theorem form_vanishes {D : SchFT ℂ} [IrreducibleSpace D.X]
    (u : D ⟶ PSpace.rel (Fin 3) (Sp ℂ)) {G₁ G₂ : MvPolynomial (Fin 3) ℂ} {e₁ e₂ : ℕ}
    (h₁ : G₁.IsHomogeneous e₁) (h₂ : G₂.IsHomogeneous e₂)
    (h : ∀ (y : D.ratPt) (v : Fin 3 → ℂ), PSpace.Rep (PSpace.relPt (u.pt y)) v →
      eval v G₁ = 0 ∨ eval v G₂ = 0) :
    (∀ (y : D.ratPt) (v : Fin 3 → ℂ), PSpace.Rep (PSpace.relPt (u.pt y)) v → eval v G₁ = 0) ∨
      ∀ (y : D.ratPt) (v : Fin 3 → ℂ), PSpace.Rep (PSpace.relPt (u.pt y)) v → eval v G₂ = 0 := by
  obtain ⟨K₁, c₁, k₁⟩ := exists_closed u h₁
  obtain ⟨K₂, c₂, k₂⟩ := exists_closed u h₂
  have dense : DenseRange fun y : D.ratPt => y.val.support := D.denseRange_ratPt
  have cover : (Set.univ : Set D.X) ⊆ K₁ ∪ K₂ := by
    rw [← dense.closure_range]
    refine closure_minimal ?_ (c₁.union c₂)
    rintro _ ⟨y, rfl⟩
    obtain ⟨v, hv⟩ := PSpace.exists_rep (PSpace.relPt (u.pt y))
    exact (h y v hv).imp (k₁ y v hv).mpr (k₂ y v hv).mpr
  have pre : IsPreirreducible (Set.univ : Set D.X) := PreirreducibleSpace.isPreirreducible_univ
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp pre K₁ K₂ c₁ c₂ cover with hK | hK
  · exact .inl fun y v hv => (k₁ y v hv).mp (hK (Set.mem_univ _))
  · exact .inr fun y v hv => (k₂ y v hv).mp (hK (Set.mem_univ _))

/-! ### The curve of a plane spread -/

private theorem relPt_curve {R : Type} [CommRing R] {x : R →+* ℂ} {D : SchFT ℂ} {C Z : SchFT R}
    (c : SFT.Cart (Sp.map x) D C) (φ : C ⟶ Z) (M : PSpace.Embedded (Sp R) (Fin 3))
    (m : Z ⟶ M.sft) (y : D.ratPt) :
    PSpace.relPt ((PSpace.relLift D (c.hom ≫ φ.hom ≫ m.hom ≫ M.j)).pt y) =
      M.incl ((m.an _) (φ.an _ (c.ratEquiv y))) := by
  have h : (c.hom ≫ φ.hom ≫ m.hom ≫ M.j).pt y.val =
      M.j.pt (m.hom.pt (φ.hom.pt (c.hom.pt y.val))) := by
    rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp, Scheme.pt.pt_comp]
  exact (PSpace.relPt_relLift _ y).trans h

/-- On the generic complex fibre the curve and the joining line cover the plane image. -/
private theorem exists_preimage {R : Type} [CommRing R] {x : R →+* ℂ} (S : PlaneSpread R x)
    (z : S.Z.pt (Sp.pt x)) : ∃ y : S.C.pt (Sp.pt x) ⊕ S.L.pt (Sp.pt x),
      Sum.elim (S.φ.an (Sp.pt x)) (S.ℓ.an (Sp.pt x)) y = z := by
  by_cases hz : ∀ (e : ((S.o ⊕ S.a) ⊕ Unit) ⊕ Unit) (w : (SFT.base (Sp R)).pt (Sp.pt x)),
      z ≠ planeNode S.φ S.ℓ S.r S.b S.k S.Q S.P S.jQ S.jP e w
  · exact (S.off₀ z hz).exists
  · push Not at hz
    obtain ⟨e, w, rfl⟩ := hz
    exact ⟨planeBranch S.r S.b S.k S.Q S.P S.jQ S.jP true e w, rfl⟩

namespace PlaneSpread.Source

variable {H : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom} {d : ℕ}

/-- The complex curve is irreducible, the equation vanishes on its image in the plane, and every
zero of the equation off the joining line is the image of a point of the curve. -/
private theorem exists_curve (W : S.Source d) :
    ∃ (D : SchFT ℂ) (_ : IrreducibleSpace D.X) (u : D ⟶ PSpace.rel (Fin 3) (Sp ℂ)),
      (∀ (y : D.ratPt) (v : Fin 3 → ℂ), PSpace.Rep (PSpace.relPt (u.pt y)) v →
        eval v (form ((H.loc s₀).toRingHom ∘ W.a)) = 0) ∧
      ∀ v : Fin 3 → ℂ, v 0 ≠ 0 → eval v (form ((H.loc s₀).toRingHom ∘ W.a)) = 0 →
        ∃ y : D.ratPt, PSpace.Rep (PSpace.relPt (u.pt y)) v := by
  obtain ⟨D, ⟨c⟩⟩ : ∃ D : SchFT ℂ, Nonempty (SFT.Cart (Sp.map (H.loc s₀).toRingHom) D S.C) :=
    ⟨_, ⟨SFT.cart S.C (Sp.map (H.loc s₀).toRingHom)⟩⟩
  have value (y : D.ratPt) := relPt_curve c S.φ (model W.a) W.m.hom y
  refine ⟨D, irreducible_of_cart c,
    PSpace.relLift D (c.hom ≫ S.φ.hom ≫ W.m.hom.hom ≫ (model W.a).j),
    fun y v hv => ?_, fun v h₀ hF => ?_⟩
  · rw [value] at hv
    exact (mem_model W.a (H.loc s₀).toRingHom hv).mp ⟨_, rfl⟩
  · have rep := PSpace.rep_ofVec v (PSpace.unimod_of_isUnit (i := 0) (isUnit_iff_ne_zero.mpr h₀))
    obtain ⟨p, hp⟩ := (mem_model W.a (H.loc s₀).toRingHom rep).mpr hF
    obtain ⟨z, rfl⟩ := W.m.hom.pt_bijective.2 p
    rw [← hp] at rep
    obtain ⟨q | l, rfl⟩ := exists_preimage S z
    · obtain ⟨y, rfl⟩ := c.ratEquiv.surjective q
      exact ⟨y, by rw [value]; exact rep⟩
    · obtain ⟨e, he⟩ := W.onLine
      have rep' : PSpace.Rep (PSpace.relPt (JoiningSection.Nodes.line (e l))) v := by
        rw [← he l]
        exact rep
      exact absurd (((PSpace.relEmb_pt_range (Fin.succEmb 2) rep').mp ⟨e l, rfl⟩) 0
        (by simp [Fin.coe_succEmb, Fin.range_succ])) h₀

/-- The equation of the joined plane curve over the generic complex point is `y` times a form of
degree `d - 1`, because it vanishes on the joining line `y = 0`. The second factor is the equation
of the curve component. -/
theorem exists_component (W : S.Source d) :
    ∃ c : Terms (d - 1) → ℂ, form ((H.loc s₀).toRingHom ∘ W.a) = X 0 * form c := by
  have hdvd : (X 0 : MvPolynomial (Fin 3) ℂ) ∣ form ((H.loc s₀).toRingHom ∘ W.a) := by
    rw [form]
    refine Finset.dvd_sum fun t _ => X_dvd_monomial.mpr ?_
    by_cases h : t.val 0 = 0
    · exact .inl (by rw [Function.comp_apply, W.line t h, map_zero])
    · exact .inr h
  obtain ⟨G, hG⟩ := hdvd
  have hom : G.IsHomogeneous (d - 1) := by
    intro m hm
    have h : (form ((H.loc s₀).toRingHom ∘ W.a)).coeff (Finsupp.single 0 1 + m) ≠ 0 := by
      rw [hG]
      exact fun e => hm ((coeff_X_mul m 0 G).symm.trans e)
    have hw := homogeneous ((H.loc s₀).toRingHom ∘ W.a) h
    simp only [map_add, Finsupp.weight_single, Pi.one_apply, smul_eq_mul, mul_one] at hw
    omega
  exact ⟨fun m => G.coeff m.val, by rw [form_coeff hom, hG]⟩

/-- The affine equation of the curve component in the chart `z = 1`, read as a polynomial in the
ordinate `y` over the polynomials in the abscissa `x`, is irreducible. -/
theorem curve_irreducible (W : S.Source d) {c : Terms (d - 1) → ℂ}
    (h : form ((H.loc s₀).toRingHom ∘ W.a) = X 0 * form c) :
    Irreducible (Comb.shear 0 (PlaneTest.dehom (form c))) := by
  have hd := W.hd
  have off := W.node.off
  rw [h] at off
  obtain ⟨D, irr, u, onF, onto⟩ := exists_curve W
  rw [h] at onF onto
  refine irreducible_of_prime (by omega) (W.node.monic_component h) off
    fun G₁ G₂ e₁ e₂ h₁ h₂ hv => ?_
  exact (form_vanishes u h₁ h₂ fun y v r => hv v (onF y v r)).imp
    (fun k v h₀ hF => (onto v h₀ hF).elim fun y r => k y v r)
    (fun k v h₀ hF => (onto v h₀ hF).elim fun y r => k y v r)

end PlaneSpread.Source

end SectionConjecture.LogBound.PlaneAnchor.Relative
