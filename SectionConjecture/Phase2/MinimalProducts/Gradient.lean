import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import SectionConjecture.Phase2.FiniteProjection.Factor
import SectionConjecture.Phase2.MinimalProducts.Admissible

/-!
# Independent gradients of forms of bounded degree

Let `p` be a homogeneous prime ideal of height `c` in a polynomial ring over an algebraically closed
field of characteristic zero, cut out in degree `D`. There are `c` forms in `p` of degree bounded in
terms of `D` and the number of variables whose gradients are linearly independent at some zero of
`p` (`exists_independent_gradients`). This replaces the smooth points and the bounded conormal
spaces in §5 of *The Abelian Zilber–Pink Conjecture* (24 September 2026, `05-minimal.tex`, proof of
`prop:minimal-products` (2)).

Take linear forms `t` which define a finite projection of the cone of `p`, and a linear form `s`. A
monic relation of `s` over `t` of least degree is a form `G` in `p`. Its derivative in a direction
`w` on which the forms `t` vanish and `s` takes the value one is the derivative of the relation at
`s`, which is not in `p` by minimality (`exists_transversal_form`). For a basis `w` of the common
kernel of the forms `t` and the dual linear forms `s`, the matrix of derivatives is diagonal.

The last lemmas pass from the rank of a family of gradients to a nonvanishing minor.
-/

open MvPolynomial

namespace SectionConjecture.Phase2.MinimalProducts

open FiniteProjection

variable {k σ : Type} [Field k] [Fintype σ]

/-- The derivative of polynomials in the direction `w`. -/
noncomputable def dirDeriv (w : σ → k) : Derivation k (MvPolynomial σ k) (MvPolynomial σ k) :=
  ∑ j, (C (w j) : MvPolynomial σ k) • pderiv j

/-- The directional derivative is the sum of the partial derivatives multiplied by the
corresponding coordinates of the direction. -/
theorem dirDeriv_apply (w : σ → k) (P : MvPolynomial σ k) :
    dirDeriv w P = ∑ j, C (w j) * pderiv j P := by
  rw [dirDeriv, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  rfl

/-- The value of a directional derivative is the scalar product of the direction with the
evaluated gradient. -/
theorem eval_dirDeriv (w v : σ → k) (P : MvPolynomial σ k) :
    eval v (dirDeriv w P) = ∑ j, w j * eval v (pderiv j P) := by
  simp [dirDeriv_apply, map_sum]

/-- The directional derivative of a linear form is the constant polynomial given by its value
on the direction. -/
theorem dirDeriv_lin (w s : σ → k) : dirDeriv w (lin s) = C (∑ j, s j * w j) := by
  classical
  rw [dirDeriv_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : pderiv j (lin s) = C (s j) := by
    simp [lin, Derivation.leibniz, pderiv_X, Pi.single_apply]
  rw [this, ← C_mul, mul_comm]

variable {r : ℕ}

/-- Polynomials in the linear forms `t` are constant in the directions on which `t` vanishes. -/
theorem dirDeriv_aeval_lin {t : Fin r → σ → k} {w : σ → k} (hw : ∀ i, ∑ j, t i j * w j = 0)
    (Q : MvPolynomial (Fin r) k) : dirDeriv w (aeval (fun i => lin (t i)) Q) = 0 := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact Derivation.map_algebraMap _ a
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul_X a i ha =>
    rw [map_mul, Derivation.leibniz, ha, aeval_X, dirDeriv_lin, hw, map_zero, smul_zero, smul_zero,
      add_zero]

/-- The value at the linear form `s` of a polynomial over the polynomials in the forms `t`. -/
noncomputable def relEval (t : Fin r → σ → k) (s : σ → k) :
    Polynomial (MvPolynomial (Fin r) k) →+* MvPolynomial σ k :=
  Polynomial.eval₂RingHom (aeval fun i => lin (t i)).toRingHom (lin s)

/-- A polynomial relation evaluated at a linear form is the sum of the substituted coefficients
times the corresponding powers of that form. -/
theorem relEval_apply (t : Fin r → σ → k) (s : σ → k) (g : Polynomial (MvPolynomial (Fin r) k)) :
    relEval t s g =
      ∑ i ∈ Finset.range (g.natDegree + 1), aeval (fun i => lin (t i)) (g.coeff i) * lin s ^ i :=
  Polynomial.eval₂_eq_sum_range _ _

/-- The chain rule for `relEval` in a direction on which the forms `t` vanish. -/
theorem dirDeriv_relEval {t : Fin r → σ → k} {w : σ → k} (hw : ∀ i, ∑ j, t i j * w j = 0)
    (s : σ → k) (g : Polynomial (MvPolynomial (Fin r) k)) :
    dirDeriv w (relEval t s g) = relEval t s g.derivative * C (∑ j, s j * w j) := by
  induction g using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, add_mul]
  | monomial n a =>
    have h (m : ℕ) (b : MvPolynomial (Fin r) k) : relEval t s (Polynomial.monomial m b) =
        aeval (fun i => lin (t i)) b * lin s ^ m := Polynomial.eval₂_monomial _ _
    rw [Polynomial.derivative_monomial, h, h, Derivation.leibniz, dirDeriv_aeval_lin hw,
      Derivation.leibniz_pow, dirDeriv_lin]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_mul, map_natCast]
    ring

/-- The coefficients of `g` are homogeneous, so that its value at a linear form is a form. -/
def HomCoeffs (g : Polynomial (MvPolynomial (Fin r) k)) : Prop :=
  ∀ i ≤ g.natDegree, (g.coeff i).IsHomogeneous (g.natDegree - i)

/-- A relation whose coefficients have complementary homogeneous degrees evaluates at linear
forms to a homogeneous polynomial of its natural degree. -/
theorem HomCoeffs.isHomogeneous {g : Polynomial (MvPolynomial (Fin r) k)} (hg : HomCoeffs g)
    (t : Fin r → σ → k) (s : σ → k) : (relEval t s g).IsHomogeneous g.natDegree := by
  rw [relEval_apply]
  refine IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : (aeval (fun i => lin (t i)) (g.coeff i)).IsHomogeneous (1 * (g.natDegree - i)) :=
    (hg i hi).aeval _ fun i => isHomogeneous_lin (t i)
  have h2 := h1.mul ((isHomogeneous_lin s).pow i)
  rwa [one_mul, one_mul, Nat.sub_add_cancel hi] at h2

variable [IsAlgClosed k] [CharZero k]

/-- **A transversal form.** For a finite projection `t` of the cone of `p` and a linear form `s`
there is a form in `p` of bounded degree which only depends on `t` and `s`, and whose derivative in
the directions on which `t` vanishes and `s` is one does not lie in `p`. -/
theorem exists_transversal_form {D : ℕ} {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime]
    (hh : IsHom p) (hD : CutBy D p) (hr : p.height + r = Fintype.card σ) (hr0 : 0 < r)
    {t : Fin r → σ → k} (ht : NoZero p t) (s : σ → k) :
    ∃ e ≤ relDeg (Fintype.card σ) D, ∃ G ∈ p, G.IsHomogeneous e ∧
      ∀ w : σ → k, (∀ i, ∑ j, t i j * w j = 0) →
        (∑ j, s j * w j = 1 → dirDeriv w G ∉ p) ∧ (∑ j, s j * w j = 0 → dirDeriv w G = 0) := by
  classical
  let S (N : ℕ) : Prop := ∃ g : Polynomial (MvPolynomial (Fin r) k), g.Monic ∧ g.natDegree = N ∧
    HomCoeffs g ∧ relEval t s g ∈ p
  have hex : ∃ N ≤ relDeg (Fintype.card σ) D, S N := by
    by_cases hs : lin s ∈ p
    · refine ⟨1, one_le_relDeg _ _, Polynomial.X, Polynomial.monic_X, Polynomial.natDegree_X,
        fun i hi => ?_, by simpa [relEval] using hs⟩
      rw [Polynomial.natDegree_X] at hi ⊢
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simpa using isHomogeneous_zero (Fin r) k 1
      · simpa using isHomogeneous_one (Fin r) k
    · obtain ⟨g, h1, h2, -, h3, h4⟩ :=
        exists_monic_relation hh hD.minOver hr hr0 ht (isHomogeneous_lin s) hs
      exact ⟨_, h2, g, h1, rfl, fun i hi => by simpa using h3 i hi, by rwa [relEval_apply]⟩
  obtain ⟨N₀, hN₀, hSN₀⟩ := hex
  have hS : ∃ N, S N := ⟨N₀, hSN₀⟩
  obtain ⟨g, hgm, hgN, hgh, hgp⟩ := Nat.find_spec hS
  have hmin := fun m => Nat.find_min hS (m := m)
  set N := Nat.find hS
  have hN0 : N ≠ 0 := by
    intro h0
    rw [Polynomial.eq_one_of_monic_natDegree_zero hgm (hgN.trans h0), map_one] at hgp
    exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr hgp)
  -- the derivative is not in `p`
  have hder : relEval t s g.derivative ∉ p := by
    intro hd
    have hNk : (N : k) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    let h : Polynomial (MvPolynomial (Fin r) k) := Polynomial.C (C (N : k)⁻¹) * g.derivative
    have hco (i : ℕ) : h.coeff i = C ((N : k)⁻¹ * (i + 1)) * g.coeff (i + 1) := by
      simp only [h, Polynomial.coeff_C_mul, Polynomial.coeff_derivative, map_mul, map_add,
        map_natCast, map_one]
      ring
    have hd1 : h.natDegree ≤ N - 1 := (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_derivative_le g).trans_eq (by rw [hgN]))
    have hc1 : h.coeff (N - 1) = 1 := by
      have h1 : N - 1 + 1 = N := by omega
      have h2 : ((N - 1 : ℕ) : k) + 1 = N := by exact_mod_cast congrArg (Nat.cast (R := k)) h1
      have h3 : g.coeff N = 1 := by rw [← hgN]; exact hgm.coeff_natDegree
      rw [hco, h1, h2, inv_mul_cancel₀ hNk, h3, map_one, one_mul]
    have hhm : h.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hd1 hc1
    have hhd : h.natDegree = N - 1 := le_antisymm hd1
      (Polynomial.le_natDegree_of_ne_zero (by rw [hc1]; exact one_ne_zero))
    refine hmin (N - 1) (by omega) ⟨h, hhm, hhd, fun i hi => ?_, ?_⟩
    · rw [hhd] at hi ⊢
      rw [hco]
      have h1 := (isHomogeneous_C (Fin r) ((N : k)⁻¹ * (i + 1))).mul
        (hgh (i + 1) (by omega))
      rwa [zero_add, hgN, show N - (i + 1) = N - 1 - i by omega] at h1
    · rw [map_mul]
      exact p.mul_mem_left _ hd
  refine ⟨N, (Nat.find_min' hS hSN₀).trans hN₀, relEval t s g, hgp, hgN ▸ hgh.isHomogeneous t s,
    fun w hw => ⟨fun h1 => ?_, fun h0 => ?_⟩⟩
  · rwa [dirDeriv_relEval hw, h1, map_one, mul_one]
  · rw [dirDeriv_relEval hw, h0, map_zero, mul_zero]

/-- **Independent gradients.** A homogeneous prime ideal of height `c` with a nonzero zero, cut out
in degree `D`, contains at least `c` forms of bounded degree whose gradients are linearly
independent at some zero of the ideal. -/
theorem exists_independent_gradients {D c : ℕ} {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime]
    (hh : IsHom p) (hD : CutBy D p) (hr : p.height + r = Fintype.card σ) (hr0 : 0 < r)
    (hc : p.height = c) :
    ∃ m, c ≤ m ∧ ∃ G : Fin m → MvPolynomial σ k,
      (∀ a, G a ∈ p ∧ ∃ e ≤ relDeg (Fintype.card σ) D, (G a).IsHomogeneous e) ∧
        ∃ v ∈ zeroLocus k p, LinearIndependent k fun a j => eval v (pderiv j (G a)) := by
  classical
  -- the finite projection
  obtain ⟨t, -, ht⟩ := exists_forms_submodule (fun _ : Unit => p) ⊤ (fun _ w _ hL => by
    funext j
    simpa [Pi.single_apply] using hL (Pi.single j 1) trivial) r
  have hN : NoZero p fun i : Fin r => t i := fun w hw h => by
    refine noZero_of_section hh (t := t) (m := r) (fun a ha => ?_) hw fun i hi => h ⟨i, hi⟩
    exact (ht r le_rfl () a ha).imp_right fun h => hr ▸ h
  -- the directions on which the forms vanish
  let T : (σ → k) →ₗ[k] (Fin r → k) := Matrix.mulVecLin (Matrix.of fun i : Fin r => t i)
  let b := Module.finBasis k (LinearMap.ker T)
  have hbT (a) (i : Fin r) : ∑ j, t i j * (b a : σ → k) j = 0 := congrFun (b a).2 i
  have hcm : c ≤ Module.finrank k (LinearMap.ker T) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker T
    have h2 := Submodule.finrank_le (LinearMap.range T)
    rw [Module.finrank_fintype_fun_eq_card] at h1
    rw [Module.finrank_fin_fun] at h2
    rw [hc] at hr
    have h3 : c + r = Fintype.card σ := by exact_mod_cast hr
    omega
  -- the dual linear forms
  obtain ⟨g, hg'⟩ := LinearMap.exists_extend b.equivFun.toLinearMap
  have hg (x : LinearMap.ker T) : g x = b.equivFun x := LinearMap.congr_fun hg' x
  let s (a) (j : σ) : k := g (Pi.single j 1) a
  have hs (a) (x : σ → k) : ∑ j, s a j * x j = g x a := by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hsb (a a') : ∑ j, s a j * (b a' : σ → k) j = if a' = a then 1 else 0 := by
    rw [hs, hg, Module.Basis.equivFun_self]
  choose e he G hGp hGe hG using fun a => exists_transversal_form hh hD hr hr0 hN (s a)
  -- a general zero
  have hprod : ∏ a, dirDeriv (b a : σ → k) (G a) ∉ p := fun h => by
    obtain ⟨a, -, ha⟩ := hp.prod_mem_iff.mp h
    exact (hG a _ (hbT a)).1 (by rw [hsb, ite_eq_left rfl]) ha
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ zeroLocus k p, eval v (∏ a, dirDeriv (b a : σ → k) (G a)) ≠ 0 := by
    by_contra! h
    refine hprod ?_
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) p, mem_vanishingIdeal_iff]
    exact h
  rw [map_prod] at hv0
  refine ⟨_, hcm, G, fun a => ⟨hGp a, e a, he a, hGe a⟩, v, hv, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro l hl a
  have h1 := congrArg (fun x : σ → k => ∑ j, (b a : σ → k) j * x j) hl
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, Finset.mul_sum] at h1
  rw [Finset.sum_comm] at h1
  have h2 (a') : ∑ j, (b a : σ → k) j * (l a' * eval v (pderiv j (G a'))) =
      l a' * eval v (dirDeriv (b a : σ → k) (G a')) := by
    rw [eval_dirDeriv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [Finset.sum_congr rfl fun a' _ => h2 a', Finset.sum_eq_single a] at h1
  · exact (mul_eq_zero.mp h1).resolve_right (Finset.prod_ne_zero_iff.mp hv0 a (Finset.mem_univ a))
  · intro a' _ hne
    rw [(hG a' _ (hbT a)).2 (by rw [hsb, ite_eq_right hne.symm]), map_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ a) h

omit [Fintype σ] [IsAlgClosed k] [CharZero k] in
/-- A family whose span has dimension at least `c` has `c` independent members. -/
theorem exists_linearIndependent_comp {ι V : Type} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {v : ι → V} {c : ℕ}
    (h : c ≤ Module.finrank k (Submodule.span k (Set.range v))) :
    ∃ a : Fin c → ι, LinearIndependent k (v ∘ a) := by
  obtain ⟨κ, a, -, hs, hl⟩ := exists_linearIndependent' k v
  have := hl.finite
  have := Fintype.ofFinite κ
  rw [← hs, finrank_span_eq_card hl, ← Fintype.card_fin c] at h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨a ∘ f, hl.comp f f.injective⟩

omit [IsAlgClosed k] [CharZero k] in
/-- **A nonvanishing minor** of a family of vectors whose span has dimension at least `c`. -/
theorem exists_minor_ne_zero {ι : Type} {v : ι → σ → k} {c : ℕ}
    (h : c ≤ Module.finrank k (Submodule.span k (Set.range v))) :
    ∃ (a : Fin c → ι) (b : Fin c → σ), (Matrix.of fun i j => v (a i) (b j)).det ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_linearIndependent_comp h
  let M : Matrix (Fin c) σ k := Matrix.of (v ∘ a)
  have h1 : M.rank = c := by
    have := LinearIndependent.rank_matrix (M := M) ha
    simpa using this
  rw [Matrix.rank_eq_finrank_span_cols] at h1
  obtain ⟨b, hb⟩ := exists_linearIndependent_comp h1.ge
  exact ⟨a, b, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp hb)).ne_zero⟩

omit [IsAlgClosed k] [CharZero k] in
/-- A nonvanishing minor bounds the dimension of the span from below. -/
theorem le_finrank_of_minor_ne_zero {ι : Type} {v : ι → σ → k} {c : ℕ} (a : Fin c → ι)
    (b : Fin c → σ) (h : (Matrix.of fun i j => v (a i) (b j)).det ≠ 0) :
    c ≤ Module.finrank k (Submodule.span k (Set.range v)) := by
  have h1 : LinearIndependent k fun i j => v (a i) (b j) :=
    Matrix.linearIndependent_rows_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  have h2 : LinearIndependent k (v ∘ a) :=
    LinearIndependent.of_comp (LinearMap.funLeft k k b) h1
  have h3 := finrank_span_eq_card h2
  rw [Fintype.card_fin] at h3
  rw [← h3]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range a v))

omit [Fintype σ] [IsAlgClosed k] [CharZero k] in
/-- The gradient of a linear combination is the linear combination of the gradients. -/
theorem gradient_mem_span {ι : Type} {f : ι → MvPolynomial σ k} {P : MvPolynomial σ k}
    (hP : P ∈ Submodule.span k (Set.range f)) (v : σ → k) :
    (fun j => eval v (pderiv j P)) ∈
      Submodule.span k (Set.range fun a j => eval v (pderiv j (f a))) := by
  let T : MvPolynomial σ k →ₗ[k] σ → k :=
    LinearMap.pi fun j => (aeval v).toLinearMap ∘ₗ (pderiv (R := k) j).toLinearMap
  have h := Submodule.mem_map_of_mem (f := T) hP
  rw [Submodule.map_span, ← Set.range_comp] at h
  exact h

/-- **A minor which is not in the ideal.** If the span of a family of polynomials contains the forms
in `p` of degree at most `relDeg (Fintype.card σ) D`, some minor of size the height of `p` of the
gradients of the family does not lie in `p`. -/
theorem exists_minor_notMem {D c : ℕ} {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime]
    (hh : IsHom p) (hD : CutBy D p) (hne : ∃ v ∈ zeroLocus k p, v ≠ 0) (hc : p.height = c)
    {ι : Type} {f : ι → MvPolynomial σ k}
    (hf : ∀ e ≤ relDeg (Fintype.card σ) D, ∀ P ∈ p, P.IsHomogeneous e →
      P ∈ Submodule.span k (Set.range f)) :
    ∃ (a : Fin c → ι) (b : Fin c → σ),
      (Matrix.of fun i j => pderiv (b j) (f (a i))).det ∉ p := by
  obtain ⟨d, hd⟩ := exists_height_add_one hh hne
  obtain ⟨m, hm, G, hG, v, hv, hl⟩ := exists_independent_gradients hh hD (r := d + 1)
    (by rw [← hd]; push_cast; ring) d.succ_pos hc
  have h1 : c ≤ Module.finrank k (Submodule.span k (Set.range fun a j =>
      eval v (pderiv j (f a)))) := by
    refine hm.trans ?_
    have h2 := finrank_span_eq_card hl
    rw [Fintype.card_fin] at h2
    rw [← h2]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨a, rfl⟩
    obtain ⟨hGp, e, he, hGe⟩ := hG a
    exact gradient_mem_span (hf e he _ hGp hGe) v
  obtain ⟨a, b, hab⟩ := exists_minor_ne_zero h1
  refine ⟨a, b, fun h => hab ?_⟩
  have h3 : eval v (Matrix.of fun i j => pderiv (b j) (f (a i))).det = 0 := hv _ h
  rw [RingHom.map_det] at h3
  exact h3

omit [CharZero k] in
/-- The rank of the gradients of elements of a prime ideal at a zero is at most the height. -/
theorem finrank_gradients_le {c : ℕ} {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime]
    (hc : p.height = c) {ι : Type} {f : ι → MvPolynomial σ k} (hf : ∀ a, f a ∈ p) {v : σ → k}
    (hv : v ∈ zeroLocus k p) :
    Module.finrank k (Submodule.span k (Set.range fun a j => eval v (pderiv j (f a)))) ≤ c := by
  have hI : vanishingIdeal k (zeroLocus k p) = p := IsPrime.vanishingIdeal_zeroLocus p
  have : (vanishingIdeal k (zeroLocus k p)).IsPrime := hI.symm ▸ hp
  have h1 := Submodule.finrank_le (Submodule.span k (Set.range fun a j => eval v (pderiv j (f a))))
  rw [Module.finrank_fintype_fun_eq_card] at h1
  have h2 := card_le_height_add_of_rank (fun a => hI.symm ▸ hf a) hv (Nat.add_sub_cancel' h1)
  rw [hI, hc] at h2
  have h3 : Fintype.card σ ≤ c + (Fintype.card σ - Module.finrank k (Submodule.span k
    (Set.range fun a j => eval v (pderiv j (f a))))) := by exact_mod_cast h2
  omega

end SectionConjecture.Phase2.MinimalProducts
