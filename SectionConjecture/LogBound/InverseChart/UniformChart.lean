import SectionConjecture.LogBound.InverseChart.Majorant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A uniform exponential estimate on a family of étale Taylor maps

The base chart and the finite list of regular functions are fixed.
The centre and absolute value may vary. A nonconstant coordinate
is either frozen or varied by one of the ordinary variables.

This file follows trperiod 779–795 and 982–1013. Formal unramifiedness over the polynomial ring
writes the differences of fixed generators in the diagonal algebra `R ⊗ R` as one quadratic
system whose coefficients are fixed functions on the chart. Evaluated at a centre, it becomes an
implicit system for the Taylor expansion whose cost is bounded by the values of those functions
there. The majorant estimate then bounds all Taylor coefficients of positive degree
exponentially, uniformly in the centre and the absolute value.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

open MvPowerSeries
open scoped TensorProduct Pointwise

noncomputable section

section Augmentation

variable {S A σ : Type} [CommRing S] [CommRing A] [Algebra S A] (q : A →ₐ[S] S) (y : σ → A)

/-- Centred generators of an augmented algebra generate its augmentation ideal. -/
theorem ker_eq_span_of_adjoin_eq_top (hy : Algebra.adjoin S (Set.range y) = ⊤)
    (h₀ : ∀ i, q (y i) = 0) : RingHom.ker q = Ideal.span (Set.range y) := by
  let K := Ideal.span (Set.range y)
  refine le_antisymm (fun a ha => ?_) (Ideal.span_le.mpr ?_)
  · have hx : a ∈ Algebra.adjoin S (Set.range y) := by simp [hy]
    have h : a - algebraMap S A (q a) ∈ K := by
      refine Algebra.adjoin_induction (p := fun r _ => r - algebraMap S A (q r) ∈ K)
        ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        rw [h₀, map_zero, sub_zero]
        exact Ideal.subset_span (Set.mem_range_self i)
      · intro r
        simp
      · intro r s _ _ hr hs
        rw [map_add, map_add, add_sub_add_comm]
        exact K.add_mem hr hs
      · intro r s _ _ hr hs
        rw [map_mul, map_mul, show r * s - algebraMap S A (q r) * algebraMap S A (q s) =
          r * (s - algebraMap S A (q s)) + algebraMap S A (q s) * (r - algebraMap S A (q r))
          by ring]
        exact K.add_mem (K.mul_mem_left _ hs) (K.mul_mem_left _ hr)
    rwa [show q a = 0 from ha, map_zero, sub_zero] at h
  · rintro _ ⟨i, rfl⟩
    exact h₀ i

/-- Elements of the squared augmentation ideal are quadratic in centred generators. -/
theorem exists_quadratic_of_mem_sq [Fintype σ] (hy : Algebra.adjoin S (Set.range y) = ⊤)
    (h₀ : ∀ i, q (y i) = 0) {a : A} (ha : a ∈ RingHom.ker q ^ 2) :
    ∃ P : σ × σ → MvPolynomial σ S,
      ∑ e, MvPolynomial.aeval y (P e) * (y e.1 * y e.2) = a := by
  have hw : Set.range y * Set.range y = Set.range fun e : σ × σ => y e.1 * y e.2 := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨(i, j), rfl⟩
    · rintro ⟨⟨i, j⟩, rfl⟩
      exact Set.mul_mem_mul (Set.mem_range_self i) (Set.mem_range_self j)
  rw [sq, ker_eq_span_of_adjoin_eq_top q y hy h₀, Ideal.span_mul_span, hw] at ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp ha
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top] at hy
  choose P hP using fun e => hy (c e)
  exact ⟨P, by simpa only [hP] using hc⟩

/-- Modulo the squared augmentation ideal, the linear coefficients can be taken in the scalars. -/
theorem exists_linear_of_mem_sup {ι : Type} [Fintype ι] (x : ι → A) (hx : ∀ l, q (x l) = 0)
    {a : A} (ha : a ∈ Ideal.span (Set.range x) ⊔ RingHom.ker q ^ 2) :
    ∃ L : ι → S, a - ∑ l, L l • x l ∈ RingHom.ker q ^ 2 := by
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hs
  refine ⟨fun l => q (c l), ?_⟩
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  refine Ideal.add_mem _ (Ideal.sum_mem _ fun l _ => ?_) ht
  rw [Algebra.smul_def, ← sub_mul, sq]
  exact Ideal.mul_mem_mul (by simp [RingHom.mem_ker]) (hx l)

end Augmentation

/-- Formal unramifiedness: ring maps equal on the base and modulo a square-zero ideal agree. -/
theorem ringHom_ext_of_formallyUnramified {P R B : Type} [CommRing P] [CommRing R] [CommRing B]
    [Algebra P R] [Algebra.FormallyUnramified P R] (K : Ideal B) (hK : K ^ 2 = ⊥)
    {g₁ g₂ : R →+* B} (h₀ : g₁.comp (algebraMap P R) = g₂.comp (algebraMap P R))
    (h : ∀ r, g₁ r - g₂ r ∈ K) : g₁ = g₂ := by
  let _ : Algebra P B := (g₁.comp (algebraMap P R)).toAlgebra
  let f₁ : R →ₐ[P] B := { g₁ with commutes' := fun _ => rfl }
  let f₂ : R →ₐ[P] B := { g₂ with commutes' := fun p => (RingHom.congr_fun h₀ p).symm }
  have he : f₁ = f₂ :=
    Algebra.FormallyUnramified.ext K ⟨2, hK⟩ fun r => Ideal.Quotient.eq.mpr (h r)
  exact RingHom.ext fun r => AlgHom.congr_fun he r

section Diagonal

variable (k : Type) {R : Type} [CommRing k] [CommRing R] [Algebra k R]

/-- The difference `1 ⊗ r - r ⊗ 1` of the two inclusions into the diagonal algebra. -/
def diagDiff (r : R) : R ⊗[k] R := 1 ⊗ₜ r - r ⊗ₜ 1

variable {k}

/-- Multiplication kills the differences. -/
theorem lmul''_diagDiff (r : R) : Algebra.TensorProduct.lmul'' k (diagDiff k r) = 0 := by
  rw [diagDiff, map_sub]
  exact sub_eq_zero.mpr ((one_mul r).trans (mul_one r).symm)

variable {I : Type} [Algebra (MvPolynomial I k) R] [IsScalarTower k (MvPolynomial I k) R]

/-- Formal unramifiedness: differences lie in the coordinate differences plus the square. -/
theorem diagDiff_mem [Algebra.FormallyUnramified (MvPolynomial I k) R] (r : R) :
    diagDiff k r ∈ Ideal.span (Set.range fun l =>
        diagDiff k (algebraMap (MvPolynomial I k) R (MvPolynomial.X l))) ⊔
      RingHom.ker (Algebra.TensorProduct.lmul'' k : R ⊗[k] R →ₐ[R] R) ^ 2 := by
  set Q := Ideal.span (Set.range fun l =>
        diagDiff k (algebraMap (MvPolynomial I k) R (MvPolynomial.X l))) ⊔
      RingHom.ker (Algebra.TensorProduct.lmul'' k : R ⊗[k] R →ₐ[R] R) ^ 2
  let m := Ideal.Quotient.mk Q
  have hK : (Ideal.map m (RingHom.ker
      (Algebra.TensorProduct.lmul'' k : R ⊗[k] R →ₐ[R] R))) ^ 2 = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact le_sup_right
  have he : m.comp (algebraMap R (R ⊗[k] R)) =
      m.comp (Algebra.TensorProduct.includeRight : R →ₐ[k] R ⊗[k] R).toRingHom := by
    refine ringHom_ext_of_formallyUnramified (P := MvPolynomial I k) _ hK ?_ fun s => ?_
    · refine MvPolynomial.ringHom_ext (fun c => ?_) (fun l => ?_)
      · have hc : algebraMap (MvPolynomial I k) R (MvPolynomial.C c) = algebraMap k R c :=
          (IsScalarTower.algebraMap_apply k (MvPolynomial I k) R c).symm
        simp only [RingHom.comp_apply, hc]
        exact congrArg m (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := R) (B := R) c)
      · simp only [RingHom.comp_apply]
        refine Ideal.Quotient.eq.mpr ?_
        rw [← neg_sub]
        exact Q.neg_mem (Ideal.mem_sup_left (Ideal.subset_span ⟨l, rfl⟩))
    · simp only [RingHom.comp_apply, ← map_sub]
      refine Ideal.mem_map_of_mem m ?_
      rw [RingHom.mem_ker, map_sub]
      exact sub_eq_zero.mpr ((mul_one s).trans (one_mul s).symm)
  exact Ideal.Quotient.eq.mp (RingHom.congr_fun he r).symm

/-- Differences of generators generate the diagonal algebra over the first factor. -/
theorem adjoin_diagDiff_eq_top {σ : Type} (u : σ → R) (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    Algebra.adjoin R (Set.range fun i => diagDiff k (u i)) = ⊤ := by
  refine top_unique ?_
  rw [← Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := R) _ hu, Algebra.adjoin_le_iff]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  have h := add_mem (Algebra.subset_adjoin (R := R)
      (Set.mem_range_self (f := fun i => diagDiff k (u i)) i))
    (Subalgebra.algebraMap_mem (Algebra.adjoin R (Set.range fun i => diagDiff k (u i))) (u i))
  rwa [diagDiff, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply,
    sub_add_cancel] at h

/-- The quadratic system on the diagonal, with coefficients in the first factor. -/
theorem exists_diagonal_system [Fintype I] [Algebra.FormallyUnramified (MvPolynomial I k) R]
    {σ : Type} [Fintype σ] (u : σ → R) (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    ∃ (L : σ → I → R) (P : σ → σ × σ → MvPolynomial σ R), ∀ i,
      diagDiff k (u i) =
        (∑ l, L i l • diagDiff k (algebraMap (MvPolynomial I k) R (MvPolynomial.X l))) +
        ∑ e, MvPolynomial.aeval (fun j => diagDiff k (u j)) (P i e) *
          (diagDiff k (u e.1) * diagDiff k (u e.2)) := by
  have h₀ (r : R) : Algebra.TensorProduct.lmul'' k (diagDiff k r) = 0 := lmul''_diagDiff r
  choose L hL using fun i => exists_linear_of_mem_sup (Algebra.TensorProduct.lmul'' k) _
    (fun l => h₀ _) (diagDiff_mem (I := I) (u i))
  choose P hP using fun i => exists_quadratic_of_mem_sq (Algebra.TensorProduct.lmul'' k) _
    (adjoin_diagDiff_eq_top u hu) (fun j => h₀ (u j)) (hL i)
  exact ⟨L, P, fun i => by rw [hP i]; abel⟩

/-- Two ring maps agreeing on the scalars induce a ring map on the diagonal algebra. -/
theorem exists_diagonal_eval {M : Type} [CommRing M] (φ ψ : R →+* M)
    (h : φ.comp (algebraMap k R) = ψ.comp (algebraMap k R)) :
    ∃ Φ : R ⊗[k] R →+* M, ∀ a b, Φ (a ⊗ₜ b) = φ a * ψ b := by
  let _ : Algebra k M := (φ.comp (algebraMap k R)).toAlgebra
  let φ' : R →ₐ[k] M := { φ with commutes' := fun _ => rfl }
  let ψ' : R →ₐ[k] M := { ψ with commutes' := fun c => (RingHom.congr_fun h c).symm }
  exact ⟨(Algebra.TensorProduct.productMap φ' ψ').toRingHom,
    fun a b => Algebra.TensorProduct.productMap_apply_tmul φ' ψ' a b⟩

/-- One fixed system for every centre `φ` and expansion `ψ` that agree on the scalars. -/
theorem exists_universal_system [Fintype I] [Algebra.FormallyUnramified (MvPolynomial I k) R]
    {σ : Type} [Fintype σ] (u : σ → R) (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    ∃ (L : σ → I → R) (P : σ → σ × σ → MvPolynomial σ R),
      ∀ {M : Type} [CommRing M] (φ ψ : R →+* M),
        φ.comp (algebraMap k R) = ψ.comp (algebraMap k R) → ∀ i,
          ψ (u i) - φ (u i) =
            (∑ l, φ (L i l) * (ψ (algebraMap (MvPolynomial I k) R (MvPolynomial.X l)) -
              φ (algebraMap (MvPolynomial I k) R (MvPolynomial.X l)))) +
            ∑ e, MvPolynomial.eval₂ φ (fun j => ψ (u j) - φ (u j)) (P i e) *
              ((ψ (u e.1) - φ (u e.1)) * (ψ (u e.2) - φ (u e.2))) := by
  obtain ⟨L, P, h⟩ := exists_diagonal_system (I := I) u hu
  refine ⟨L, P, ?_⟩
  intro M _ φ ψ hφψ i
  obtain ⟨Φ, hΦ⟩ := exists_diagonal_eval φ ψ hφψ
  have hd (r : R) : Φ (diagDiff k r) = ψ r - φ r := by
    rw [diagDiff, map_sub, hΦ, hΦ, map_one, map_one, one_mul, mul_one]
  have hs₁ (s : R) : Φ (algebraMap R (R ⊗[k] R) s) = φ s := by
    rw [Algebra.TensorProduct.algebraMap_apply, hΦ, map_one, mul_one,
      Algebra.algebraMap_self_apply]
  have hs : Φ.comp (algebraMap R (R ⊗[k] R)) = φ := RingHom.ext hs₁
  have hy : (Φ ∘ fun j => diagDiff k (u j)) = fun j => ψ (u j) - φ (u j) :=
    funext fun j => hd (u j)
  have h' := congrArg Φ (h i)
  rw [hd, map_add, map_sum, map_sum] at h'
  rw [h']
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, map_mul, hd, hs₁]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_mul, map_mul, hd, hd, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, hy, hs]

end Diagonal

section Specialize

variable {F Z I R σ : Type} [Field F] [Fintype Z] [Fintype I] [CommRing R] [Fintype σ]

/-- Collect linear terms by variable when each coordinate moves by zero or one variable. -/
theorem sum_C_mul_elim [DecidableEq Z] (η : I → Option Z) (b : I → F) :
    ∑ l, C (b l) * (η l).elim (0 : MvPowerSeries Z F) X =
      ∑ z, (∑ l, if η l = some z then b l else 0) • (X z : MvPowerSeries Z F) := by
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  cases η l with
  | none => simp
  | some z => simp [ite_smul, smul_eq_C_mul]

/-- The universal system evaluated at a centre, with linear terms collected by variable. -/
def chartSystem [DecidableEq Z] (η : I → Option Z) (c : R →+* F) (L : σ → I → R)
    (P : σ → σ × σ → MvPolynomial σ R) : System F Z σ where
  L i z := ∑ l, if η l = some z then c (L i l) else 0
  P i e := MvPolynomial.map c (P i e)

/-- The centred expansion solves the evaluated system. -/
theorem chartSystem_solves [DecidableEq Z] (η : I → Option Z) (c : R →+* F) (L : σ → I → R)
    (P : σ → σ × σ → MvPolynomial σ R) {y : σ → MvPowerSeries Z F}
    (h : ∀ i, y i = (∑ l, C (c (L i l)) * (η l).elim 0 X) +
      ∑ e, MvPolynomial.eval₂ (C.comp c) y (P i e) * (y e.1 * y e.2)) :
    (chartSystem η c L P).Solves X y := by
  intro i
  refine (h i).trans ?_
  congr 1
  · exact sum_C_mul_elim η fun l => c (L i l)
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [chartSystem, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, ← c_eq_algebraMap]

/-- The cost of the evaluated system is bounded by bounds on the evaluated coefficients. -/
theorem chartSystem_cost_le [DecidableEq Z] (η : I → Option Z) (c : R →+* F) (L : σ → I → R)
    (P : σ → σ × σ → MvPolynomial σ R) (w : AbsoluteValue F ℝ) (B : R → ℝ)
    (hB : ∀ r, w (c r) ≤ B r) (i : σ) :
    System.cost w (chartSystem η c L P) i ≤
      (∑ _z : Z, ∑ l, |B (L i l)|) + ∑ e, ∑ d ∈ (P i e).support, |B ((P i e).coeff d)| := by
  refine add_le_add (Finset.sum_le_sum fun z _ => ?_) (Finset.sum_le_sum fun e _ => ?_)
  · refine (w.sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    split_ifs
    · exact (hB _).trans (le_abs_self _)
    · rw [map_zero]
      exact abs_nonneg _
  · refine (Finset.sum_le_sum_of_subset_of_nonneg (MvPolynomial.support_map_subset c (P i e))
      fun _ _ _ => w.nonneg _).trans (Finset.sum_le_sum fun d _ => ?_)
    change w ((MvPolynomial.map c (P i e)).coeff d) ≤ _
    rw [MvPolynomial.coeff_map]
    exact (hB _).trans (le_abs_self _)

end Specialize

/-- Coefficient bound `(max 1 M ^ 2) ^ n` for centred solutions of systems of cost at most `M`. -/
theorem coeff_le_of_cost_le {F Z σ : Type} [Field F] [Fintype Z] [Fintype σ]
    (w : AbsoluteValue F ℝ) {S : System F Z σ} {y : σ → MvPowerSeries Z F}
    (h : S.Solves X y) (h₀ : ∀ i, constantCoeff (y i) = 0) {M : ℝ}
    (hM : ∀ i, System.cost w S i ≤ M) (i : σ) (d : Z →₀ ℕ) :
    w (coeff d (y i)) ≤ (max 1 M ^ 2) ^ d.degree := by
  have h1 : (1 : ℝ) ≤ max 1 M := le_max_left _ _
  have hm : (0 : ℝ) < max 1 M := one_pos.trans_le h1
  have hδ0 : 0 < (max 1 M)⁻¹ := inv_pos.mpr hm
  have hδ1 : (max 1 M)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have hc (i : σ) : System.cost w S i * (max 1 M)⁻¹ ≤ 1 :=
    (mul_le_mul_of_nonneg_right ((hM i).trans (le_max_right _ _)) hδ0.le).trans_eq
      (mul_inv_cancel₀ hm.ne')
  have hr : (0 : ℝ) ≤ (max 1 M)⁻¹ ^ 2 := by positivity
  have hb := (term_le w hr (y i) d).trans
    ((h.majorant w h₀ hr hδ0.le hδ1 (fun n j => mass_X w hr n j) hc d.degree i).trans hδ1)
  have hE : ((max 1 M)⁻¹ ^ 2) ^ d.degree * (max 1 M ^ 2) ^ d.degree = 1 := by
    rw [← mul_pow, ← mul_pow, inv_mul_cancel₀ hm.ne', one_pow, one_pow]
  calc w (coeff d (y i))
      = w (coeff d (y i)) * ((max 1 M)⁻¹ ^ 2) ^ d.degree * (max 1 M ^ 2) ^ d.degree := by
        rw [mul_assoc, hE, mul_one]
    _ ≤ 1 * (max 1 M ^ 2) ^ d.degree := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := one_mul _

/-- Type of the requested theorem. No bound is assumed on coefficients
of positive degree. -/
def UniformChartGoal : Prop :=
  ∀ {k R F I Z T J : Type} [Field k] [CommRing R] [Field F]
    [Fintype I] [Fintype Z] [Finite J]
    [Algebra (MvPolynomial I k) R] [Algebra.Etale (MvPolynomial I k) R]
    (f : T → R →+* MvPowerSeries Z F) (v : T → AbsoluteValue F ℝ)
    (η : I → Option Z) (a : J → R),
  (∀ t c, ∃ b : F, f t (algebraMap (MvPolynomial I k) R (MvPolynomial.C c)) = C b) →
  (∀ t i, ∃ b : F, f t (algebraMap (MvPolynomial I k) R (MvPolynomial.X i)) =
    C b + (η i).elim 0 X) →
  (∀ r : R, ∃ B : ℝ, ∀ t, v t (constantCoeff (f t r)) ≤ B) →
  ∃ D : ℝ, 0 ≤ D ∧ ∀ t j (d : Z →₀ ℕ), d ≠ 0 →
    v t (coeff d (f t (a j))) ≤ Real.exp (D * d.degree)

/-- **A uniform exponential estimate on a family of étale Taylor maps.** The chart, the
functions `a` and the moving variables `η` are fixed, while the centre and the absolute value
vary with `t`. If each function on the chart is bounded at the centres, then one `D` bounds all
Taylor coefficients of positive degree `n` by `exp (D * n)`. -/
theorem uniform_chart {k R F I Z T J : Type} [Field k] [CommRing R] [Field F]
    [Fintype I] [Fintype Z] [Finite J]
    [Algebra (MvPolynomial I k) R] [Algebra.Etale (MvPolynomial I k) R]
    (f : T → R →+* MvPowerSeries Z F) (v : T → AbsoluteValue F ℝ)
    (η : I → Option Z) (a : J → R)
    (hC : ∀ t c, ∃ b : F, f t (algebraMap (MvPolynomial I k) R (MvPolynomial.C c)) = C b)
    (hX : ∀ t i, ∃ b : F, f t (algebraMap (MvPolynomial I k) R (MvPolynomial.X i)) =
      C b + (η i).elim 0 X)
    (hB : ∀ r : R, ∃ B : ℝ, ∀ t, v t (constantCoeff (f t r)) ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t j (d : Z →₀ ℕ), d ≠ 0 →
      v t (coeff d (f t (a j))) ≤ Real.exp (D * d.degree) := by
  classical
  let _ : Algebra k R := ((algebraMap (MvPolynomial I k) R).comp MvPolynomial.C).toAlgebra
  have : IsScalarTower k (MvPolynomial I k) R := .of_algebraMap_eq fun _ => rfl
  have : Fintype J := Fintype.ofFinite J
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.trans (S := MvPolynomial I k) (A := R)
    inferInstance inferInstance : Algebra.FiniteType k R).out
  let u : s ⊕ J → R := Sum.elim Subtype.val a
  have hu : Algebra.adjoin k (Set.range u) = ⊤ :=
    top_unique (hs.symm.le.trans (Algebra.adjoin_mono fun x hx => ⟨Sum.inl ⟨x, hx⟩, rfl⟩))
  obtain ⟨L, P, hLP⟩ := exists_universal_system (I := I) u hu
  choose B hB using hB
  obtain ⟨M, hM⟩ := Finite.exists_le fun i : s ⊕ J =>
    (∑ _z : Z, ∑ l, |B (L i l)|) + ∑ e, ∑ d ∈ (P i e).support, |B ((P i e).coeff d)|
  refine ⟨Real.log (max 1 M ^ 2), Real.log_nonneg (one_le_pow₀ (le_max_left _ _)),
    fun t j d hd => ?_⟩
  let c : R →+* F := constantCoeff.comp (f t)
  have hk : (C.comp c).comp (algebraMap k R) = (f t).comp (algebraMap k R) := by
    refine RingHom.ext fun x => ?_
    obtain ⟨b, hb⟩ := hC t x
    change C (constantCoeff (f t (algebraMap (MvPolynomial I k) R (MvPolynomial.C x)))) =
      f t (algebraMap (MvPolynomial I k) R (MvPolynomial.C x))
    rw [hb, constantCoeff_C]
  have hx (l : I) : f t (algebraMap (MvPolynomial I k) R (MvPolynomial.X l)) -
      C (c (algebraMap (MvPolynomial I k) R (MvPolynomial.X l))) = (η l).elim 0 X := by
    obtain ⟨b, hb⟩ := hX t l
    simp only [c, RingHom.comp_apply, hb, map_add, constantCoeff_C]
    cases η l <;> simp
  let y : s ⊕ J → MvPowerSeries Z F := fun i => f t (u i) - C (c (u i))
  have hS : (chartSystem η c L P).Solves X y := chartSystem_solves η c L P fun i => by
    have h := hLP (C.comp c) (f t) hk i
    simp only [RingHom.comp_apply, hx] at h
    exact h
  have h₀ (i : s ⊕ J) : constantCoeff (y i) = 0 := by simp [y, c]
  have key := coeff_le_of_cost_le (v t) hS h₀
    (fun i => (chartSystem_cost_le η c L P (v t) B (fun r => hB r t) i).trans (hM i))
    (Sum.inr j) d
  have hy : coeff d (y (Sum.inr j)) = coeff d (f t (a j)) := by
    simp [y, u, coeff_C, hd]
  rw [hy] at key
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)]
  exact key

/-- The requested theorem, in the form `UniformChartGoal`. -/
theorem uniformChartGoal : UniformChartGoal := fun f v η a => uniform_chart f v η a

end

end SectionConjecture.LogBound.InverseChart
