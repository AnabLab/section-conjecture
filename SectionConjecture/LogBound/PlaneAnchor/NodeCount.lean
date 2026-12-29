import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Singular points of an irreducible plane curve

An irreducible plane curve of degree `n` has at most `(n - 1)(n - 2)/2` singular points. We prove
this for a curve that is monic in the ordinate and whose singular points have distinct abscissae.

With one more singular point there would be a second curve of degree `n - 1` through all of them
and through `2n - 3` further points of the first curve (`exists_curve`). Eliminate the ordinate:
the resultant of the two equations is a polynomial in the abscissa. It is not zero, because the
first curve is irreducible (`resultant_ne_zero_of_not_dvd`), and its degree is at most `n(n - 1)`
(`natDegree_resultant_le`). But it has a double zero at each singular point (`sq_dvd_resultant`)
and a zero at each further point (`dvd_resultant`), which is one zero too many.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open Polynomial
open scoped Polynomial.Bivariate

variable {R : Type} [CommRing R]

/-- The degree of a determinant is at most the sum of the column weights minus the sum of the row
weights, if this holds for every nonzero entry. -/
private theorem natDegree_det_le {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R[X])
    (r c : ι → ℕ) (h : ∀ i j, A i j ≠ 0 → (A i j).natDegree + r i ≤ c j) :
    A.det.natDegree ≤ ∑ j, c j - ∑ i, r i := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans ?_
  by_cases h0 : ∏ i, A (σ i) i = 0
  · rw [h0, natDegree_zero]
    exact Nat.zero_le _
  · have h1 := Finset.sum_le_sum fun i (hi : i ∈ Finset.univ) =>
      h (σ i) i fun hz => h0 (Finset.prod_eq_zero hi hz)
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ r] at h1
    have h2 := natDegree_prod_le Finset.univ fun i => A (σ i) i
    omega

/-- The resultant in `y` of two plane curves of degree `n` and `e` has degree at most `n * e`
in `x`. -/
private theorem natDegree_resultant_le (f g : R[X][Y]) (n e : ℕ)
    (hf : ∀ k ≤ n, (f.coeff k).natDegree ≤ n - k)
    (hg : ∀ k ≤ e, (g.coeff k).natDegree ≤ e - k) :
    (f.resultant g n e).natDegree ≤ n * e := by
  refine (natDegree_det_le (sylvester f g n e) (fun i => i)
    (fun j => j.addCases (fun a => e + a) fun b => n + b) fun i j hij => ?_).trans ?_
  · induction j using Fin.addCases <;>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right,
        ite_ne_right_iff, Set.mem_Icc] at hij ⊢ <;>
      grind
  · simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd,
      Fin.val_natAdd, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    omega

/-- If `t` divides the values of `f` and `g` at the same point, then it divides their
resultant. -/
private theorem dvd_resultant {f g : R[X]} {m e : ℕ} (hf : f.natDegree ≤ m)
    (hg : g.natDegree ≤ e) (hm : m ≠ 0) {t b : R} (h₁ : t ∣ f.eval b) (h₂ : t ∣ g.eval b) :
    t ∣ f.resultant g m e := by
  obtain ⟨p, q, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant f g hf hg (.inl hm)
  rw [← eval_C (a := f.resultant g m e) (x := b), ← h, eval_add, eval_mul, eval_mul]
  exact dvd_add (h₁.mul_right _) (h₂.mul_right _)

/-- If `t ^ 2` divides the value of `f` at `b`, and `t` divides those of `f'` and `g`, then `t ^ 2`
divides the resultant of `f` and `g`. Indeed `f` is `(X - b) * q` modulo `t ^ 2`, so the resultant
is the value of `g` at `b` times the resultant of `q` and `g`, and `t` divides both factors. -/
private theorem sq_dvd_resultant [Nontrivial R] {f g : R[X]} (hf : 2 ≤ f.natDegree) {e : ℕ}
    (hg : g.natDegree ≤ e) {t b : R} (h₀ : t ^ 2 ∣ f.eval b) (h₁ : t ∣ f.derivative.eval b)
    (h₂ : t ∣ g.eval b) : t ^ 2 ∣ f.resultant g f.natDegree e := by
  have hq := X_sub_C_mul_divByMonic_eq_sub_modByMonic f b
  have hd := divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative f b
  have hn := natDegree_divByMonic f (monic_X_sub_C b)
  rw [modByMonic_X_sub_C_eq_C_eval] at hq
  rw [natDegree_X_sub_C] at hn
  generalize f /ₘ (X - C b) = q at hq hd hn
  have h := resultant_mul_left (X - C b) q g e hg
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hg,
    show 1 + q.natDegree = f.natDegree by omega, hq] at h
  have h₃ : t ∣ q.eval b := by simpa [← hd] using h₁
  have h₄ := mul_dvd_mul h₂ (dvd_resultant le_rfl hg (by omega) h₃ h₂)
  rw [← h, ← pow_two] at h₄
  rw [← Ideal.Quotient.eq_zero_iff_dvd] at h₀ h₄ ⊢
  rwa [← resultant_map_map, Polynomial.map_sub, map_C, h₀, C_0, sub_zero,
    resultant_map_map] at h₄

/-- The resultant of a monic irreducible polynomial `f` with `g` is not zero, unless `f` divides
`g`. -/
private theorem resultant_ne_zero_of_not_dvd [IsDomain R] [IsGCDMonoid R] {f g : R[X]}
    (mon : f.Monic) (irr : Irreducible f) (h : ¬ f ∣ g) {e : ℕ} (hg : g.natDegree ≤ e) :
    f.resultant g f.natDegree e ≠ 0 := by
  have hφ := IsFractionRing.injective R (FractionRing R)
  have hr := resultant_ne_zero _ _
    ((mon.isPrimitive.irreducible_iff_irreducible_map_fraction_map.1 irr).coprime_iff_not_dvd.2
      ((map_dvd_map _ hφ mon).not.2 h))
  rw [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ, resultant_map_map] at hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl, coeff_natDegree, mon.leadingCoeff, one_pow,
    one_mul]
  exact fun h0 => hr (by rw [h0, map_zero])

/-- A polynomial that vanishes at `a` together with its derivative has a double zero there. -/
private theorem sq_dvd_of_derivative {p : R[X]} {a : R} (h : p.eval a = 0)
    (h' : p.derivative.eval a = 0) : (X - C a) ^ 2 ∣ p := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact dvd_zero _
  · exact (le_rootMultiplicity_iff hp).1 ((one_lt_rootMultiplicity_iff_isRoot hp).2 ⟨h, h'⟩)

/-- A polynomial `p ≠ 0` with zeros at all points of `u` and double zeros at all points of a
subset `s` has degree at least `|s| + |u|`. -/
private theorem card_add_card_le [IsDomain R] {p : R[X]} (hp : p ≠ 0) {s u : Finset R}
    (hsu : s ⊆ u) (hs : ∀ a ∈ s, (X - C a) ^ 2 ∣ p) (hu : ∀ a ∈ u, X - C a ∣ p) :
    s.card + u.card ≤ p.natDegree := by
  classical
  have h : s.val + u.val ≤ p.roots := Multiset.le_iff_count.2 fun a => by
    rw [Multiset.count_add, Multiset.count_eq_of_nodup s.nodup, Multiset.count_eq_of_nodup u.nodup,
      count_roots, le_rootMultiplicity_iff hp]
    by_cases ha : a ∈ s
    · simpa [ha, hsu ha] using hs a ha
    · by_cases hb : a ∈ u
      · simpa [ha, hb] using hu a hb
      · simp [ha, hb]
  simpa using (Multiset.card_le_card h).trans (card_roots' p)

/-- Fewer than `(e + 1)(e + 2)/2` points lie on a plane curve of degree at most `e`. -/
private theorem exists_curve {K : Type} [Field K] {e : ℕ} {J : Type} [Fintype J] (x y : J → K)
    (h : 2 * Fintype.card J < (e + 1) * (e + 2)) :
    ∃ D : K[X][Y], D ≠ 0 ∧ D.natDegree ≤ e ∧ (∀ k ≤ e, (D.coeff k).natDegree ≤ e - k) ∧
      ∀ j, D.evalEval (x j) (y j) = 0 := by
  classical
  -- `T p` is the curve in which `p k i` is the coefficient of `x ^ i * y ^ k`.
  let T : ((k : Fin (e + 1)) → Fin (e - k + 1) → K) →ₗ[K] K[X][Y] :=
    (ofFn (e + 1)).restrictScalars K ∘ₗ LinearMap.piMap fun k => ofFn (e - k + 1)
  have hT : Function.Injective T :=
    (injective_ofFn _).comp (Function.Injective.piMap fun k => injective_ofFn _)
  have hs : Fintype.card J < ∑ k : Fin (e + 1), (e - k + 1) := by
    have hs := Finset.sum_range_id_mul_two (e + 2)
    rw [Finset.sum_range_succ', ← Finset.sum_flip, ← Fin.sum_univ_eq_sum_range,
      Nat.mul_comm (e + 2)] at hs
    change _ = (e + 1) * (e + 2) at hs
    omega
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt
      (f := LinearMap.pi fun j => (aevalAeval (x j) (y j)).toLinearMap ∘ₗ T)
      (by simpa [Module.finrank_pi_fintype] using hs))
  refine ⟨T p, (map_ne_zero_iff T hT).2 hp0, Nat.le_of_lt_succ (ofFn_natDegree_lt e.succ_pos _),
    fun k hk => ?_, fun j => ?_⟩
  · have hc : (T p).coeff k = ofFn (e - k + 1) (p ⟨k, by omega⟩) := ofFn_coeff_eq_val_of_lt _ _
    exact hc ▸ Nat.le_of_lt_succ (ofFn_natDegree_lt (Nat.succ_pos _) _)
  · rw [← coe_aevalAeval_eq_evalEval]
    exact congrFun (LinearMap.mem_ker.1 hp) j

/-- **Bound for the number of singular points.** Let `H` be an irreducible plane curve of degree
`n ≥ 2` that is monic in the ordinate, and let `(x i, y i)` be singular points of `H` with distinct
abscissae. Then there are at most `(n - 1)(n - 2)/2` of them. -/
theorem node_count {n : ℕ} (hn : 2 ≤ n) (H : ℂ[X][Y]) (mon : H.Monic) (deg : H.natDegree = n)
    (wt : ∀ k ≤ n, (H.coeff k).natDegree ≤ n - k) (irr : Irreducible H)
    {I : Type} [Fintype I] (x y : I → ℂ) (hx : Function.Injective x)
    (val : ∀ i, (H.map (evalRingHom (x i))).eval (y i) = 0)
    (dy : ∀ i, (H.derivative.map (evalRingHom (x i))).eval (y i) = 0)
    (dx : ∀ i, (H.eval (C (y i))).derivative.eval (x i) = 0) :
    2 * Fintype.card I ≤ (n - 1) * (n - 2) := by
  by_contra! hlt
  simp only [map_evalRingHom_eval] at val dy
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨N, hN⟩ := Nat.even_mul_succ_self m
  change (m + 1) * m < _ at hlt
  -- Over every abscissa `a` there is a point `(a, v a)` of the curve, and `v (x i) = y i`.
  have hv (a : ℂ) : ∃ b, H.evalEval a b = 0 ∧ ∀ i, x i = a → b = y i := by
    rcases em (∃ i, x i = a) with ⟨i, rfl⟩ | ha
    · exact ⟨y i, val i, fun j hj => by rw [hx hj]⟩
    · obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (H.map (evalRingHom a))
        (degree_ne_of_natDegree_ne (n := 0) (by rw [mon.natDegree_map, deg]; omega))
      exact ⟨b, (map_evalRingHom_eval a b H).symm.trans hb, fun i hi => (ha ⟨i, hi⟩).elim⟩
  choose v hv hy using hv
  -- We take `N + 1` of the singular points and `2 * m + 1` further points of the curve, where
  -- `n = m + 2` and `N = m * (m + 1) / 2`.
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset I)) (n := N + 1)
    (by rw [Finset.card_univ]; linarith)
  obtain ⟨u, hsu, hu⟩ := Infinite.exists_superset_card_eq (s.map ⟨x, hx⟩) (N + 2 * m + 2)
    (by rw [Finset.card_map]; omega)
  obtain ⟨D, hD, he, wD, hz⟩ := exists_curve (e := m + 1) (fun a : u => (a : ℂ)) (fun a => v a)
    (by rw [Fintype.card_coe, hu]; linarith)
  have hR := resultant_ne_zero_of_not_dvd mon irr (mon.not_dvd_of_natDegree_lt hD (by omega)) he
  refine absurd (card_add_card_le hR hsu ?_ fun a ha => ?_) (not_le.2 ?_)
  · refine Finset.forall_mem_map.2 fun i hi => sq_dvd_resultant (by omega) he
      (sq_dvd_of_derivative (val i) (dx i)) (dvd_iff_isRoot.2 (dy i)) (dvd_iff_isRoot.2 ?_)
    exact hy _ i rfl ▸ hz ⟨x i, hsu (Finset.mem_map_of_mem _ hi)⟩
  · exact dvd_resultant le_rfl he (by omega) (dvd_iff_isRoot.2 (hv a))
      (dvd_iff_isRoot.2 (hz ⟨a, ha⟩))
  · rw [deg, Finset.card_map, hs, hu]
    exact (natDegree_resultant_le H D _ _ wt wD).trans_lt (by linarith)

end SectionConjecture.LogBound.PlaneAnchor.Comb
