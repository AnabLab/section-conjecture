import SectionConjecture.Foundations.MvPowerSeriesJacobian

/-!
# Closed forms and partial derivatives of multivariate power series

General facts about partial derivatives of Mathlib's `MvPowerSeries`, used for the logarithm of a
formal group law in Lemma 2.2 (`manuscript/intnorms.tex`, lines 127–133): the logarithm is
obtained by integrating closed invariant forms over a `ℚ`-algebra.

* `MvPowerSeries.pderiv_comm`: partial derivatives commute.
* `MvPowerSeries.pderiv_map`: partial derivatives commute with maps of the coefficients.
* `MvPowerSeries.pderiv_subst_X_embedding`: differentiating a series in some of the variables.
* `MvPowerSeries.exists_pderiv_eq`: **the Poincaré lemma** over a `ℚ`-algebra. A closed form
  `∑_i a_i dX_i` is `df` for a series `f` without constant term.
* `MvPowerSeries.eq_zero_of_killCompl_eq_zero`: over a `ℚ`-algebra, a series that does not depend
  on the variables outside an embedding, and vanishes when they are set to `0`, is zero.
-/

noncomputable section

namespace MvPowerSeries

variable {σ τ R : Type*} [CommRing R]

/-- **Partial derivatives commute.** Used for the symmetry of the second derivatives of a formal
group law in Lemma 2.2 (`manuscript/intnorms.tex` l.127–133). -/
theorem pderiv_comm (i j : σ) (f : MvPowerSeries σ R) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  ext d
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv, add_right_comm d]
  by_cases h : i = j
  · subst h
    rfl
  · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne' h,
      add_zero]
    ring

/-- Partial derivatives commute with applying a ring homomorphism to the coefficients. Used to
pass from a formal group law over `R` to a `ℚ`-algebra in Lemma 2.2 (`manuscript/intnorms.tex`
l.127–133). -/
theorem pderiv_map {S : Type*} [CommRing S] (f : R →+* S) (i : σ) (p : MvPowerSeries σ R) :
    pderiv i (map f p) = map f (pderiv i p) := by
  ext d
  simp [coeff_pderiv, coeff_map]

/-- **Renaming variables along an embedding `e` commutes with derivatives**: the derivative of
`f(X_{e(1)}, X_{e(2)}, …)` in `X_{e(i)}` is `∂_i f` at the same tuple. Used for `ℓ(Y)` among
series in `X` and `Y` in Lemma 2.2 (`manuscript/intnorms.tex` l.127–133). -/
theorem pderiv_subst_X_embedding [Fintype σ] (e : σ ↪ τ) (f : MvPowerSeries σ R) (i : σ) :
    pderiv (e i) (subst (fun i => (X (e i) : MvPowerSeries τ R)) f) =
      subst (fun i => (X (e i) : MvPowerSeries τ R)) (pderiv i f) := by
  have ha : HasSubst fun i => (X (e i) : MvPowerSeries τ R) :=
    hasSubst_of_constantCoeff_zero fun i => constantCoeff_X _
  rw [pderiv_subst_eq_sum ha, Finset.sum_eq_single i]
  · rw [pderiv_X_self, mul_one]
  · intro l _ hl
    rw [pderiv_X_of_ne (e.injective.ne hl), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- A series in the variables `e(i)`, for an embedding `e`, has derivative zero in a variable
outside the range of `e`. Used for `ℓ(X)` among series in `X` and `Y` in Lemma 2.2
(`manuscript/intnorms.tex` l.127–133). -/
theorem pderiv_subst_X_embedding_of_notMem [Fintype σ] (e : σ ↪ τ) (f : MvPowerSeries σ R)
    {t : τ} (ht : t ∉ Set.range e) :
    pderiv t (subst (fun i => (X (e i) : MvPowerSeries τ R)) f) = 0 := by
  have ha : HasSubst fun i => (X (e i) : MvPowerSeries τ R) :=
    hasSubst_of_constantCoeff_zero fun i => constantCoeff_X _
  rw [pderiv_subst_eq_sum ha]
  exact Finset.sum_eq_zero fun l _ => by rw [pderiv_X_of_ne fun h => ht ⟨l, h⟩, mul_zero]

/-- Setting the variables outside an embedding `e` to `0` in a series in the variables `e(i)`
gives the series back. Used for `ℓ(X)` at `Y = 0` in Lemma 2.2 (`manuscript/intnorms.tex`
l.127–133). -/
theorem killCompl_subst_X_embedding [Finite σ] (e : σ ↪ τ) (f : MvPowerSeries σ R) :
    killCompl e (subst (fun i => (X (e i) : MvPowerSeries τ R)) f) = f := by
  rw [killCompl_subst e (hasSubst_of_constantCoeff_zero fun i => constantCoeff_X _)]
  simp only [killCompl_X]
  exact congrFun subst_self f

/-- Setting the variables outside an embedding `e` to `0` in a series in variables outside the
range of `e` gives its constant coefficient. Used for `ℓ(Y)` at `Y = 0` in Lemma 2.2
(`manuscript/intnorms.tex` l.127–133). -/
theorem killCompl_subst_X_of_notMem [Finite σ] {υ : Type*} (e : υ ↪ τ) {b : σ → τ}
    (hb : ∀ i, b i ∉ Set.range e) (f : MvPowerSeries σ R) :
    killCompl e (subst (fun i => (X (b i) : MvPowerSeries τ R)) f) = C (constantCoeff f) := by
  rw [killCompl_subst e (hasSubst_of_constantCoeff_zero fun i => constantCoeff_X _)]
  simp only [killCompl_X_eq_zero (hb _)]
  rw [show (fun _ : σ => (0 : MvPowerSeries υ R)) = 0 from rfl, subst_zero_eq_C_constantCoeff,
    map_C, Algebra.algebraMap_self_apply]

/-- Over a `ℚ`-algebra, a series with derivative zero in the variable `t` has no monomial
involving `t`. Used in Lemma 2.2 (`manuscript/intnorms.tex` l.127–133). -/
theorem coeff_eq_zero_of_pderiv_eq_zero {K : Type*} [CommRing K] [Algebra ℚ K]
    {f : MvPowerSeries σ K} {t : σ} (hf : pderiv t f = 0) {d : σ →₀ ℕ} (hd : d t ≠ 0) :
    coeff d f = 0 := by
  classical
  have h1 : 1 ≤ d t := Nat.one_le_iff_ne_zero.mpr hd
  have hc := congrArg (coeff (d - Finsupp.single t 1)) hf
  rw [coeff_pderiv, map_zero, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h1),
    Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_sub h1, Nat.cast_one,
    sub_add_cancel] at hc
  have hu : IsUnit ((d t : ℕ) : K) := by
    simpa using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hd : (d t : ℚ) ≠ 0)).map
      (algebraMap ℚ K)
  exact hu.mul_left_eq_zero.mp hc

/-- **Series that do not depend on some variables.** Over a `ℚ`-algebra, a series whose partial
derivatives in the variables outside an embedding `e` vanish, and which vanishes when these
variables are set to `0`, is zero. In Lemma 2.2 (`manuscript/intnorms.tex` l.127–133) this shows
`ℓ(F(X, Y)) = ℓ(X) + ℓ(Y)`. -/
theorem eq_zero_of_killCompl_eq_zero {K : Type*} [CommRing K] [Algebra ℚ K] {υ : Type*}
    (e : υ ↪ σ) {f : MvPowerSeries σ K} (h0 : killCompl e f = 0)
    (hf : ∀ t ∉ Set.range e, pderiv t f = 0) : f = 0 := by
  ext d
  rw [map_zero]
  by_cases hd : ∃ t ∉ Set.range e, d t ≠ 0
  · obtain ⟨t, ht, hdt⟩ := hd
    exact coeff_eq_zero_of_pderiv_eq_zero (hf t ht) hdt
  · push Not at hd
    have hsupp : (d.support : Set σ) ⊆ Set.range e := fun t ht =>
      by_contra fun h => Finsupp.mem_support_iff.mp ht (hd t h)
    rw [← Finsupp.embDomain_comapDomain hsupp, ← coeff_killCompl, h0, map_zero]

/-- **The Poincaré lemma for power series** over a `ℚ`-algebra: a closed form `∑_i a_i dX_i`,
that is `∂_i a_j = ∂_j a_i`, is `df` for a series `f` without constant term. The coefficient of
`X^I` in `f` is `c_I = a_{i, I - e_i} / I_i` for any `i` with `I_i ≠ 0`; closedness makes it
independent of `i`. Used to integrate the invariant forms of a formal group law in Lemma 2.2
(`manuscript/intnorms.tex` l.127–133). -/
theorem exists_pderiv_eq {K : Type*} [CommRing K] [Algebra ℚ K] (a : σ → MvPowerSeries σ K)
    (ha : ∀ i j, pderiv i (a j) = pderiv j (a i)) :
    ∃ f : MvPowerSeries σ K, constantCoeff f = 0 ∧ ∀ i, pderiv i f = a i := by
  classical
  -- closedness on coefficients: `I_i a_{j, I - e_j} = I_j a_{i, I - e_i}`
  have hsymm : ∀ (I : σ →₀ ℕ) (i j : σ), I i ≠ 0 → I j ≠ 0 →
      (I i : K) * coeff (I - Finsupp.single j 1) (a j) =
        (I j : K) * coeff (I - Finsupp.single i 1) (a i) := by
    intro I i j hi hj
    by_cases hij : i = j
    · rw [hij]
    set d := I - Finsupp.single i 1 - Finsupp.single j 1
    have hdj : I - Finsupp.single j 1 = d + Finsupp.single i 1 := by
      ext t
      simp only [d, Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
        Finsupp.single_apply]
      split_ifs with h1 h2 h2 <;> subst_vars <;> first | omega | exact absurd rfl hij
    have hdi : I - Finsupp.single i 1 = d + Finsupp.single j 1 := by
      ext t
      simp only [d, Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
        Finsupp.single_apply]
      split_ifs with h1 h2 h2 <;> subst_vars <;> first | omega | exact absurd rfl hij
    have hIi : (I i : K) = (d i : K) + 1 := by
      have : I i = d i + 1 := by
        simp only [d, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hij]
        omega
      rw [this, Nat.cast_add, Nat.cast_one]
    have hIj : (I j : K) = (d j : K) + 1 := by
      have : I j = d j + 1 := by
        simp only [d, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne' hij]
        omega
      rw [this, Nat.cast_add, Nat.cast_one]
    have h := congrArg (coeff d) (ha i j)
    rw [coeff_pderiv, coeff_pderiv] at h
    rw [hdj, hdi, hIi, hIj, mul_comm, h, mul_comm]
  -- the coefficients of `f`
  let c : (σ →₀ ℕ) → K := fun I =>
    if h : ∃ j, I j ≠ 0 then
      algebraMap ℚ K (I h.choose : ℚ)⁻¹ * coeff (I - Finsupp.single h.choose 1) (a h.choose)
    else 0
  have hc : ∀ (I : σ →₀ ℕ) (i : σ), I i ≠ 0 →
      (I i : K) * c I = coeff (I - Finsupp.single i 1) (a i) := by
    intro I i hi
    have h : ∃ j, I j ≠ 0 := ⟨i, hi⟩
    have hj : I h.choose ≠ 0 := h.choose_spec
    simp only [c, dite_eq_left h]
    rw [mul_left_comm, hsymm I i h.choose hi hj, ← mul_assoc,
      ← map_natCast (algebraMap ℚ K) (I h.choose), ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hj), map_one, one_mul]
  let f : MvPowerSeries σ K := fun I => c I
  refine ⟨f, ?_, fun i => ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply]
    show c 0 = 0
    simp [c]
  · ext d
    rw [coeff_pderiv]
    show c (d + Finsupp.single i 1) * _ = _
    have hi : (d + Finsupp.single i 1 : σ →₀ ℕ) i = d i + 1 := by simp
    rw [mul_comm, show ((d i : K) + 1) = ((d + Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) by
      rw [hi, Nat.cast_add, Nat.cast_one], hc _ i (by rw [hi]; exact Nat.succ_ne_zero _),
      add_tsub_cancel_right]

end MvPowerSeries
