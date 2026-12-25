import SectionConjecture.Foundations.MvFormalGroup

/-!
# The logarithm of a formal group law turns formal sums into sums

The proof of Lemma 2.2 (`intnorms.tex`, lines 127–182) uses a logarithm `ℓ` of the formal group
law `F` (`MvFormalGroup.IsLogarithm`) through three identities.

* `MvFormalGroup.IsLogarithm.subst_addVia`: `ℓ(F(a, b)) = ℓ(a) + ℓ(b)` for tuples `a`, `b` of
  power series without constant term.
* `MvFormalGroup.IsLogarithm.subst_map_nsmul`: `ℓ([n]_F(X)) = n ℓ(X)`.
* `MvFormalGroup.coeff_subst_C_mul_X`: for a tuple `a` of scalars, the coefficient of `T^n` in
  `f(T a)` is `∑_{|I| = n} c_I a^I`, where `f = ∑ c_I X^I`.
-/

noncomputable section

namespace SectionConjecture.MvFormalGroup

open MvPowerSeries

variable {R : Type*} [CommRing R] {g : ℕ} {F : MvFormalGroup R g}

/-- **The logarithm of a formal sum of two tuples** (`intnorms.tex`, lines 127–133 and 174–182).
If `ℓ` is a logarithm of `F` over `K`, then `ℓ(F(a, b)) = ℓ(a) + ℓ(b)` for tuples `a` and `b`
of power series over `K` without constant term: substitute `a` and `b` into
`ℓ(F(X, Y)) = ℓ(X) + ℓ(Y)`. -/
theorem IsLogarithm.subst_addVia {K τ : Type*} [CommRing K] {φ : R →+* K}
    {ℓ : Fin g → MvPowerSeries (Fin g) K} (hℓ : F.IsLogarithm φ ℓ)
    {a b : Fin g → MvPowerSeries τ K} (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) (k : Fin g) :
    subst (F.addVia φ a b) (ℓ k) = subst a (ℓ k) + subst b (ℓ k) := by
  have hc := hasSubst_pair ha hb
  have hF : HasSubst fun i => (F.law i).map φ :=
    hasSubst_of_constantCoeff_zero fun i => by
      rw [constantCoeff_map, F.constantCoeff_law, map_zero]
  have hX : ∀ x : Fin 2, HasSubst fun i : Fin g => X (R := K) (x, i) := fun x =>
    hasSubst_of_constantCoeff_zero fun i => constantCoeff_X _
  calc subst (F.addVia φ a b) (ℓ k)
      = subst (fun x : Fin 2 × Fin g => ![a, b] x.1 x.2)
          (subst (fun i => (F.law i).map φ) (ℓ k)) := (subst_comp_subst_apply hF hc _).symm
    _ = subst (fun x : Fin 2 × Fin g => ![a, b] x.1 x.2)
          (subst (fun i => X (R := K) ((0 : Fin 2), i)) (ℓ k)) +
        subst (fun x : Fin 2 × Fin g => ![a, b] x.1 x.2)
          (subst (fun i => X (R := K) ((1 : Fin 2), i)) (ℓ k)) := by
      rw [hℓ.2.2 k, subst_add hc]
    _ = subst a (ℓ k) + subst b (ℓ k) := by
      rw [subst_comp_subst_apply (hX 0) hc, subst_comp_subst_apply (hX 1) hc]
      simp only [subst_X hc]
      rfl

/-- Mapping the coefficients of a formal sum: `F(a, b)` with its coefficients mapped along `χ` is
the formal sum of the mapped tuples, for tuples `a` and `b` without constant term. -/
theorem map_addVia_of_constantCoeff (F : MvFormalGroup R g) {S T τ : Type*} [CommRing S]
    [CommRing T] (ψ : R →+* S) (χ : S →+* T) {a b : Fin g → MvPowerSeries τ S}
    (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0) (j : Fin g) :
    (F.addVia ψ a b j).map χ =
      F.addVia (χ.comp ψ) (fun i => (a i).map χ) (fun i => (b i).map χ) j := by
  rw [addVia, addVia, map_subst₂ χ ha hb, map_map]

/-- The series `[n]_F(X)` have no constant term. -/
theorem constantCoeff_nsmul (F : MvFormalGroup R g) (n : ℕ) (j : Fin g) :
    constantCoeff (F.nsmul n j) = 0 := by
  induction n generalizing j with
  | zero => exact map_zero _
  | succ n ih => exact constantCoeff_subst₂ (F.constantCoeff_law j) constantCoeff_X ih

/-- **The logarithm of `[n]_F(X)`**: `ℓ([n]_F(X)) = n ℓ(X)`, for a logarithm `ℓ` of `F` over
`K`, the coefficients of `[n]_F` being mapped to `K` along `φ`. -/
theorem IsLogarithm.subst_map_nsmul {K : Type*} [CommRing K] {φ : R →+* K}
    {ℓ : Fin g → MvPowerSeries (Fin g) K} (hℓ : F.IsLogarithm φ ℓ) (n : ℕ) (k : Fin g) :
    subst (fun j => (F.nsmul n j).map φ) (ℓ k) = n • ℓ k := by
  induction n with
  | zero =>
    have h : (fun j => (F.nsmul 0 j).map φ) = 0 :=
      funext fun j => map_zero (MvPowerSeries.map φ)
    rw [h, zero_smul]
    exact subst_zero_of_constantCoeff_zero (hℓ.1 k)
  | succ n ih =>
    have h : (fun j => (F.nsmul (n + 1) j).map φ) =
        F.addVia φ (fun i => X i) fun j => (F.nsmul n j).map φ := by
      funext j
      rw [nsmul, F.map_addVia_of_constantCoeff _ _ (fun i => constantCoeff_X i)
        (F.constantCoeff_nsmul n), RingHom.comp_id]
      simp only [map_X]
    rw [h, hℓ.subst_addVia (fun i => constantCoeff_X i)
      (fun i => by rw [constantCoeff_map, F.constantCoeff_nsmul, map_zero]) k, ih,
      congr_fun subst_self, id, succ_nsmul, add_comm]

/-- **The coefficients of `f(T a)`.** For a power series `f = ∑ c_I X^I` in `g` variables and a
tuple `a` of scalars, the coefficient of `T^n` in `f(a_1 T, …, a_g T)` is
`∑_{|I| = n} c_I a^I`. -/
theorem coeff_subst_C_mul_X {K : Type*} [CommRing K] (f : MvPowerSeries (Fin g) K)
    (a : Fin g → K) (n : ℕ) :
    PowerSeries.coeff n (subst (fun i => PowerSeries.C (a i) * PowerSeries.X) f) =
      ∑ I ∈ Finset.univ.finsuppAntidiag n, coeff I f * ∏ i, a i ^ I i := by
  have ha : HasSubst fun i => PowerSeries.C (a i) * PowerSeries.X :=
    hasSubst_of_constantCoeff_zero fun i => by
      change PowerSeries.constantCoeff (PowerSeries.C (a i) * PowerSeries.X) = 0
      simp
  -- the substituted monomial `(a T)^I` is `a^I T^|I|`
  have hmon : ∀ I : Fin g →₀ ℕ,
      (I.prod fun s e => (PowerSeries.C (a s) * PowerSeries.X) ^ e) =
        PowerSeries.C (∏ i, a i ^ I i) * PowerSeries.X ^ I.degree := by
    intro I
    rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finsupp.degree_eq_sum, map_prod,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [mul_pow, map_pow]
  rw [PowerSeries.coeff, coeff_subst ha]
  simp only [← PowerSeries.coeff_def rfl, hmon, PowerSeries.coeff_C_mul_X_pow, smul_eq_mul,
    Finsupp.single_eq_same, Finsupp.degree_eq_sum]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.finsuppAntidiag n)]
  · refine Finset.sum_congr rfl fun I hI => ?_
    rw [Finset.mem_finsuppAntidiag] at hI
    rw [ite_eq_left_iff.2 fun h => (h hI.1.symm).elim]
  · intro I hI
    by_contra hIn
    refine hI ?_
    rw [Finset.mem_coe, Finset.mem_finsuppAntidiag, not_and] at hIn
    dsimp only
    split_ifs with h
    · exact (hIn h.symm (Finset.subset_univ _)).elim
    · exact mul_zero _

end SectionConjecture.MvFormalGroup
