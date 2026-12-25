import SectionConjecture.Foundations.MvFormalGroupLog

/-!
# The logarithm of a formal sum

In the proof of Lemma 2.2 (`intnorms.tex`, lines 174–182), the formal sum
`S(T) = ∑^F_τ T a_τ` of finitely many tuples `a_τ` satisfies
`ℓ(S(T)) = ∑_I c_I (∑_τ a_τ^I) T^|I|`, for a logarithm `ℓ = ∑ c_I X^I` of `F`. With `a_τ = τ(w)`
the inner sums are the traces `Tr(w^I)`. The file also shows that formal sums and the multiples
`[n]_F` have no constant term, and that `ℓ([n]_F(X)) = n ℓ(X)`
(`MvFormalGroup.IsLogarithm.subst_map_nsmul`).
-/

noncomputable section

namespace SectionConjecture.MvFormalGroup

open MvPowerSeries

variable {R : Type*} [CommRing R] {g : ℕ} (F : MvFormalGroup R g)

/-- The formal sum `F(a, b)` of two tuples without constant term has no constant term. -/
theorem constantCoeff_addVia {S τ : Type*} [CommRing S] (φ : R →+* S)
    {a b : Fin g → MvPowerSeries τ S} (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) (j : Fin g) :
    constantCoeff (F.addVia φ a b j) = 0 := by
  have h : ∀ x : Fin 2 × Fin g, constantCoeff (![a, b] x.1 x.2) = 0 := by
    rintro ⟨x, i⟩
    fin_cases x
    · exact ha i
    · exact hb i
  exact constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero h) h
    (by rw [constantCoeff_map, F.constantCoeff_law, map_zero])

/-- The formal sum `∑^F a` of a list of tuples without constant term has no constant term. -/
theorem constantCoeff_foldr_addVia {S τ : Type*} [CommRing S] (φ : R →+* S)
    (l : List (Fin g → MvPowerSeries τ S)) (hl : ∀ a ∈ l, ∀ i, constantCoeff (a i) = 0)
    (j : Fin g) : constantCoeff (l.foldr (F.addVia φ) 0 j) = 0 := by
  induction l generalizing j with
  | nil => simp
  | cons a l ih =>
    exact F.constantCoeff_addVia φ (hl a List.mem_cons_self)
      (ih fun b hb => hl b (List.mem_cons_of_mem a hb)) j

/-- The multiples `[n]_F` have no constant term. -/
theorem constantCoeff_nsmul (n : ℕ) (j : Fin g) : constantCoeff (F.nsmul n j) = 0 := by
  induction n generalizing j with
  | zero => simp [nsmul]
  | succ n ih => exact F.constantCoeff_addVia (RingHom.id R) (fun i => constantCoeff_X i) ih j

variable {F} in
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

/-- **The logarithm of a formal sum** (Lemma 2.2, `intnorms.tex`, lines 174–182). Let `ℓ` be a
logarithm of `F` over `K`, and `a_1, …, a_m` tuples in `K^g`. The coefficient of `T^n` in
`ℓ_k(∑^F_τ T a_τ)` is `∑_{|I| = n} c_{k,I} ∑_τ a_τ^I`.

Proof sketch. `ℓ(F(a, b)) = ℓ(a) + ℓ(b)` for tuples without constant term, by substituting `a`
and `b` into the identity `ℓ(F(X, Y)) = ℓ(X) + ℓ(Y)`, and `ℓ(0) = 0`. By induction on the list,
`ℓ(S(T)) = ∑_τ ℓ(T a_τ)`, and the coefficient of `T^n` in `ℓ_k(T a)` is
`∑_{|I| = n} c_{k,I} a^I`.

Proof: from `MvFormalGroup.IsLogarithm.subst_addVia` and `MvFormalGroup.coeff_subst_C_mul_X`. -/
theorem coeff_subst_foldr_addVia {K : Type*} [CommRing K] (φ : R →+* K)
    {ℓ : Fin g → MvPowerSeries (Fin g) K} (hℓ : F.IsLogarithm φ ℓ) (l : List (Fin g → K))
    (k : Fin g) (n : ℕ) :
    PowerSeries.coeff n (MvPowerSeries.subst
        ((l.map fun a i => PowerSeries.C (a i) * PowerSeries.X).foldr (F.addVia φ) 0) (ℓ k)) =
      ∑ I ∈ Finset.univ.finsuppAntidiag n,
        coeff I (ℓ k) * (l.map fun a => ∏ i, a i ^ I i).sum := by
  have hT : ∀ a : Fin g → K, ∀ i,
      constantCoeff (PowerSeries.C (a i) * PowerSeries.X : PowerSeries K) = 0 := fun a i => by
    change PowerSeries.constantCoeff (PowerSeries.C (a i) * PowerSeries.X) = 0
    simp
  induction l with
  | nil =>
    simp [subst_zero_of_constantCoeff_zero (hℓ.1 k)]
  | cons a l ih =>
    rw [List.map_cons, List.foldr_cons, hℓ.subst_addVia (hT a)
      (F.constantCoeff_foldr_addVia φ _ fun b hb => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hb
        exact hT b) k, map_add, ih, coeff_subst_C_mul_X, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [List.map_cons, List.sum_cons, mul_add]

end SectionConjecture.MvFormalGroup
