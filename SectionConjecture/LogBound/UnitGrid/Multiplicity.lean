import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Finset
import SectionConjecture.LogBound.UnitGrid.Translation

/-!
# Residue multiplicities on product grids

Lemma 23.3 (`lem:mass`), proof of (23.6). Use an injective list
on each axis. The recursive degree bound uses the leading
coefficient in one variable and Taylor coefficients in the rest.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.UnitGrid

noncomputable section

variable {F : Type} [Field F] {n L : ℕ}

/-- An injective list on the line contributes at most the degree. -/
theorem count_line (Q : Polynomial F) (u : Fin L → F) (hu : Function.Injective u) :
    ∑ i, Q.rootMultiplicity (u i) ≤ Q.natDegree := by
  classical
  let s := Finset.univ.image u
  calc
    _ = ∑ x ∈ s, Q.roots.count x := by
      unfold s
      rw [Finset.sum_image hu.injOn]
      simp only [Polynomial.count_roots]
    _ ≤ ∑ x ∈ s ∪ Q.roots.toFinset, Q.roots.count x :=
      Finset.sum_le_sum_of_subset (Finset.subset_union_left)
    _ = Q.roots.card :=
      Multiset.sum_count_eq_card fun _ h => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr h)
    _ ≤ _ := Polynomial.card_roots' _

theorem line_witness {Q : Polynomial F} (hQ : Q ≠ 0) (x : F) :
    (Polynomial.taylor x Q).coeff (Q.rootMultiplicity x) ≠ 0 := by
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]
  exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr
    (show Polynomial.taylorEquiv x Q ≠ 0 from EmbeddingLike.map_ne_zero_iff.mpr hQ)

theorem degree_sectionAt (P : MvPolynomial (Fin (n+1)) F)
    (x : Fin n → F) (a : Fin n →₀ ℕ) :
    (sectionAt P x a).natDegree ≤ (finSuccEquiv F n P).natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [sectionAt_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero]
  simp

/-- At each point of a line above the same tail use the same
tail coefficient and the multiplicity in the first variable. -/
theorem line (P : MvPolynomial (Fin (n+1)) F)
    (x : Fin n → F) (a : Fin n →₀ ℕ)
    (ha : (shift x (finSuccEquiv F n P).leadingCoeff).coeff a ≠ 0)
    (u : Fin L → F) (hu : Function.Injective u) :
    ∃ r : Fin L → ℕ, (∀ i, (shift (Fin.cons (u i) x) P).coeff (a.cons (r i)) ≠ 0) ∧
      ∑ i, r i ≤ (finSuccEquiv F n P).natDegree := by
  let Q := sectionAt P x a
  have hQ : Q ≠ 0 := by
    intro h
    have he := sectionAt_coeff P x a (finSuccEquiv F n P).natDegree
    change (Q.coeff _) = _ at he
    rw [h, Polynomial.coeff_zero] at he
    exact ha he.symm
  refine ⟨fun i => Q.rootMultiplicity (u i), ?_,
    (count_line Q u hu).trans (degree_sectionAt P x a)⟩
  intro i
  rw [← sectionAt_taylor]
  simpa only [Fin.cons_zero, Fin.cons_succ] using line_witness hQ (u i)

/-- Total order of a monomial. -/
def order (a : Fin n →₀ ℕ) := a.sum fun _ e => e

theorem order_cons (a : Fin n →₀ ℕ) (i : ℕ) :
    order (a.cons i) = i + order a := Finsupp.sum_cons n a i

/-- Lemma 23.3, multiplicity bound on a product of residue lists.
Exhibit actual nonzero Taylor coefficients with small total cost.
The extra factor L makes the statement also work in dimension zero. -/
theorem witnesses (P : MvPolynomial (Fin n) F) (hP : P ≠ 0)
    (u : Fin n → Fin L → F) (hu : ∀ i, Function.Injective (u i)) :
    ∃ a : (Fin n → Fin L) → Fin n →₀ ℕ,
      (∀ z, (shift (fun i => u i (z i)) P).coeff (a z) ≠ 0) ∧
      (∑ z, order (a z)) * L ≤ P.totalDegree * L ^ n := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, ?_, by simp [order]⟩
    intro z
    have h0 : P.coeff 0 ≠ 0 := by
      intro h
      exact hP ((eq_C_of_isEmpty P).trans (by rw [h, map_zero]))
    rw [eq_C_of_isEmpty P, shift_C]
    simpa using h0
  | succ n ih =>
    let Q := finSuccEquiv F n P
    have hQ : Q ≠ 0 := EmbeddingLike.map_ne_zero_iff.mpr hP
    have hc := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have hd : Q.leadingCoeff.totalDegree + Q.natDegree ≤ P.totalDegree :=
      totalDegree_coeff_finSuccEquiv_add_le P Q.natDegree hc
    obtain ⟨a, ha, hsum⟩ := ih Q.leadingCoeff hc (fun i => u i.succ) (fun i => hu _)
    have hh (z : Fin n → Fin L) :=
      line P (fun i => u i.succ (z i)) (a z) (ha z) (u 0) (hu 0)
    let r (z : Fin n → Fin L) := (hh z).choose
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Fin L)
    let b (z : Fin (n+1) → Fin L) :=
      (a (Fin.tail z)).cons (r (Fin.tail z) (z 0))
    refine ⟨b, ?_, ?_⟩
    · intro z
      have ht : (fun i => u i (z i)) =
          Fin.cons (u 0 (z 0)) (fun i => u i.succ (Fin.tail z i)) := by
        funext i
        cases i using Fin.cases <;> simp [Fin.tail]
      rw [ht]
      exact (hh (Fin.tail z)).choose_spec.1 (z 0)
    · have hl : (∑ z, order (b z)) ≤ L ^ n * Q.natDegree + L * ∑ z, order (a z) := by
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
        calc
          _ ≤ ∑ z, (Q.natDegree + L * order (a z)) := by
            refine Finset.sum_le_sum fun z _ => ?_
            have f (i : Fin L) : order (b (e (i,z))) = r z i + order (a z) := by
              simp [b, e, Fin.consEquiv, order_cons]
            simp only [f, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
            exact Nat.add_le_add_right (hh z).choose_spec.2 _
          _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum]
      calc
        _ ≤ (L ^ n * Q.natDegree + L * ∑ z, order (a z)) * L := Nat.mul_le_mul_right _ hl
        _ = (Q.natDegree * L ^ n + ((∑ z, order (a z)) * L)) * L := by
          rw [mul_comm (L ^ n), mul_comm L (∑ z, order (a z))]
        _ ≤ (Q.natDegree * L ^ n + Q.leadingCoeff.totalDegree * L ^ n) * L :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_left hsum _)
        _ ≤ _ := by
          rw [← add_mul, add_comm, mul_assoc, ← pow_succ]
          exact Nat.mul_le_mul_right _ hd

/-- The strict numerical hypothesis of (23.6) forces one of the
requested coefficients to detect any nonzero polynomial. -/
theorem detects (P : MvPolynomial (Fin n) F) (hP : P ≠ 0)
    (u : Fin n → Fin L → F) (hu : ∀ i, Function.Injective (u i))
    (s : Finset (Fin n → Fin L)) (m : ℕ) (hn : 0 < n) (hL : 0 < L)
    (hs : P.totalDegree * L ^ (n-1) < s.card * m) :
    ∃ z ∈ s, ∃ a : Fin n →₀ ℕ, order a < m ∧ (shift (fun i => u i (z i)) P).coeff a ≠ 0 := by
  obtain ⟨a, ha, hb⟩ := witnesses P hP u hu
  by_contra! h
  have hle : s.card * m ≤ ∑ z, order (a z) := calc
    _ = ∑ _z ∈ s, m := by simp
    _ ≤ ∑ z ∈ s, order (a z) := Finset.sum_le_sum fun z hz =>
      le_of_not_gt fun ht => ha z (h z hz (a z) ht)
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have ht := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (hs.trans_le hle) hL) hb
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn] at ht
  exact (lt_irrefl _ ht)

end
end SectionConjecture.LogBound.UnitGrid
