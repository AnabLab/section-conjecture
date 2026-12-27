import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import SectionConjecture.LogBound.GeneratingLine.Pullback

/-! Leading terms of the pullback after a high degree perturbation. -/

set_option autoImplicit false

noncomputable section
open scoped unitInterval
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {E : Type} [Field E] [Algebra E ℂ] {ι : Type} [Fintype ι]

variable {c v : ι → E}

/-- A degree bound and its coefficient. The coefficient can vanish, in
particular on individual coordinates or monomials. -/
private def AtDegree (p : ℂ[X]) (n : ℕ) (z : ℂ) : Prop :=
  p.natDegree ≤ n ∧ p.coeff n = z

namespace AtDegree

variable {p q : ℂ[X]} {m n : ℕ} {z w : ℂ}

private lemma of_lt (h : p.natDegree < n) : AtDegree p n 0 :=
  ⟨h.le, coeff_eq_zero_of_natDegree_lt h⟩

private lemma const (z : ℂ) : AtDegree (C z) 0 z := by
  simp [AtDegree]

private lemma add (hp : AtDegree p n z) (hq : AtDegree q n w) :
    AtDegree (p + q) n (z + w) :=
  ⟨natDegree_add_le_of_degree_le hp.1 hq.1, by rw [coeff_add, hp.2, hq.2]⟩

private lemma mul (hp : AtDegree p m z) (hq : AtDegree q n w) :
    AtDegree (p * q) (m + n) (z * w) :=
  ⟨natDegree_mul_le_of_le hp.1 hq.1, by
    rw [coeff_mul_add_eq_of_natDegree_le hp.1 hq.1, hp.2, hq.2]⟩

private lemma pow (hp : AtDegree p m z) (n : ℕ) :
    AtDegree (p ^ n) (n * m) (z ^ n) :=
  ⟨natDegree_pow_le_of_le _ hp.1, by rw [coeff_pow_of_natDegree_le hp.1, hp.2]⟩

private lemma prod {α : Type} {f : α → ℂ[X]} {d : α → ℕ} {a : α → ℂ}
    (s : Finset α) (h : ∀ i, AtDegree (f i) (d i) (a i)) :
    AtDegree (∏ i ∈ s, f i) (∑ i ∈ s, d i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AtDegree]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i).mul ih

private lemma sum {α : Type} {f : α → ℂ[X]} {a : α → ℂ}
    (s : Finset α) (h : ∀ i ∈ s, AtDegree (f i) m (a i)) :
    AtDegree (∑ i ∈ s, f i) m (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AtDegree]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end AtDegree

omit [Fintype ι] in
/-- Nontriviality of the polynomial test for the degree at infinity. -/
theorem top_component_ne_zero {g : MvPolynomial ι ℂ} (hg : g ≠ 0) :
    MvPolynomial.homogeneousComponent g.totalDegree g ≠ 0 := by
  obtain ⟨d, hd, hdg⟩ := g.support.exists_mem_eq_sup
    (MvPolynomial.support_nonempty.mpr hg) Finsupp.degree
  have h : Finsupp.degree d = g.totalDegree := hdg.symm
  intro hzero
  apply MvPolynomial.mem_support_iff.mp hd
  have hcoeff := MvPolynomial.coeff_homogeneousComponent g.totalDegree g d
  rw [hzero, AddMonoidAlgebra.coeff_zero, ite_eq_left h] at hcoeff
  exact hcoeff.symm

namespace Formula

omit [Fintype ι] in
private lemma num_lt (P : Formula c v) {m : ℕ}
    (hD : P.D.natDegree ≤ m) (hB : P.B.natDegree ≤ m) (i : ι)
    (hA : (P.A i).natDegree ≤ m) (b : ι → ℂ) :
    (P.num b i).natDegree < m + 3 := by
  apply Nat.lt_succ_of_le
  apply natDegree_add_le_of_degree_le
  · have ht : (C (b i) + X * C (algebraMap E ℂ (v i))).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) ((natDegree_mul_C_le _ _).trans (by simp))
    refine (natDegree_mul_le_of_le ht (natDegree_map_le.trans hD)).trans ?_
    omega
  · have hu := natDegree_add_le_of_degree_le
      (natDegree_map_le (f := algebraMap E ℂ) |>.trans hA)
      ((natDegree_mul_C_le _ (b i)).trans (natDegree_map_le (f := algebraMap E ℂ) |>.trans hB))
    refine (natDegree_mul_le_of_le (show (X ^ 2 : ℂ[X]).natDegree ≤ 2 by simp) hu).trans ?_
    omega

omit [Fintype ι] in
private lemma perturb_num (P : Formula c v) {m : ℕ} (a : ι → E) (b : ι → ℂ) (i : ι)
    (h : (P.num b i).natDegree < m + 3) :
    AtDegree ((P.perturb m a).num b i) (m + 3) (algebraMap E ℂ (a i)) := by
  have hX : AtDegree X 1 1 := by simp [AtDegree]
  have hX' : AtDegree (X - 1) 1 1 := by
    have he : (X - 1 : ℂ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℂ)
    simp [AtDegree, he, coeff_sub, coeff_one]
  have hh := (hX.pow 2).mul ((hX'.mul (hX.pow m)).mul (AtDegree.const (algebraMap E ℂ (a i))))
  have hh' : AtDegree (X ^ 2 * ((X - 1) * X ^ m * C (algebraMap E ℂ (a i)))) (m+3)
      (algebraMap E ℂ (a i)) := by
    simpa only [mul_one, one_pow, one_mul, Nat.add_zero,
      show 2 + (1 + m) = m+3 by omega] using hh
  have he : (P.perturb m a).num b i = P.num b i +
      X ^ 2 * ((X - 1) * X ^ m * C (algebraMap E ℂ (a i))) := by
    simp only [num, perturb, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow]
    rw [add_right_comm ((P.A i).map _), mul_add, ← add_assoc]
  rw [he]
  simpa only [zero_add] using (AtDegree.of_lt h).add hh'

private lemma cleared_atDegree (P : Formula c v) (g : MvPolynomial ι ℂ) (b z : ι → ℂ) {n : ℕ}
    (hd : (P.D.map (algebraMap E ℂ)).natDegree < n) (hn : ∀ i, AtDegree (P.num b i) n (z i)) :
    AtDegree (P.cleared g b) (n * g.totalDegree)
      (MvPolynomial.eval z (MvPolynomial.homogeneousComponent g.totalDegree g)) := by
  rw [MvPolynomial.homogeneousComponent_apply, _root_.map_sum, Finset.sum_filter]
  apply AtDegree.sum
  intro d h
  have hle : d.degree ≤ g.totalDegree := MvPolynomial.le_totalDegree h
  have hp := AtDegree.prod Finset.univ (fun i => (hn i).pow (d i))
  rw [← Finset.sum_mul, ← Finsupp.degree_eq_sum] at hp
  have hq := ((AtDegree.const (g.coeff d)).mul
    ((AtDegree.of_lt hd).pow (g.totalDegree - d.degree))).mul hp
  rw [zero_add, ← add_mul, Nat.sub_add_cancel hle, mul_comm g.totalDegree] at hq
  by_cases he : d.degree = g.totalDegree
  · rw [ite_eq_left he, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    rw [show (0 : ℂ) ^ (g.totalDegree - d.degree) = 1 by simp [he], mul_one] at hq
    exact hq
  · rw [ite_eq_right he]
    rw [zero_pow (show g.totalDegree - d.degree ≠ 0 by omega), mul_zero, zero_mul] at hq
    exact hq

/-- One bound on the perturbation degree works at every horizontal input.
The coefficient in that degree is the top homogeneous part evaluated
at the vector of perturbation coefficients. -/
theorem perturb_degree (P : Formula c v) (g : MvPolynomial ι ℂ) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ a : ι → E,
      MvPolynomial.eval (algebraMap E ℂ ∘ a)
        (MvPolynomial.homogeneousComponent g.totalDegree g) ≠ 0 →
      ∀ b : ι → ℂ, ((P.perturb m a).cleared g b).natDegree = (m + 3) * g.totalDegree := by
  have hA : ∀ᶠ m : ℕ in Filter.atTop, ∀ i, (P.A i).natDegree ≤ m :=
    Filter.eventually_all.mpr fun _ => Filter.eventually_ge_atTop _
  filter_upwards [Filter.eventually_ge_atTop P.D.natDegree, Filter.eventually_ge_atTop P.B.natDegree,
    hA] with m hd hb ha
  intro a he b
  have hD : (P.D.map (algebraMap E ℂ)).natDegree < m + 3 :=
    (natDegree_map_le.trans hd).trans_lt (by omega)
  have H := (P.perturb m a).cleared_atDegree g b (algebraMap E ℂ ∘ a) hD
    (fun i => P.perturb_num a b i (P.num_lt hd hb i (ha i) b))
  exact natDegree_eq_of_le_of_coeff_ne_zero H.1 (H.2.trans_ne he)

end Formula
end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
