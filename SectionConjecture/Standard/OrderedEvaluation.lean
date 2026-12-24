import SectionConjecture.Standard.OrderedMonomials
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Ordered polynomial evaluation in filtered algebras

For draft §5, Lemma 5.2. We use ordered monomials to approximate elements of each
ideal power. In a finite quotient in which the generators have nilpotence bound `N`,
they span using only exponents less than `N`. When the dimension of that quotient
is `N ^ d`, the truncated monomials are a basis and distinguish the degrees below `N`.
-/

noncomputable section

namespace SectionConjecture.Standard

open MvPolynomial

/-- If a specialization kills the monomials outside a finite box and its target has the
dimension of that box, a homogeneous polynomial of degree below the truncation bound cannot
have the same image as a polynomial supported in strictly higher degrees unless it is zero.
This is the finite-level dimension step for the associated graded in draft §5. -/
theorem eq_zero_of_homogeneous_of_box_specialization {k B : Type*}
    [Field k] [AddCommGroup B] [Module k B] [Module.Finite k B] {d N : ℕ}
    (L : MvPolynomial (Fin d) k →ₗ[k] B)
    (hkill : ∀ a c, (∃ i, N ≤ a i) → L (monomial a c) = 0)
    (hdim : Module.finrank k B = N ^ d) (hsurj : Function.Surjective L)
    {n : ℕ} {f g : MvPolynomial (Fin d) k} (hf : f.IsHomogeneous n) (hn : n < N)
    (hg : ∀ a ∈ g.support, n + 1 ≤ a.degree) (heq : L f = L g) : f = 0 := by
  classical
  let C : Set (Fin d →₀ ℕ) := {a | ∀ i, a i < N}
  let V := restrictSupport k C
  let e : C ≃ (Fin d → Fin N) :=
    { toFun := fun a i ↦ ⟨a.val i, a.prop i⟩
      invFun := fun b ↦
        ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (b i : ℕ)), by
          intro i
          exact (b i).isLt⟩
      left_inv := fun a ↦ Subtype.ext (Finsupp.equivFunOnFinite_symm_coe a.val)
      right_inv := fun b ↦ funext fun i ↦ Fin.ext rfl }
  let : Finite C := Finite.of_equiv _ e.symm
  let : Module.Finite k V := Module.Finite.of_basis (basisRestrictSupport k C)
  have hdimV : Module.finrank k V = Module.finrank k B := by
    rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport k C), Nat.card_congr e,
      Nat.card_fun, Nat.card_fin, Nat.card_fin, hdim]
  let trunc (z : MvPolynomial (Fin d) k) : MvPolynomial (Fin d) k :=
    AddMonoidAlgebra.ofCoeff ((AddMonoidAlgebra.coeff z).filter (· ∈ C))
  have hcoeff (z : MvPolynomial (Fin d) k) (a : Fin d →₀ ℕ) :
      (trunc z).coeff a = if a ∈ C then z.coeff a else 0 := rfl
  have htrunc (z : MvPolynomial (Fin d) k) : trunc z ∈ V := by
    refine (mem_restrictSupport_iff k).mpr fun a ha ↦ ?_
    have hne := mem_support_iff.mp ha
    rw [hcoeff] at hne
    by_contra h
    exact hne (ite_eq_right h)
  have hzero (z : MvPolynomial (Fin d) k) (hz : ∀ a ∈ z.support, a ∉ C) : L z = 0 := by
    conv_lhs => rw [z.as_sum]
    rw [map_sum]
    exact Finset.sum_eq_zero fun a ha ↦ hkill a _ (by
      have h := hz a ha
      simpa only [C, Set.mem_ofPred_eq, not_forall, not_lt] using h)
  have hL (z : MvPolynomial (Fin d) k) : L (trunc z) = L z := by
    apply sub_eq_zero.mp
    rw [← map_sub, hzero]
    intro a ha hC
    refine (mem_support_iff.mp ha) ?_
    change lcoeff k a (trunc z - z) = 0
    rw [map_sub]
    change (trunc z).coeff a - z.coeff a = 0
    rw [hcoeff, ite_eq_left hC, sub_self]
  let L' := L.domRestrict V
  have hinj : Function.Injective L' :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimV).mpr (by
      intro b
      obtain ⟨z, rfl⟩ := hsurj b
      exact ⟨⟨trunc z, htrunc z⟩, hL z⟩)
  have hfdeg {a : Fin d →₀ ℕ} (ha : a ∈ f.support) : n = a.degree :=
    hf.degree_eq_sum_deg_support ha
  have hfV : f ∈ V := (mem_restrictSupport_iff k).mpr fun a ha i ↦
    (Finsupp.le_degree i a).trans_lt ((hfdeg ha).symm.trans_lt hn)
  have hft : f = trunc g := congrArg Subtype.val
    (hinj (a₁ := ⟨f, hfV⟩) (a₂ := ⟨trunc g, htrunc g⟩) (heq.trans (hL g).symm))
  by_contra hf0
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero hf0
  have hfa : a ∈ f.support := mem_support_iff.mpr ha
  have hga : a ∉ g.support := fun hga ↦ Nat.not_succ_le_self n (hfdeg hfa ▸ hg a hga)
  have hgzero : g.coeff a = 0 := notMem_support_iff.mp hga
  exact ha (by rw [hft, hcoeff, hgzero, ite_self])

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {d : ℕ}

/-- Evaluate a polynomial linearly by placing its monomial factors in index order.
The elements of the target algebra need not commute. -/
def orderedEval (k : Type*) [Field k] [Algebra k A] (x : Fin d → A) :
    MvPolynomial (Fin d) k →ₗ[k] A :=
  (basisMonomials (Fin d) k).constr k (orderedMonomial x)

variable (x : Fin d → A)

@[simp] theorem orderedEval_monomial (a : Fin d →₀ ℕ) (c : k) :
    orderedEval k x (monomial a c) = c • orderedMonomial x a := by
  have h : orderedEval k x (monomial a (1 : k)) = orderedMonomial x a := by
    simpa only [orderedEval, coe_basisMonomials] using
      (basisMonomials (Fin d) k).constr_basis k (orderedMonomial x) a
  rw [← h, ← map_smul, smul_monomial, smul_eq_mul, mul_one]

@[simp] theorem orderedEval_C (c : k) :
    orderedEval k x (C c) = algebraMap k A c := by
  rw [← monomial_zero', orderedEval_monomial, orderedMonomial_zero, Algebra.smul_def, mul_one]

@[simp] theorem orderedEval_X (i : Fin d) :
    orderedEval k x (X i) = x i := by
  change orderedEval k x (monomial (Finsupp.single i 1) 1) = _
  rw [orderedEval_monomial, one_smul, orderedMonomial_single]

variable (I : Ideal A) [I.IsTwoSided]

private theorem degree_of_mem {n : ℕ} {a : Fin d →₀ ℕ} {f : MvPolynomial (Fin d) k}
    (hf : f.IsHomogeneous n) (ha : a ∈ f.support) : a.degree = n := by
  rw [Finsupp.degree_apply, hf.degree_eq_sum_deg_support ha]

/-- Homogeneous evaluation lands in the corresponding filtration step. -/
theorem orderedEval_mem_pow (hx : ∀ i, x i ∈ I) {n : ℕ}
    {f : MvPolynomial (Fin d) k} (hf : f.IsHomogeneous n) :
    orderedEval k x f ∈ I ^ n := by
  rw [f.as_sum, map_sum]
  refine Ideal.sum_mem _ fun a ha ↦ ?_
  rw [orderedEval_monomial, Algebra.smul_def]
  apply Ideal.mul_mem_left
  rw [← show a.degree = n from degree_of_mem hf ha]
  exact orderedMonomial_mem_pow I x hx a

/-- Multiplication of homogeneous polynomials agrees with ordered evaluation
modulo the next power of the ideal. -/
theorem orderedEval_mul_sub_mem (hx : ∀ i, x i ∈ I)
    (hc : ∀ i j, x i * x j - x j * x i ∈ I ^ 3)
    {m n : ℕ} {f g : MvPolynomial (Fin d) k} (hf : f.IsHomogeneous m) (hg : g.IsHomogeneous n) :
    orderedEval k x f * orderedEval k x g - orderedEval k x (f * g) ∈ I ^ (m + n + 1) := by
  rw [f.as_sum, g.as_sum, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul, map_sum,
    ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun a ha ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun b hb ↦ ?_
  rw [monomial_mul_monomial, orderedEval_monomial, orderedEval_monomial, orderedEval_monomial,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_sub, Algebra.smul_def]
  apply Ideal.mul_mem_left
  rw [← show a.degree = m from degree_of_mem hf ha, ← show b.degree = n from degree_of_mem hg hb]
  exact orderedMonomial_mul_sub_mem_pow I x hx hc a b

private theorem pow_succ_mul (n : ℕ) : I ^ (n + 1) = I ^ n * I := by
  rw [Ideal.IsTwoSided.pow_add, Submodule.pow_one]

/-- If the elements generate the ideal on the left, their ordered monomials span
the associated graded over the residue field. -/
theorem exists_homogeneous_approx (hx : ∀ i, x i ∈ I)
    (hc : ∀ i j, x i * x j - x j * x i ∈ I ^ 3)
    (hs : I ≤ Ideal.span (Set.range x)) (hres : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ I)
    (n : ℕ) {y : A} (hy : y ∈ I ^ n) :
    ∃ f : MvPolynomial (Fin d) k, f.IsHomogeneous n ∧ y - orderedEval k x f ∈ I ^ (n + 1) := by
  induction n generalizing y with
  | zero =>
    obtain ⟨c, hc⟩ := hres y
    exact ⟨C c, isHomogeneous_C _ c, by simpa only [orderedEval_C, zero_add, Submodule.pow_one] using hc⟩
  | succ n ih =>
    let S (a : A) := ∃ f : MvPolynomial (Fin d) k, f.IsHomogeneous (n + 1) ∧
      a - orderedEval k x f ∈ I ^ (n + 1 + 1)
    have hadd (a b : A) (ha : S a) (hb : S b) : S (a + b) := by
      obtain ⟨f, hf, haf⟩ := ha
      obtain ⟨g, hg, hbg⟩ := hb
      refine ⟨f + g, hf.add hg, ?_⟩
      rw [map_add, add_sub_add_comm]
      exact add_mem haf hbg
    rw [pow_succ_mul I] at hy
    refine Submodule.mul_induction_on (C := S) hy ?_ hadd
    intro a ha b hb
    have hspan : b ∈ Submodule.span A (Set.range x) := hs hb
    clear hb
    induction hspan using Submodule.span_induction generalizing a with
    | mem b hb =>
      obtain ⟨i, rfl⟩ := hb
      obtain ⟨f, hf, haf⟩ := ih ha
      refine ⟨f * X i, hf.mul (isHomogeneous_X _ _), ?_⟩
      have h := orderedEval_mul_sub_mem x I hx hc hf (isHomogeneous_X _ i)
      rw [orderedEval_X] at h
      rw [← sub_add_sub_cancel _ (orderedEval k x f * x i), ← sub_mul]
      exact add_mem (by rw [pow_succ_mul I]; exact Ideal.mul_mem_mul haf (hx i)) h
    | zero =>
      rw [mul_zero]
      exact ⟨0, isHomogeneous_zero _ _ _, by simp⟩
    | add b c _ _ ib ic => rw [mul_add]; exact hadd _ _ (ib a ha) (ic a ha)
    | smul r b _ ib =>
      rw [smul_eq_mul, ← mul_assoc]
      exact ib _ (Ideal.mul_mem_right _ _ ha)

/-- In a quotient where a power of the ideal vanishes, successive homogeneous
approximations give an exact polynomial expression with a lower degree bound. -/
theorem exists_orderedEval_of_nilpotent {B : Type*} [Ring B] [Algebra k B]
    (φ : A →ₐ[k] B) (hx : ∀ i, x i ∈ I)
    (hc : ∀ i j, x i * x j - x j * x i ∈ I ^ 3)
    (hs : I ≤ Ideal.span (Set.range x)) (hres : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ I)
    (r n : ℕ) {y : A} (hy : y ∈ I ^ n) (hr : ∀ a ∈ I ^ (n + r), φ a = 0) :
    ∃ f : MvPolynomial (Fin d) k, (∀ a ∈ f.support, n ≤ a.degree) ∧ φ (orderedEval k x f) = φ y := by
  induction r generalizing n y with
  | zero =>
    exact ⟨0, by simp, by rw [map_zero, map_zero, hr y hy]⟩
  | succ r ih =>
    obtain ⟨f, hf, he⟩ := exists_homogeneous_approx x I hx hc hs hres n hy
    obtain ⟨g, hg, heg⟩ := ih (n + 1) he (by rwa [Nat.add_right_comm])
    refine ⟨f + g, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_union.mp (support_add ha) with h | h
      · exact le_of_eq (degree_of_mem hf h).symm
      · exact Nat.le_of_succ_le (hg a h)
    · rw [map_add, map_add, heg, map_sub, add_sub_cancel]

/-- Independence in degree `n` follows from a single quotient of the right dimension.
In the quotient every exponent can be truncated at `N`, so the spanning family has
exactly as many terms as the dimension. -/
theorem eq_zero_of_orderedEval_mem_succ {B : Type*} [Ring B] [Algebra k B] [Module.Finite k B]
    (φ : A →ₐ[k] B) (hx : ∀ i, x i ∈ I)
    (hc : ∀ i j, x i * x j - x j * x i ∈ I ^ 3)
    (hs : I ≤ Ideal.span (Set.range x)) (hres : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ I)
    (hsurj : Function.Surjective φ) {N : ℕ} (hpow : ∀ i, φ (x i) ^ N = 0)
    (hdim : Module.finrank k B = N ^ d) (hnil : ∃ r : ℕ, ∀ a ∈ I ^ r, φ a = 0)
    {n : ℕ} (hn : n < N) {f : MvPolynomial (Fin d) k} (hf : f.IsHomogeneous n)
    (he : orderedEval k x f ∈ I ^ (n + 1)) : f = 0 := by
  let L := φ.toLinearMap.comp (orderedEval k x)
  obtain ⟨r, hr⟩ := hnil
  have ha (m : ℕ) {y : A} (hy : y ∈ I ^ m) :
      ∃ g : MvPolynomial (Fin d) k, (∀ a ∈ g.support, m ≤ a.degree) ∧ L g = φ y :=
    exists_orderedEval_of_nilpotent x I φ hx hc hs hres r m hy
      (fun a h ↦ hr _ (Ideal.pow_le_pow_right (Nat.le_add_left r m) h))
  obtain ⟨g, hg, heg⟩ := ha _ he
  refine eq_zero_of_homogeneous_of_box_specialization L ?_ hdim ?_ hf hn hg heg.symm
  · rintro a c ⟨i, hi⟩
    change φ (orderedEval k x (monomial a c)) = 0
    rw [orderedEval_monomial, map_smul, ← AlgHom.coe_toRingHom, map_orderedMonomial,
      orderedMonomial_eq_zero_of_pow_eq_zero _ _ i (hpow i) hi, smul_zero]
  · intro b
    obtain ⟨y, rfl⟩ := hsurj b
    obtain ⟨g, -, hg⟩ := ha 0 (y := y) (by simp [Submodule.pow_zero])
    exact ⟨g, hg⟩

end SectionConjecture.Standard
