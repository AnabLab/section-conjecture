import SectionConjecture.LogBound.Equations.Multiples

/-!
# A single list of polynomial multiples at all the centres

For Lemma 12.2 (`lem:equations`), the list consists of products by
monomials in the original coordinates. Only the computation of the
rank uses monomials in the displacements from a centre. Here the
spans are proved equal without changing the degree cutoff.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.Equations.Jet

noncomputable section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {σ τ : Type} {R : ℕ} {x z : σ → A} {y : τ → A}

/-- A displacement of degree one costs one degree of the cutoff. -/
theorem multiply {u : A} (hu : u ∈ Submodule.span k (rows k R z y)) (i : σ) (a : k) :
    u * (z i - algebraMap k A a) ∈ Submodule.span k (rows k (R + 1) z y) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨m, hm, j, rfl⟩ := hu
    have hm' : (m + Finsupp.single i 1).degree < R + 1 := by
      rw [map_add, Finsupp.degree_single]
      exact Nat.add_lt_add_right hm 1
    rw [mul_sub]
    apply Submodule.sub_mem
    · apply Submodule.subset_span
      refine ⟨_, hm', j, ?_⟩
      rw [monomial_add_single, pow_one, map_mul, aeval_X, mul_right_comm]
    · rw [mul_comm _ (algebraMap k A a), ← Algebra.smul_def]
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨m, Nat.lt_succ_of_lt hm, j, rfl⟩
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ih ih' => rw [add_mul]; exact Submodule.add_mem _ ih ih'
  | smul b _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ b ih

/-- Translate the factors one variable at a time. -/
theorem translate_le (c : σ → k) (hc : ∀ i, x i = z i - algebraMap k A (c i)) :
    Submodule.span k (rows k R x y) ≤ Submodule.span k (rows k R z y) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨m, hm, j, rfl⟩
  induction m using Finsupp.induction₂ generalizing R with
  | zero =>
    apply Submodule.subset_span
    refine ⟨0, hm, j, ?_⟩
    simp
  | add_single i b m _ _ ih =>
    rw [map_add, Finsupp.degree_single] at hm
    clear * - hc ih hm
    induction b generalizing R with
    | zero =>
      rw [Finsupp.single_zero, add_zero]
      exact ih hm
    | succ b hb =>
      cases R with
      | zero => exact (Nat.not_lt_zero _ hm).elim
      | succ R =>
        have hu := hb (R := R) (by omega)
        rw [Finsupp.single_add, ← add_assoc, monomial_add_single, pow_one, map_mul,
          aeval_X, mul_right_comm, hc i]
        exact multiply hu i (c i)

/-- Monomial multiples in the original coordinates have exactly the
same span as monomial multiples in the centred coordinates. -/
theorem translate (c : σ → k) (hc : ∀ i, x i = z i - algebraMap k A (c i)) :
    Submodule.span k (rows k R x y) = Submodule.span k (rows k R z y) := by
  apply le_antisymm (translate_le c hc)
  apply translate_le (-c)
  intro i
  rw [hc, Pi.neg_apply, map_neg, sub_neg_eq_add, sub_add_cancel]

/-- Row indices depend on the cutoff and the number of coordinates
and equations only. -/
abbrev Labels (σ τ : Type) (R : ℕ) := {m : σ →₀ ℕ // m.degree < R} × τ

theorem labels_finite [Finite σ] [Finite τ] (R : ℕ) : Finite (Labels σ τ R) := by
  have : Finite {m : σ →₀ ℕ // m.degree < R} := (Finsupp.finite_of_degree_lt R).to_subtype
  infer_instance

/-- A single list of polynomials, before any point of evaluation. -/
def equations (R : ℕ) (g : τ → MvPolynomial σ k) (j : Labels σ τ R) :
    MvPolynomial σ k := monomial j.1.val 1 * g j.2

/-- Every multiple still vanishes at every solution. -/
theorem equations_vanish (g : τ → MvPolynomial σ k) (hg : ∀ i, aeval x (g i) = 0)
    (j : Labels σ τ R) : aeval x (equations R g j) = 0 := by
  rw [equations, map_mul, hg, mul_zero]

/-- Evaluating the fixed list gives precisely the rows used for rank. -/
theorem equations_rows (R : ℕ) (g : τ → MvPolynomial σ k) (z : σ → A) :
    Set.range (aeval z ∘ equations R g) = rows k R z (aeval z ∘ g) := by
  ext u
  constructor
  · rintro ⟨⟨⟨m, hm⟩, j⟩, rfl⟩
    exact ⟨m, hm, j, (map_mul _ _ _).symm⟩
  · rintro ⟨m, hm, j, rfl⟩
    exact ⟨(⟨m, hm⟩, j), map_mul _ _ _⟩

end
end SectionConjecture.LogBound.Equations.Jet
