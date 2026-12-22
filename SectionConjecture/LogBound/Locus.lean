import SectionConjecture.LogBound.Centres

/-!
# Centres on the full affine locus

The base may be an infinite algebraic extension of ℚ. We append only the
coefficients of a finite generating set of the defining ideal, and then
use the integer relations and the isolation of the algebraic coordinates.
-/

open Filter Topology MvPolynomial

namespace SectionConjecture.LogBound.Approximation

noncomputable section

variable {k : Type} [Field k] {ι : Type} {L : Type} [Field L] [Algebra k L]

/-- Replace coefficients by new variables indexed by a finite set. -/
def encode (s : Finset k) (P : MvPolynomial ι k) : MvPolynomial (ι ⊕ s) ℤ := by
  classical
  exact ∑ j ∈ P.support, (if h : P.coeff j ∈ s then X (.inr ⟨P.coeff j, h⟩) else 0) *
    rename Sum.inl (monomial j 1)

theorem encode_eval [Algebra ℤ L] (s : Finset k) (P : MvPolynomial ι k) (hs : P.coeffs ⊆ s)
    (x : ι ⊕ s → L) (hx : ∀ a : s, x (.inr a) = algebraMap k L a) :
    aeval x (encode s P) = aeval (x ∘ Sum.inl) P := by
  classical
  unfold encode
  rw [map_sum]
  conv_rhs => rw [P.as_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have h := hs (coeff_mem_coeffs _ (mem_support_iff.mp hj))
  rw [dite_eq_left h, map_mul, aeval_X, hx, aeval_rename, aeval_monomial, map_one, one_mul,
    aeval_monomial]

variable {p : ℕ} [Fact p.Prime] [Algebra k ℂ_[p]] [Fintype ι]

/-- The original tuple and all coefficients selected to fix the locus. -/
def appended (x : ι → ℂ_[p]) (s : Finset k) : ι ⊕ s → ℂ_[p] :=
  Sum.elim x (fun a => algebraMap k ℂ_[p] a)

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- The centres can be taken inside the entire affine locus over the
algebraic base field. The sequence of approximations is chosen once. -/
theorem full_locus (k : Type) [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    [Algebra k ℂ_[p]] (x : ι → ℂ_[p]) :
    ∃ (s : Finset k) (c : Centres (appended x s)),
      ∀ᶠ n in atTop, ∀ P : MvPolynomial ι k, aeval x P = 0 →
        aeval (c.point n ∘ Sum.inl) P = 0 := by
  classical
  let I := RingHom.ker (aeval (R := k) x)
  obtain ⟨t, ht⟩ := Ideal.fg_of_isNoetherianRing I
  change Ideal.span (t : Set (MvPolynomial ι k)) = I at ht
  let s := t.biUnion MvPolynomial.coeffs
  obtain ⟨c⟩ := centres_nonempty (appended x s)
  refine ⟨s, c, ?_⟩
  filter_upwards [c.equations, c.fixes_all] with n he hf
  have hf' (a : s) : c.point n (.inr a) = algebraMap k ℂ_[p] a :=
    hf (.inr a) ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (a : k)).algebraMap)
  have inc : I ≤ RingHom.ker (aeval (R := k) (c.point n ∘ Sum.inl)) := by
    rw [← ht, Ideal.span_le]
    intro P hP
    have hs : P.coeffs ⊆ s := fun _ h => Finset.mem_biUnion.mpr ⟨P, hP, h⟩
    apply RingHom.mem_ker.mpr
    rw [← encode_eval s P hs _ hf']
    refine he (encode s P) ?_
    rw [encode_eval s P hs (appended x s) (fun _ => rfl)]
    change aeval x P = 0
    apply RingHom.mem_ker.mp
    change P ∈ I
    rw [← ht]
    exact Ideal.subset_span hP
  exact fun _ hp => RingHom.mem_ker.mp (inc (RingHom.mem_ker.mpr hp))

end
end SectionConjecture.LogBound.Approximation
