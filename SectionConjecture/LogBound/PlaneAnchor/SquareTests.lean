import SectionConjecture.LogBound.PlaneAnchor.ColumnSquare

/-! # Using the plane determinant at the central and smooth fibres

To show the determinant is a unit on the face, only the coefficients of
the projective columns have to be detected. The exact and residue columns
are already independent. At a smooth mark this same determinant supplies
the functionals for the plane cohomology test.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open MvPolynomial PlaneAnchor.Adjoint

private abbrev Poly := MvPolynomial (Fin 2) ℂ

variable {d N : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {F : Poly} {ρ : Poly →ₗ[ℂ] Poly} {A : n → Poly}
    (h : Reduces F d ρ) (hd : 2 ≤ d) (hn : 0 < N) (hf : F.totalDegree = d)
    (ha : ∀ i, (A i).totalDegree ≤ N + d - 2)
    (e : ColumnIndex d N n ≃ Terms d (N + d - 2))

include h hd hn hf ha

/-- A central-fibre criterion. It suffices to detect the projective
coefficients in relations modulo the plane equation. -/
theorem Reduces.det_of_face
    (hd' : (atInfinity (homogeneousComponent d F)).natDegree = d)
    (hu : IsUnit (AdjoinRoot.mk (atInfinity (homogeneousComponent d F))
      (Polynomial.derivative (atInfinity (homogeneousComponent d F)))))
    (detect : ∀ (a : AuxIndex d N → ℂ) (b : n → ℂ),
      F ∣ (∑ i, a i • auxColumn F d N i) + ∑ j, b j • A j → ∀ j, b j = 0) :
    IsUnit (planeMatrix F ρ A e).det := by
  rw [h.det_iff hd hn hf ha e]
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  have hz : ∀ j, c (.inr j) = 0 := by
    refine detect (fun i => c (.inl i)) (fun j => c (.inr j)) ?_
    rw [← h.ker, map_add, map_sum, map_sum]
    simp only [map_smul]
    exact hc
  simp only [hz, zero_smul, Finset.sum_const_zero, add_zero] at hc
  rintro (i | j)
  · exact Fintype.linearIndependent_iff.mp (h.aux_independent hf hd hd' hu N)
      (fun k => c (.inl k)) hc i
  · exact hz j

/-- On the determinant open, recover the rows for the unreduced
monomial test by restricting the left inverse to projective indices. -/
theorem Reduces.functionals_of_det (det : IsUnit (planeMatrix F ρ A e).det) :
    ∃ M : n → Poly →ₗ[ℂ] ℂ, (∀ i j, M i (A j) = if j = i then 1 else 0) ∧
      (∀ i (s : Fin 2 →₀ ℕ), s.degree ≤ N - 2 → M i (F * monomial s 1) = 0) ∧
      ∀ i (s : Fin 2 →₀ ℕ), s.degree ≤ N →
        M i (tangentNumerator F (monomial s 1)) = 0 := by
  have hi := (h.det_iff hd hn hf ha e).mp det
  let B := reducedColumn F ρ A d N
  obtain ⟨g, hg⟩ := (Fintype.linearCombination ℂ B).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi.fintypeLinearCombination_injective)
  have read (j : ColumnIndex d N n) : g (B j) = Pi.single j 1 := by
    simpa using LinearMap.congr_fun hg (Pi.single j 1)
  refine h.functionals A (fun i => (LinearMap.proj (.inr i)).comp g) ?_ ?_
  · intro i j
    change (g (B (.inr j))) (.inr i) = _
    rw [read]
    simp [Pi.single_apply, eq_comm]
  · intro i s
    change (g (B (.inl (.inl s)))) (.inr i) = 0
    rw [read]
    simp

end SectionConjecture.LogBound.PlaneTest
