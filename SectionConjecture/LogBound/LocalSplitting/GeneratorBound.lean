import SectionConjecture.LogBound.LocalSplitting.ConjugatePrice

/-!
# Uniform slopes for an additional list of ordinary functions

Trperiod 982–1013. Include the pullbacks of the ordinary generators
in a second control. Its slope bound can be chosen before the ground
embedding, the Taylor lift and the time scale.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence Arith

/-- One depth works for every control with slope at most `K`. -/
theorem chartDepth_mono (Z : Type) [Fintype Z] {C K : ℝ} (h : C ≤ K) (r : ℝ) :
    chartDepth Z C r ≤ chartDepth Z K r :=
  add_le_add_left (add_le_add_left h _) _

namespace Receiver.Lift

variable {k I R Z A L : Type} [Field k] [CommRing R] [Algebra (MvPolynomial I k) R]
  [Algebra.Etale (MvPolynomial I k) R] [Fintype Z] [Finite A] [Finite L]

/-- Bound the slopes on a fixed finite list at all conjugates of all
the given centres. The same control works at every embedding. -/
theorem generator_bound_conjugate (q : A → R →+* qbar) (η : I → Option Z) (a : L → R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (τ : qbar →+* qbar) (i : A) (l : Lift k (τ.comp (q i)) η),
      ∃ D : Control l.map a, ∀ o : Emb qbar, D.slope o ≤ K := by
  let _ := Fintype.ofFinite L
  let f (i : A) := (exists_lift (k := k) (q i) η).some
  let D (i : A) := ((f i).onChart.control a).some
  choose b hb using fun i => (D i).slope.light.bounded
  obtain ⟨d, hd⟩ := (Set.finite_range b).bddAbove
  refine ⟨max 0 d, le_max_left .., fun τ i l => ?_⟩
  obtain ⟨D', hD⟩ := (D i).conjugate τ ((f i).map_conjugate τ l)
  refine ⟨D', fun o => ?_⟩
  rw [hD]
  exact (le_abs_self _).trans ((hb i (o.comap τ)).trans
    ((hd (Set.mem_range_self i)).trans (le_max_right ..)))

/-- Choose the bound using only the ordinary chart, the finite fibre
and the requested functions. The embedding of the ground field may
vary with the marked packet. -/
theorem generator_bound [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (q : A → R →+* k) (η : I → Option Z) (a : L → R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (χ : k →+* qbar) (i : A) (l : Lift k (χ.comp (q i)) η),
      ∃ D : Control l.map a, ∀ o : Emb qbar, D.slope o ≤ K := by
  let φ := (IsAlgClosed.lift (R := ℚ) (S := k) (M := qbar)).toRingHom
  obtain ⟨K, hK, h⟩ := generator_bound_conjugate (k := k) (fun i => φ.comp (q i)) η a
  refine ⟨K, hK, fun χ => ?_⟩
  obtain ⟨τ, hτ⟩ := Emb.exists_comp_eq φ χ
  rw [← hτ]
  exact h τ

end Receiver.Lift
end SectionConjecture.LogBound.LocalSplitting
