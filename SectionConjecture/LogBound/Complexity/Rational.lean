import SectionConjecture.LogBound.Complexity.Rows

/-!
# Rational target equations for Lemma 12.2

The coefficient field k is algebraic over ℚ. The transcendence
degree bound therefore already holds over ℚ. The diagonal minor
can be obtained over ℚ and then transported to k, even though the
relations may depend on the multiple in (12.1). This separates
their field of definition from the choice of that multiple.
-/

open MvPolynomial

namespace SectionConjecture.LogBound.Complexity

open Equations Division.Clearing

noncomputable section

variable {k : Type} [Field k] [CharZero k] {σ τ : Type}

/-- Find diagonal equations over ℚ. Their base change has the
required minor at the original tuple. -/
theorem rational [Algebra.IsAlgebraic ℚ k] {L : Type} [Field L] [CharZero L] [Algebra k L]
    [Finite σ] (w : σ → L) {D : IntermediateField k L} {h : ℕ}
    (hw : ∀ i, w i ∈ D) (hd : Algebra.trdeg k D < (h : Cardinal)) :
    ∃ E : Relations.System ℚ σ h, (E.baseChange (algebraMap ℚ k)).At w := by
  have ht : Algebra.trdeg ℚ (D.restrictScalars ℚ) < (h : Cardinal) := by
    change Algebra.trdeg ℚ D < _
    rw [← trdeg_add_eq ℚ k, trdeg_eq_zero (R := ℚ), zero_add]
    exact hd
  obtain ⟨E, he⟩ := Relations.exists_system (D := D.restrictScalars ℚ) w hw ht
  refine ⟨E, ?_, ?_⟩
  · intro j
    exact (aeval_map_algebraMap k w (E.poly j)).trans (he.vanish j)
  · intro j
    change aeval w (pderiv j.val (MvPolynomial.map (algebraMap ℚ k) (E.poly j))) ≠ 0
    rw [pderiv_map, aeval_map_algebraMap]
    exact he.pivot j

/-- Homogenize before extending coefficients. This applies over
all k-algebras, which need not have been given a ℚ-algebra structure. -/
def rationalForms {g : τ → MvPolynomial σ ℚ} (H : Forms g) (k : Type) [Field k] [CharZero k] :
    Forms (fun j => MvPolynomial.map (algebraMap ℚ k) (g j)) where
  power := H.power
  num j := MvPolynomial.map (algebraMap ℚ k) (H.num j)
  spec j := by
    intro A _ _ b x
    let : Algebra ℚ A := ((algebraMap k A).comp (algebraMap ℚ k)).toAlgebra
    have : IsScalarTower ℚ k A := IsScalarTower.of_algebraMap_eq' rfl
    rw [aeval_map_algebraMap, aeval_map_algebraMap]
    exact H.spec j b x

omit [CharZero k] in
/-- Extending the coefficient field changes neither count. -/
theorem Built.map {L : Type} [Field L] {S : Set L} {w : σ → ℕ} {f : MvPolynomial σ L}
    {a b : ℕ} (h : Built S w f a b) (e : L →+* k) :
    Built (e '' S) w (MvPolynomial.map e f) a b := by
  induction h with
  | const hx => rw [map_C]; exact Built.const (Set.mem_image_of_mem e hx)
  | var j => rw [map_X]; exact Built.var j
  | add _ _ hp hq => rw [map_add]; exact hp.add hq
  | mul _ _ hp hq => rw [map_mul]; exact hp.mul hq
  | increase _ ha hb ih => exact ih.increase ha hb

end
end SectionConjecture.LogBound.Complexity
