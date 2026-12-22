import SectionConjecture.LogBound.Kummer.GaloisAlgebra

/-!
# The fixed integral projection of Proposition 11.1 (`prop:kummer2`)

Choose the trace-dual basis in the fixed rational Galois algebra.
Clear the denominators on both sides once, and clear the intersection
of the endomorphism span with the integral lattice once. None of these
choices involves the smaller Galois image or a torsion level.
-/

open Module

namespace SectionConjecture.LogBound.Kummer.Two

noncomputable section

variable {V G ι : Type} [AddCommGroup V] [Module ℤ_[2] V] [Group G]
  [Module.Free ℤ_[2] V] [Module.Finite ℤ_[2] V]

/-- The operator on integral matrices with all denominators cleared. -/
def weighted [Fintype ι] (u v : ι → Module.End ℤ_[2] V) (d : ℕ)
    (X : Module.End ℤ_[2] V) :=
  (2 ^ d : ℕ) • ∑ i, u i * X * v i

/-- The exponent c controls the loss of primitivity. Only the right
factors must belong to the integral span of the principal image. -/
def IntegralAverage (σ : G →* Module.End ℤ_[2] V)
    (E : Set (Module.End ℤ_[2] V)) (c : ℕ) : Prop :=
  ∃ n d : ℕ, ∃ u v : Fin n → Module.End ℤ_[2] V,
    (∀ i, v i ∈ Submodule.span ℤ_[2] (principal σ : Set _)) ∧
    ∀ X, weighted u v d X ∈ Submodule.span ℤ_[2] E ∧
      LinearMap.trace ℤ_[2] V (weighted u v d X) =
        (2 ^ c : ℕ) • LinearMap.trace ℤ_[2] V X

variable {σ : G →* Module.End ℤ_[2] V} {E : Set (Module.End ℤ_[2] V)}

omit [Module.Free ℤ_[2] V] [Module.Finite ℤ_[2] V] in
lemma clear_factors [Finite ι] (z : ι → GaloisAlgebra σ) :
    ∃ c : ℕ, ∃ u : ι → Module.End ℤ_[2] V,
      (∀ i, u i ∈ Submodule.span ℤ_[2] (principal σ : Set _)) ∧
      ∀ i, extend V (u i) = (2 ^ c : ℕ) • (z i).val := by
  have h (i : ι) : (z i).val ∈ Submodule.span ℚ_[2]
      ((extend V).toLinearMap '' (principal σ : Set _)) := by
    rw [show (⇑(extend V).toLinearMap) = extend V from rfl, ← galoisAlgebra_span]
    exact (z i).property
  obtain ⟨c, hc⟩ := clear_list _ h
  unfold Clears at hc
  choose u hu he using hc
  exact ⟨c, u, hu, he⟩

theorem RationalControl.integralAverage (h : RationalControl σ E) :
    ∃ c, IntegralAverage σ E c := by
  let A := GaloisAlgebra σ
  have : IsSemisimpleRing A := semisimple_of_action A h.semisimple
  have : Module.Free ℚ_[2] (GaloisAlgebra σ) := Module.Free.of_divisionRing ℚ_[2] (GaloisAlgebra σ)
  let b := Module.finBasis ℚ_[2] (GaloisAlgebra σ)
  obtain ⟨s, u, _, hu⟩ := clear_factors (σ := σ) b
  obtain ⟨t, v, hv, hv'⟩ := clear_factors (σ := σ) (Regular.partner ℚ_[2] b)
  obtain ⟨d, hd⟩ := clear_lattice
    (f := (extend V).toLinearMap) (extend_injective V) E
  refine ⟨d + (s + t), _, d, u, v, hv, fun X => ?_⟩
  let Y := ∑ i, u i * X * v i
  have hy : extend V Y = (2 ^ (s+t) : ℕ) •
      Regular.average (K := ℚ_[2]) (A := ↥(GaloisAlgebra σ)) b (GaloisAlgebra σ).val (extend V X) := by
    unfold Y Regular.average
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, hu, hv', smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, ← mul_smul, ← pow_add]
    rfl
  constructor
  · apply hd Y
    change extend V Y ∈ Submodule.span ℚ_[2] ((extend V) '' E)
    apply h.commutant
    intro a ha
    have ha' : extend V a ∈ A := Algebra.subset_adjoin ⟨a, ha, rfl⟩
    rw [hy, mul_smul_comm, smul_mul_assoc]
    exact congrArg ((2 ^ (s+t) : ℕ) • ·) (Regular.commute b (GaloisAlgebra σ).val (extend V X)
      (⟨extend V a, ha'⟩ : GaloisAlgebra σ))
  · have htr : LinearMap.trace ℤ_[2] V Y =
        (2 ^ (s+t) : ℕ) • LinearMap.trace ℤ_[2] V X := by
      apply IsFractionRing.injective ℤ_[2] ℚ_[2]
      rw [← extend_trace, hy, map_nsmul, Regular.trace_average, extend_trace, map_nsmul]
    change LinearMap.trace ℤ_[2] V ((2 ^ d : ℕ) • Y) = _
    rw [map_nsmul, htr, ← mul_smul, ← pow_add]

end
end SectionConjecture.LogBound.Kummer.Two
