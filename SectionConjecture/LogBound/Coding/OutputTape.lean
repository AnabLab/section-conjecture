import SectionConjecture.LogBound.Coding.OutputJets

/-!
# Project the finite encoding to the physical output tape

Pocode 148–193 and Proof-Bands §3. The encoder also has a dummy
selector and a second copy of the point indices. Set them all to
one, collecting coefficients of equal monomials. The ramp degree
is preserved, so the cutoff of each pulse stays unchanged.
-/

namespace SectionConjecture.LogBound.Coding.OutputJets

noncomputable section

open MvPolynomial Finset Equations.Jet JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable (V : FI)

/-- The physical slots in the encoder. -/
def slot : output V → ThetaLimit (arity V)
  | .inl i => .x (.inl (Fintype.equivFin (withBasis V).α i))
  | .inr j => ![.t, .b, .u, .c, .w, .j] j

variable {V} {A : Type} [CommRing A]

/-- The unused letters have value one. -/
def extend (x : output V → A) : ThetaLimit (arity V) → A
  | .x (.inl i) => x (.inl ((Fintype.equivFin (withBasis V).α).symm i))
  | .x (.inr _) => 1
  | .t => x (.inr 0)
  | .b => x (.inr 1)
  | .u => x (.inr 2)
  | .c => x (.inr 3)
  | .w => x (.inr 4)
  | .j => x (.inr 5)
  | .v => 1

/-- Physical slots retain their original values. -/
theorem extend_slot (x : output V → A) (i : output V) : extend x (slot V i) = x i := by
  rcases i with i | j
  · simp [extend, slot]
  · fin_cases j <;> rfl

/-- Different physical slots give distinct encoder letters. -/
theorem slot_injective : Function.Injective (slot V) := by
  intro i j h
  have e := congrArg (extend (X : output V → MvPolynomial (output V) ℤ)) h
  rw [extend_slot, extend_slot] at e
  exact X_injective e

private theorem unused (x : output V → A) {idx : ThetaLimit (arity V)}
    (h : idx ∉ Set.range (slot V)) : extend x idx = 1 := by
  cases idx with
  | x k =>
    cases k with
    | inl i =>
      exact (h ⟨.inl ((Fintype.equivFin (withBasis V).α).symm i), by simp [slot]⟩).elim
    | inr => rfl
  | t => exact (h ⟨.inr 0, rfl⟩).elim
  | b => exact (h ⟨.inr 1, rfl⟩).elim
  | u => exact (h ⟨.inr 2, rfl⟩).elim
  | c => exact (h ⟨.inr 3, rfl⟩).elim
  | w => exact (h ⟨.inr 4, rfl⟩).elim
  | j => exact (h ⟨.inr 5, rfl⟩).elim
  | v => rfl

/-- Restriction of the exponent to the output tape. -/
def restrict (V : FI) (m : Exponent (arity V)) : output V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (m ∘ slot V)

/-- The projected exponent of each physical letter is unchanged. -/
theorem restrict_apply (m : Exponent (arity V)) (i : output V) :
    restrict V m i = m (slot V i) := rfl

/-- Evaluate each letter after removing the unused slots. -/
theorem restrict_eval (m : Exponent (arity V)) (x : output V → A) :
    monoEval (restrict V m) x = monoEval m (extend x) := by
  classical
  rw [monoEval_prod, monoEval_prod]
  let f := fun idx => extend x idx ^ m idx
  have he : ∏ idx ∈ univ.image (slot V), f idx = ∏ idx, f idx := by
    refine prod_subset (subset_univ _) fun idx _ hj => ?_
    have h : idx ∉ Set.range (slot V) := fun ⟨i, hi⟩ => hj (mem_image.mpr ⟨i, mem_univ _, hi⟩)
    simp [f, unused x h]
  change _ = ∏ idx, f idx
  rw [← he, prod_image slot_injective.injOn]
  simp only [f, extend_slot, restrict_apply]

end
end SectionConjecture.LogBound.Coding.OutputJets

namespace SectionConjecture.LogBound.Coding.OutputJets

noncomputable section

open MvPolynomial Finset Equations.Jet JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters PolyAction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {V : FI} {A : Type} [CommRing A] [Algebra ℚ A]
  (u : IntegerEncodingPolynomial (arity V))

/-- Collect monomials of equal physical exponents. -/
def tape (V : FI) (u : IntegerEncodingPolynomial (arity V)) : MvPolynomial (output V) ℤ :=
  AddMonoidAlgebra.mapDomain (restrict V) u

/-- Cancellation can only remove exponents. -/
theorem tape_support {a : output V →₀ ℕ} (ha : a ∈ (tape V u).support) :
    ∃ m ∈ u.support, restrict V m = a := by
  classical
  exact mem_image.mp
    (Finsupp.mapDomain_support (f := restrict V) (s := AddMonoidAlgebra.coeff u) ha)

private theorem tape_sum :
    tape V u = ∑ m ∈ u.support, monomial (restrict V m) (AddMonoidAlgebra.coeff u m) := by
  ext a
  change Finsupp.mapDomain (restrict V) (AddMonoidAlgebra.coeff u) a =
    AddMonoidAlgebra.coeff (∑ m ∈ u.support, monomial (restrict V m)
      (AddMonoidAlgebra.coeff u m)) a
  classical
  rw [Finsupp.mapDomain_apply, coeff_sum]
  unfold Finsupp.sum
  exact sum_congr rfl fun m _ => by simp only [coeff_monomial, Finsupp.single_apply]

/-- The integer price does not increase. -/
theorem tape_bound : ‖tape V u‖ ≤ ‖u‖ := by
  rw [tape_sum]
  refine (norm_sum_le ..).trans ?_
  simp only [norm_monomial]
  rw [norm_eq_sum u]

/-- The truncated sum used on the physical coordinates. -/
def finiteValue (x : output V → A) (r K : ℕ) (w : MvPolynomial (output V) ℤ) :=
  ∑ a ∈ w.support, (AddMonoidAlgebra.coeff w a : A) *
    ∑ d ∈ Icc 1 (K / a (.inr 2)), ((d : ℚ) ^ r)⁻¹ • monoEval a x ^ d

/-- Truncating at K in ramp degree commutes with collecting the tape. -/
theorem response_tape (x : output V → A) (r K : ℕ) :
    finiteValue x r K (tape V u) = response (extend x) r K u := by
  let f (a : output V →₀ ℕ) (z : ℤ) : A := z *
    ∑ d ∈ Icc 1 (K / a (.inr 2)), ((d : ℚ) ^ r)⁻¹ • monoEval a x ^ d
  change (Finsupp.mapDomain (restrict V) (AddMonoidAlgebra.coeff u)).sum f = _
  rw [Finsupp.sum_mapDomain_index (by simp [f]) (by simp [f, add_mul])]
  unfold Finsupp.sum response
  refine sum_congr rfl fun m _ => ?_
  simp only [f, restrict_eval, pulses, bounce]
  rfl

/-- The displaced physical letters are exactly those used to
test the finite encoding identity. -/
theorem response_jet (d : ℕ) (z : output V → ℂ) (r K : ℕ) :
    finiteValue (Ambient.coord d z) r K (tape V u) = response (letter d z) r K u := by
  rw [response_tape]
  have he : extend (Ambient.coord d z) = letter d z := by
    funext i
    cases i with
    | x j => cases j <;> rfl
    | _ => rfl
  rw [he]

end
end SectionConjecture.LogBound.Coding.OutputJets
