import SectionConjecture.PartI.AbelKummer

/-!
# Abel values and divisor classes

For Lemma 9.3 (`lem:fibre`), applying the class map to a sum of Abel
values gives the corresponding line bundle up to the degree times
a fixed class. This term vanishes for a degree-zero divisor.
-/

namespace SectionConjecture.AbelKummer

variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k]
  {A H : Type} [AddCommGroup A] [AddCommGroup H]

/-- Comparison with an injective map to the Picard group yields the
two divisor-class assertions used in the reciprocity calculation. -/
theorem abelSum_classes (hL : TauCeti.IsFunctionField k L)
    (α : TauCeti.Place k L → A) (j : A →+ H) (hj : Function.Injective j)
    (φ : TauCeti.Divisor k L →+ H) (u : H)
    (hval : ∀ R, j (α R) = φ (Finsupp.single R 1) - u)
    (hker : ∀ D, φ D = 0 → ∃ f : Lˣ, TauCeti.Divisor.principal hL f = D)
    (hsurj : ∀ a : A, ∃ D, TauCeti.Divisor.degree D = 0 ∧ φ D = j a) :
    (∀ D : TauCeti.Divisor k L, TauCeti.Divisor.degree D = 0 → abelSum α D = 0 →
      ∃ f : Lˣ, TauCeti.Divisor.principal hL f = D) ∧
    ∀ a : A, ∃ D : TauCeti.Divisor k L, TauCeti.Divisor.degree D = 0 ∧ abelSum α D = a := by
  have he (D : TauCeti.Divisor k L) :
      j (abelSum α D) = φ D - TauCeti.Divisor.degree D • u := by
    induction D using Finsupp.induction_linear with
    | zero => simp
    | add D E h h' =>
      rw [map_add, map_add, h, h', map_add, TauCeti.Divisor.degree_add, add_smul]
      abel
    | single R n =>
      have hR := R.degree_eq_one_of_isAlgClosed_of_isFunctionField hL
      rw [abelSum_single, map_zsmul, hval, smul_sub, ← map_zsmul,
        TauCeti.Divisor.degree_single, hR, Nat.cast_one, mul_one,
        Finsupp.smul_single, smul_eq_mul, mul_one]
  have h0 (D : TauCeti.Divisor k L) (hd : TauCeti.Divisor.degree D = 0) :
      j (abelSum α D) = φ D := by rw [he, hd, zero_smul, sub_zero]
  constructor
  · intro D hd hz
    exact hker D (by rw [← h0 D hd, hz, map_zero])
  · intro a
    obtain ⟨D, hd, ha⟩ := hsurj a
    exact ⟨D, hd, hj ((h0 D hd).trans ha)⟩

end SectionConjecture.AbelKummer
