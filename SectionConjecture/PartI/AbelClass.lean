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

private theorem map_abelSum_eq_sub_degree (hL : TauCeti.IsFunctionField k L)
    (α : TauCeti.Place k L → A) (j : A →+ H) (φ : TauCeti.Divisor k L →+ H) (u : H)
    (hval : ∀ R, j (α R) = φ (Finsupp.single R 1) - u) (D : TauCeti.Divisor k L) :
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

/-- A map from Abel sums to divisor classes can factor through a quotient with bounded
kernel. Once all classes in the target lift, division by a kernel exponent gives a lift
with any prescribed Abel sum. This is the pointwise isogeny argument in Jacobi inversion. -/
theorem abelSum_classes_of_bounded_ker {B : Type} [AddCommGroup B]
    (hL : TauCeti.IsFunctionField k L) (α : TauCeti.Place k L → A)
    (f : A →+ B) (j : B →+ H) (hj : Function.Injective j)
    (φ : TauCeti.Divisor k L →+ H) (u : H)
    (hval : ∀ R, j (f (α R)) = φ (Finsupp.single R 1) - u)
    (hker : ∀ D, φ D = 0 → ∃ z : Lˣ, TauCeti.Divisor.principal hL z = D)
    (hsurj : ∀ b : B, ∃ D, TauCeti.Divisor.degree D = 0 ∧ φ D = j b)
    (hbound : Function.Surjective f → ∃ n : ℕ, Function.Surjective (fun a : A ↦ n • a) ∧
      ∀ a, f a = 0 → n • a = 0) :
    (∀ D : TauCeti.Divisor k L, TauCeti.Divisor.degree D = 0 → abelSum α D = 0 →
      ∃ z : Lˣ, TauCeti.Divisor.principal hL z = D) ∧
    ∀ a : A, ∃ D : TauCeti.Divisor k L, TauCeti.Divisor.degree D = 0 ∧ abelSum α D = a := by
  have h0 (D : TauCeti.Divisor k L) (hd : TauCeti.Divisor.degree D = 0) :
      j (f (abelSum α D)) = φ D := by
    exact (map_abelSum_eq_sub_degree hL α (j.comp f) φ u hval D).trans
      (by rw [hd, zero_smul, sub_zero])
  have hlift (b : B) : ∃ D, TauCeti.Divisor.degree D = 0 ∧ f (abelSum α D) = b := by
    obtain ⟨D, hd, he⟩ := hsurj b
    exact ⟨D, hd, hj ((h0 D hd).trans he)⟩
  constructor
  · intro D hd hz
    exact hker D (by rw [← h0 D hd, hz, map_zero, map_zero])
  intro a
  obtain ⟨n, hdiv, hn⟩ := hbound fun b ↦ by
    obtain ⟨D, _, hb⟩ := hlift b
    exact ⟨abelSum α D, hb⟩
  obtain ⟨b, hb⟩ := hdiv a
  obtain ⟨D, hd, hD⟩ := hlift (f b)
  have he := hn (abelSum α D - b) (by rw [map_sub, hD, sub_self])
  rw [nsmul_sub, sub_eq_zero] at he
  refine ⟨(n : ℤ) • D, ?_, ?_⟩
  · rw [TauCeti.Divisor.degree_zsmul, hd, mul_zero]
  · rw [map_zsmul, natCast_zsmul, he]
    exact hb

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
  exact abelSum_classes_of_bounded_ker hL α (AddMonoidHom.id A) j hj φ u hval hker hsurj
    fun _ ↦ ⟨1, fun a ↦ ⟨a, one_smul _ a⟩, fun a ha ↦ (one_smul _ a).trans ha⟩

end SectionConjecture.AbelKummer
