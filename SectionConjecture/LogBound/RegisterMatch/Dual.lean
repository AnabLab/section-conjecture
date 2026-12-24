import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# All raw characters occur by restriction

Section 18 and Lemma 20.2. The scalar frames can have extra
coordinates. Restrict characters to the actual register without
choosing a complementary submodule.
-/

namespace SectionConjecture.LogBound.RegisterMatch

noncomputable section

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- Pull complex characters back along a homomorphism of finite groups. -/
def pull (f : A →+ B) : AddChar B ℂ →+ AddChar A ℂ :=
  AddMonoidHom.mk' (fun z => z.compAddMonoidHom f) fun _ _ => rfl

/-- Surjectivity of the pullback follows by dualizing its cokernel.
This also covers the zero register. -/
theorem full [Finite A] [Finite B] (f : A →+ B) (hf : Function.Injective f) :
    Function.Surjective (pull f) := by
  intro φ
  let S := (pull f).range
  let p := QuotientAddGroup.mk' S
  change φ ∈ S
  rw [← QuotientAddGroup.eq_zero_iff, ← AddChar.forall_apply_eq_zero]
  intro ζ
  obtain ⟨x, hx⟩ := AddChar.doubleDualEmb_bijective.surjective (ζ.compAddMonoidHom p)
  have he (χ : AddChar A ℂ) : χ x = ζ (p χ) :=
    DFunLike.congr_fun hx χ
  have hz : f x = 0 := by
    apply AddChar.forall_apply_eq_zero.mp
    intro ψ
    have hk : p (pull f ψ) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨ψ, rfl⟩
    exact (he (pull f ψ)).trans (by rw [hk, AddChar.map_zero_eq_one])
  have h0 := hf (hz.trans (map_zero f).symm)
  exact (he φ).symm.trans (by rw [h0, AddChar.map_zero_eq_one])

/-- Pair the moving and scalar characters on their corresponding
coordinates, without identifying the two groups. -/
def productChar (a : AddChar A ℂ) (b : AddChar B ℂ) : AddChar (A × B) ℂ :=
  a.compAddMonoidHom (AddMonoidHom.fst _ _) + b.compAddMonoidHom (AddMonoidHom.snd _ _)

/-- All product characters have such a decomposition. -/
theorem separate (z : AddChar (A × B) ℂ) :
    ∃ a b, productChar a b = z := by
  refine ⟨z.compAddMonoidHom (AddMonoidHom.inl _ _),
    z.compAddMonoidHom (AddMonoidHom.inr _ _), ?_⟩
  refine AddChar.ext _ _ ?_
  intro x
  change z (x.1, 0) * z (0, x.2) = z x
  rw [← AddChar.map_add_eq_mul]
  simp

end
end SectionConjecture.LogBound.RegisterMatch
