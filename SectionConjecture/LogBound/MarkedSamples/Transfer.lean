import SectionConjecture.LogBound.MarkedSamples.Tuple

/-!
# Height transfer from a closed sample to the arithmetic tuple

Section 11, (11.1). This form permits dropping the appended constant
coordinates and making an arbitrary subpower allowance.
-/

open OAI.NumberTheory.Transcendence.Arith (affineHeight affineHeight_comp_le affineHeight_nonneg)
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.Approximation.Centres

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {x : ι → ℂ_[p]} (s : Centres x)
  {E : Type} [Field E] [Algebra E ℂ_[p]]

private def integerMap {R L : Type} [CommRing R] [Field L] [Algebra ℤ L] (f : R →+* L) :
    R →ₐ[ℤ] L :=
  ⟨f, fun n => DFunLike.congr_fun
    (Subsingleton.elim (f.comp (algebraMap ℤ R)) (algebraMap ℤ L)) n⟩

theorem transfer {κ : Type} [Fintype κ] (n : ℕ) (T : Subalgebra E ℂ_[p])
    (a : Fin s.m → T) (w : ι → T)
    (ha : T.val ∘ a = s.base) (hw : T.val ∘ w = s.point n) (f : κ → ι)
    {C : ℝ} (hs : Branches.cost (Fin s.m) ι (((p ^ s.b : ℕ) : ℚ)⁻¹) * s.family.H n ≤ C) :
    ∃ b : T, b ≠ 0 ∧ ∀ t : Sample E T, t.point b ≠ 0 →
      1 + affineHeight (t.point ∘ w ∘ f) ≤ C * (1 + affineHeight (t.point ∘ a)) := by
  let e := integerMap T.val.toRingHom
  have he : Function.Injective e := fun _ _ h => Subtype.ext h
  obtain ⟨b, hb, h⟩ := s.height_at (T := T) e he n a w ha hw
  refine ⟨b, hb, ?_⟩
  intro t hn
  have hh := h (integerMap t.point.toRingHom) hn
  have hc := affineHeight_comp_le (Set.finite_range (t.point ∘ w)) f
  exact (add_le_add_right hc 1).trans (hh.trans
    (mul_le_mul_of_nonneg_right hs (add_nonneg zero_le_one (affineHeight_nonneg _))))

end SectionConjecture.LogBound.Approximation.Centres
