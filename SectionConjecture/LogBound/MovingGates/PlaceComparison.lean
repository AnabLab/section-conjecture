import SectionConjecture.LogBound.MovingGates.SelectedParameter

/-!
# Comparing the embeddings contracting the time parameter

Trperiod 766–777 and Proof-ArcField §2. For two integers x,y
clear the quotient x/y by the ideal complementary to (x,y)
in (y). If x is smaller than y at the chosen place, the same
strict inequality holds at every compatible place.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Digit

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds NumberField

variable {F : Type} [Field F] [NumberField F] (φ : F →+* qbar)
  {v o : Emb qbar}

omit [NumberField F] in
private theorem abs_mul (v : Emb qbar) (a b : 𝓞 F) :
    v.abv (φ (↑(a * b : 𝓞 F) : F)) = v.abv (φ a) * v.abv (φ b) := by
  rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, map_mul]

theorem compare_strict (hv : v.base ≠ none) (ho : o.base ≠ none)
    (hc : ∀ z : 𝓞 F, v.abv (φ z) < 1 → o.abv (φ z) < 1)
    {x y : 𝓞 F} (h : v.abv (φ x) < v.abv (φ y)) :
    o.abv (φ x) < o.abv (φ y) := by
  have hy : y ≠ 0 := by
    intro hz
    rw [hz] at h
    simp at h
    exact (v.abv.nonneg _).not_gt h
  have hy' : 0 < o.abv (φ y) :=
    o.abv.pos ((map_ne_zero_iff φ φ.injective).mpr (mt RingOfIntegers.coe_eq_zero_iff.mp hy))
  let X := Ideal.span {x}
  let Y := Ideal.span {y}
  obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.mpr (show Y ≤ X ⊔ Y from le_sup_right)
  have hprod : X * Q ⊔ Y * Q = Y := by rw [← Ideal.sup_mul, ← hQ]
  have hd (s : 𝓞 F) (hs : s ∈ Q) :
      ∃ z : 𝓞 F, o.abv (φ z) < 1 ∧ x * s = y * z := by
    have hx : X * Q ≤ Y := hprod ▸ le_sup_left
    obtain ⟨z, he⟩ := Ideal.mem_span_singleton.mp (Ideal.span_singleton_mul_le_iff.mp hx s hs)
    refine ⟨z, hc z ?_, he⟩
    have hm : v.abv (φ s) ≤ 1 :=
      (Emb.isIntegral_iff _).mp (s.isIntegral_coe.map φ.toIntAlgHom) v hv
    have he' := (mul_le_of_le_one_right (v.abv.nonneg (φ x)) hm).trans_lt h
    rw [← abs_mul, he, abs_mul] at he'
    exact lt_of_mul_lt_mul_left (he'.trans_eq (mul_one _).symm) (v.abv.nonneg _)
  by_contra! hle
  let M := selected φ ho
  have hsmall : Y ≤ Y * M := by
    calc
      Y = X * Q ⊔ Y * Q := hprod.symm
      _ ≤ Y * M := by
        refine sup_le (Ideal.span_singleton_mul_le_span_singleton_mul.mpr hd) ?_
        refine (Ideal.span_singleton_mul_right_mono hy).mpr ?_
        intro s hs
        obtain ⟨z, hz, he⟩ := hd s hs
        change o.abv (φ s) < 1
        apply lt_of_mul_lt_mul_left _ hy'.le
        calc
          _ ≤ o.abv (φ x) * o.abv (φ s) :=
            mul_le_mul_of_nonneg_right hle (o.abv.nonneg _)
          _ = o.abv (φ y) * o.abv (φ z) := by rw [← abs_mul, he, abs_mul]
          _ < _ := mul_lt_mul_of_pos_left hz hy'
  have htop : (1 : Ideal (𝓞 F)) ≤ M :=
    (Ideal.span_singleton_mul_right_mono hy).mp (by rw [mul_one]; exact hsmall)
  have : o.abv (φ ((1 : 𝓞 F) : F)) < 1 := htop (by simp)
  simp at this

end
end SectionConjecture.LogBound.MovingGates.Radial.Digit
