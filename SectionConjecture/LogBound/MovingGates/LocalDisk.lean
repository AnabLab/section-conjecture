import SectionConjecture.LogBound.MovingGates.GroundRule

/-!
# The open unit disk in the closure of the number field

Proof-ArcField §1. For a small fraction x/y, clear the denominator
by an integer congruent to one at the chosen place. Its inverse is
in the closure of the integers by the geometric series. This also
places small limits of fractions in the domain of the digit rule.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Digit

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds NumberField Filter

variable {F : Type} [Field F] [NumberField F] (φ : F →+* qbar)
  {v : Emb qbar}

private theorem local_denominator (hv : v.base ≠ none)
    {x y : 𝓞 F} (hy : y ≠ 0) (h : v.abv (φ x) < v.abv (φ y)) :
    ∃ z u : 𝓞 F, v.abv (φ z) < 1 ∧ x * (1 - z) = y * u := by
  let M := selected φ hv
  let X := Ideal.span {x}
  let Y := Ideal.span {y}
  obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.mpr (show Y ≤ X ⊔ Y from le_sup_right)
  have hprod : X * Q ⊔ Y * Q = Y := by rw [← Ideal.sup_mul, ← hQ]
  have hx : X * Q ≤ Y := hprod ▸ le_sup_left
  have hm : X * Q ≤ Y * M := by
    apply Ideal.span_singleton_mul_le_span_singleton_mul.mpr
    intro s hs
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.span_singleton_mul_le_iff.mp hx s hs)
    refine ⟨z, ?_, hz⟩
    have hs' : v.abv (φ s) ≤ 1 :=
      (Emb.isIntegral_iff _).mp (s.isIntegral_coe.map φ.toIntAlgHom) v hv
    have ha := (mul_le_of_le_one_right (v.abv.nonneg (φ x)) hs').trans_lt h
    have he := congrArg (fun a : 𝓞 F => v.abv (φ a)) hz
    simp only [map_mul] at he
    rw [he] at ha
    exact lt_of_mul_lt_mul_left (ha.trans_eq (mul_one _).symm) (v.abv.nonneg _)
  have ht : (1 : Ideal (𝓞 F)) ≤ M ⊔ Q := by
    refine (Ideal.span_singleton_mul_right_mono hy).mp ?_
    rw [mul_one, Ideal.mul_sup]
    exact hprod.ge.trans (sup_le_sup hm le_rfl)
  obtain ⟨z, hz, s, hs, he⟩ := Submodule.mem_sup.mp (ht (show (1 : 𝓞 F) ∈ (1 : Ideal (𝓞 F)) by simp))
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (Ideal.span_singleton_mul_le_iff.mp hx s hs)
  refine ⟨z, u, hz, ?_⟩
  rwa [show (1 : 𝓞 F) - z = s by rw [← he, add_sub_cancel_left]]

theorem fraction_mem (hv : v.base ≠ none) {x : F} (h : v.abv (φ x) < 1) :
    v.cHom (φ x) ∈ localRing (atPlace φ v) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝓞 F) x
  have hn := mt RingOfIntegers.coe_eq_zero_iff.mp (nonZeroDivisors.ne_zero hb)
  rw [map_div₀, map_div₀, div_lt_iff₀
    (v.abv.pos ((map_ne_zero_iff _ φ.injective).mpr hn)), one_mul] at h
  obtain ⟨z, u, hz, he⟩ := local_denominator φ hv (nonZeroDivisors.ne_zero hb) h
  let σ := atPlace φ v
  have hz' : ‖σ z‖ < 1 := (norm_place φ v z).trans_lt hz
  have hi : (1 - σ z)⁻¹ ∈ localRing σ := by
    refine σ.range.isClosed_topologicalClosure.mem_of_tendsto
      (hasSum_geometric_of_norm_lt_one hz') ?_
    exact Eventually.of_forall fun s => σ.range.le_topologicalClosure
      (σ.range.sum_mem fun i _ => σ.range.pow_mem (show σ z ∈ σ.range from ⟨z, rfl⟩) i)
  have hb' : σ b ≠ 0 := (map_ne_zero_iff _ v.cHom.injective).mpr
    ((map_ne_zero_iff _ φ.injective).mpr hn)
  have hc : 1 - σ z ≠ 0 := sub_ne_zero.mpr fun h' => by
    rw [← h', norm_one] at hz'
    exact lt_irrefl _ hz'
  rw [map_div₀, map_div₀]
  change σ a / σ b ∈ localRing σ
  have hq : σ a / σ b = σ u * (1 - σ z)⁻¹ := by
    have he' := congrArg σ he
    rw [map_mul, map_sub, map_one, map_mul] at he'
    rw [← div_eq_mul_inv, div_eq_div_iff hb' hc, he', mul_comm]
  rw [hq]
  exact (localRing σ).mul_mem (σ.range.le_topologicalClosure ⟨u, rfl⟩) hi

/-- Every element of the open unit ball in the chosen completion of F
is in the closure of the ring of integers. -/
theorem disk_mem (hv : v.base ≠ none) {x : completedAt v.base}
    (hx : x ∈ closure (Set.range (v.cHom.comp φ))) (h : ‖x‖ < 1) :
    x ∈ localRing (atPlace φ v) := by
  let S := {y : completedAt v.base | 1 ≤ ‖y‖} ∪ (localRing (atPlace φ v) : Set _)
  have hs : IsClosed S := (isClosed_le continuous_const continuous_norm).union
    (atPlace φ v).range.isClosed_topologicalClosure
  refine (show x ∈ S from closure_minimal ?_ hs hx).resolve_left h.not_ge
  rintro _ ⟨y, rfl⟩
  rcases le_or_gt 1 ‖v.cHom (φ y)‖ with hy | hy
  · exact Or.inl hy
  rw [v.norm_cHom] at hy
  exact Or.inr (fraction_mem φ hv hy)

end
end SectionConjecture.LogBound.MovingGates.Radial.Digit

namespace SectionConjecture.LogBound.MovingGates.Radial.Ground.Rule

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds NumberField

variable {F : Type} [Field F] [NumberField F] {φ : F →+* qbar}
  {v : Emb qbar} {p : Nat.Primes} {b : ℕ} (U : Rule φ v p b)

/-- Express the interpolation domain using the ordinary open disk
in the closure of the number field. -/
theorem small_of_mem {x : completedAt v.base} (hx : x ∈ closure (Set.range (v.cHom.comp φ)))
    (h : ‖x‖ < v.abv (φ U.t) ^ b) : ∃ y : Small φ v U.t b, y.val.val = x := by
  have ht := pow_le_one₀ (v.abv.nonneg _) U.lt.le (n := b)
  have hi := Digit.disk_mem φ (by simp [U.place]) hx (h.trans_le ht)
  exact ⟨⟨⟨x, hi⟩, h⟩, rfl⟩

end
end SectionConjecture.LogBound.MovingGates.Radial.Ground.Rule
