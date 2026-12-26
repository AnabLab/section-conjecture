import SectionConjecture.LogBound.MovingGates.Compatible

/-!
# Entry to the digit interpolation disk

Trperiod 824–840. A small enough integral coordinate is divisible
by the prescribed power of the time parameter. First divide global
integers, checking every finite place, then take the closure in
the chosen completion.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Digit

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds NumberField

variable {F : Type} [Field F] [NumberField F] (φ : F →+* qbar)
  {p : Nat.Primes} {v : Emb qbar} {b : ℕ} {t : 𝓞 F}

/-- Only the contracting embeddings require the smallness hypothesis. -/
theorem global_dvd (hv : v.base ≠ none) (ht : (t : F) ≠ 0)
    (hsel : ∀ o : Emb qbar, o.base ≠ none → o.abv (φ t) < 1 →
      ∀ z : 𝓞 F, v.abv (φ z) < 1 → o.abv (φ z) < 1)
    {x : 𝓞 F} (hx : v.abv (φ x) < v.abv (φ t) ^ b) :
    (-t) ^ b ∣ x := by
  have ha : (-(t : F)) ^ b ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr ht)
  have hi : IsIntegral ℤ ((x : F) / (-(t : F)) ^ b) := by
    apply (isIntegral_algHom_iff φ.toIntAlgHom φ.injective).mp
    change IsIntegral ℤ (φ _)
    refine (Emb.isIntegral_iff _).mpr fun o ho => ?_
    rw [map_div₀, map_pow, map_neg, map_div₀, map_pow, o.abv.map_neg]
    rw [div_le_iff₀ (pow_pos (o.abv.pos ((map_ne_zero_iff _ φ.injective).mpr ht)) _), one_mul]
    rcases lt_or_ge (o.abv (φ t)) 1 with h | h
    · have he (w : Emb qbar) : w.abv (φ ((t ^ b : 𝓞 F) : F)) = w.abv (φ t) ^ b := by
        rw [RingOfIntegers.coe_eq_algebraMap, map_pow, map_pow, map_pow]
      rw [← he v] at hx
      rw [← he o]
      exact (compare_strict φ hv ho (hsel o ho h) hx).le
    · exact ((Emb.isIntegral_iff _).mp (x.isIntegral_coe.map φ.toIntAlgHom) o ho).trans
        (one_le_pow₀ h)
  let z : 𝓞 F := ⟨(x : F) / (-(t : F)) ^ b, hi⟩
  refine ⟨z, RingOfIntegers.ext ?_⟩
  change (x : F) = algebraMap (𝓞 F) F ((-t) ^ b * z)
  rw [map_mul, map_pow, map_neg]
  exact (mul_div_cancel₀ _ ha).symm

/-- Extend the divisibility to a neighbourhood in the local ring. -/
theorem small_dvd (hv : v.base ≠ none) (ht : (t : F) ≠ 0)
    (hsel : ∀ o : Emb qbar, o.base ≠ none → o.abv (φ t) < 1 →
      ∀ z : 𝓞 F, v.abv (φ z) < 1 → o.abv (φ z) < 1)
    {x : localRing (atPlace φ v)} (hx : ‖x.val‖ < v.abv (φ t) ^ b) :
    (-includeLocal (atPlace φ v) t) ^ b ∣ x := by
  let σ := atPlace φ v
  let m := (-σ t) ^ b
  have hm : m ≠ 0 := pow_ne_zero b (neg_ne_zero.mpr
    ((map_ne_zero_iff _ v.cHom.injective).mpr ((map_ne_zero_iff _ φ.injective).mpr ht)))
  let U := {z : completedAt v.base | v.abv (φ t) ^ b ≤ ‖z‖} ∪
    {z | z / m ∈ localRing σ}
  have hu : IsClosed U := (isClosed_le continuous_const continuous_norm).union
    (σ.range.isClosed_topologicalClosure.preimage
      (show Continuous (fun z : completedAt v.base => z / m) by fun_prop))
  have h : (localRing σ : Set _) ⊆ U := by
    refine closure_minimal ?_ hu
    rintro _ ⟨y, rfl⟩
    rcases le_or_gt (v.abv (φ t) ^ b) ‖σ y‖ with h | h
    · exact Or.inl h
    rw [show σ = atPlace φ v from rfl, norm_place] at h
    obtain ⟨u, he⟩ := global_dvd φ hv ht hsel h
    refine Or.inr (σ.range.le_topologicalClosure ⟨u, ?_⟩)
    rw [he, map_mul, map_pow, map_neg, eq_div_iff hm, mul_comm]
  have he : x.val / m ∈ localRing σ := (h x.property).resolve_left hx.not_ge
  refine ⟨⟨_, he⟩, Subtype.ext ?_⟩
  exact (mul_div_cancel₀ _ hm).symm

end
end SectionConjecture.LogBound.MovingGates.Radial.Digit
