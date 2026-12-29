import SectionConjecture.LogBound.MovingGates.PlaceComparison
import SectionConjecture.LogBound.MovingGates.DigitExtension

/-!
# Compatible places on the local coefficient ring

Proof-ArcField §2. The strict comparison with powers of p gives
uniform continuity of the second embedding on the image of F's
ring of integers at the chosen place.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Digit

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds NumberField

variable {F : Type} [Field F] [NumberField F] (φ : F →+* qbar)
  {p : Nat.Primes} {v o : Emb qbar}

/-- The integral coefficients mapped into the chosen completion. -/
def atPlace (v : Emb qbar) : 𝓞 F →+* completedAt v.base :=
  (v.cHom.comp φ).comp (algebraMap (𝓞 F) F)

omit [NumberField F] in
theorem norm_place (v : Emb qbar) (x : 𝓞 F) :
    ‖atPlace φ v x‖ = v.abv (φ x) :=
  v.norm_cHom _

theorem compatible (hv : v.base = some p) (ho : o.base = some p)
    (hc : ∀ z : 𝓞 F, v.abv (φ z) < 1 → o.abv (φ z) < 1) :
    ∃ ρ : localRing (atPlace φ v) →+* completedAt o.base, Continuous ρ ∧
      (∀ x, ρ (includeLocal (atPlace φ v) x) = o.cHom (φ x)) ∧ ∀ x, ‖ρ x‖ ≤ 1 := by
  have hi : Function.Injective (atPlace φ v) :=
    v.cHom.injective.comp (φ.injective.comp fun _ _ h => RingOfIntegers.ext h)
  refine extend (atPlace φ v) (atPlace φ o) hi ?_ ?_
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (prime_lt ho)
    let y : 𝓞 F := (p.val : 𝓞 F) ^ n
    have hy : y ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero)
    refine ⟨v.abv (φ y), v.abv.pos ((map_ne_zero_iff _ φ.injective).mpr
      (mt RingOfIntegers.coe_eq_zero_iff.mp hy)), fun x hx => ?_⟩
    rw [norm_place] at hx ⊢
    refine (compare_strict φ (by simp [hv]) (by simp [ho]) hc hx).trans ?_
    unfold y
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, map_natCast, map_pow, map_natCast, map_pow]
    exact hn
  · intro x
    rw [norm_place]
    exact (Emb.isIntegral_iff _).mp (x.isIntegral_coe.map φ.toIntAlgHom) o (by simp [ho])

end
end SectionConjecture.LogBound.MovingGates.Radial.Digit
