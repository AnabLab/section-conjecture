import SectionConjecture.LogBound.MovingGates.SmallDigits
import SectionConjecture.LogBound.MovingGates.DigitJet

/-!
# One word at all contracting embeddings

Trperiod 824–848 and Proof-ArcField §§1–2. The alphabet lies
in the original number field. Once it is fixed, choose the word
for a small element of the local ring before extending the
coefficients to a particular completion.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Digit

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds NumberField

variable {F : Type} [Field F] [NumberField F] (φ : F →+* qbar)
  {p : Nat.Primes} {v : Emb qbar} {b : ℕ}

/-- Choose the parameter and the digit alphabet before the point.
At every contracting place take one compatible lift for all point
values and the same digit word for a given small coordinate. -/
theorem simultaneous (hv : v.base = some p) (hb : 0 < b) :
    ∃ (t : 𝓞 F) (I : Type) (_ : Finite I) (d : I → 𝓞 F),
      (t : F) ≠ 0 ∧ v.abv (φ t) < 1 ∧
      ∃ r : {x : localRing (atPlace φ v) // ‖x.val‖ < v.abv (φ t) ^ b} → ℕ → I,
        (∀ x, Jet.Constant (φ t) v.cHom b (word (fun i => φ (d i)) (r x)) x.val.val) ∧
        ∀ o : Emb qbar, o.base ≠ none → o.abv (φ t) < 1 → o.base = some p ∧
        (∀ z : 𝓞 F, v.abv (φ z) < 1 → o.abv (φ z) < 1) ∧
        ∃ ρ : localRing (atPlace φ v) →+* completedAt o.base, Continuous ρ ∧
          (∀ x, ρ (includeLocal (atPlace φ v) x) = o.cHom (φ x)) ∧
          (∀ x, ‖ρ x‖ ≤ 1) ∧
          ∀ x, Jet.Constant (φ t) o.cHom b (word (fun i => φ (d i)) (r x)) (ρ x.val) := by
  obtain ⟨θ, hθ, hi, ht, hsel⟩ := selected_parameter φ hv
  let t : 𝓞 F := ⟨θ, hi⟩
  have hne : t ≠ 0 := fun h => hθ (RingOfIntegers.coe_eq_zero_iff.mpr h)
  obtain ⟨I, hf, d, hd⟩ := alphabet t hne b
  have hφ : atPlace φ v t ≠ 0 :=
    (map_ne_zero_iff _ v.cHom.injective).mpr ((map_ne_zero_iff _ φ.injective).mpr hθ)
  have hd' := Represents.closure (atPlace φ v) hφ hd
  have hu : ∀ i, IsIntegral ℤ (φ (d i)) :=
    fun i => (d i).isIntegral_coe.map φ.toIntAlgHom
  choose r hr using fun x : {x : localRing (atPlace φ v) //
    ‖x.val‖ < v.abv (φ t) ^ b} =>
      prescribe (θ := φ t) (p := p) hb hd' (small_dvd φ (by simp [hv]) (t := t) hθ
        (fun o ho h => (hsel o ho h).2) x.property) hu
  refine ⟨t, I, hf, d, hθ, ht, r, fun x => ?_, ?_⟩
  · refine hr x v (localRing (atPlace φ v)).subtype hv rfl ht (fun _ => rfl) ?_
    intro y
    have hs : (localRing (atPlace φ v) : Set (completedAt v.base)) ⊆ {z | ‖z‖ ≤ 1} := by
      refine closure_minimal ?_ (isClosed_le continuous_norm continuous_const)
      rintro _ ⟨z, rfl⟩
      change ‖atPlace φ v z‖ ≤ 1
      rw [norm_place]
      exact (Emb.isIntegral_iff _).mp (z.isIntegral_coe.map φ.toIntAlgHom) v (by simp [hv])
    exact hs y.property
  intro o ho h
  obtain ⟨hp, hc⟩ := hsel o ho h
  obtain ⟨ρ, hρ, hm, hρ'⟩ := compatible φ hv hp hc
  exact ⟨hp, hc, ρ, hρ, hm, hρ', fun x => hr x o ρ hp (hm t) h (fun i => hm (d i)) hρ'⟩

end
end SectionConjecture.LogBound.MovingGates.Radial.Digit
