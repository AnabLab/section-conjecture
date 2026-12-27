import SectionConjecture.LogBound.MovingGates.GroundCoordinates
import SectionConjecture.LogBound.MovingGates.SimultaneousDigit

/-!
# A fixed rule for expanding all sufficiently small targets

Trperiod 815–848. The rule fixes the time parameter, the alphabet
and the expansion of every sufficiently small coordinate. Both the
coding data and the choice of the multiple may depend on this rule.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Ground

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds NumberField Real

variable {F : Type} [Field F] [NumberField F] (φ : F →+* qbar)
  {v : Emb qbar} {p : Nat.Primes} {b : ℕ}

/-- The small disk in the completed field on which the rule is defined. -/
abbrev Small (v : Emb qbar) (t : F) (b : ℕ) :=
  {x : Digit.localRing (Digit.atPlace φ v) // ‖x.val‖ < v.abv (φ t) ^ b}

/-- Interpolation data chosen before fixing the evaluation point. -/
structure Rule (v : Emb qbar) (p : Nat.Primes) (b : ℕ) where
  t : F
  ne : t ≠ 0
  lt : v.abv (φ t) < 1
  place : v.base = some p
  contracts : ∀ o : Emb qbar, o.base ≠ none → o.abv (φ t) < 1 →
    o.base = some p ∧ ∀ z : 𝓞 F, v.abv (φ z) < 1 → o.abv (φ z) < 1
  I : Type
  fin : Finite I
  d : I → F
  integral : ∀ i, IsIntegral ℤ (φ (d i))
  D : ℝ
  nonneg : 0 ≤ D
  bound : ∀ (o : Emb qbar) i, o.abv (φ (d i)) ≤ exp (o.arch D)
  digits : Small φ v t b → ℕ → I
  jet : ∀ x, Jet.Constant (φ t) v.cHom b (Digit.word (φ ∘ d) (digits x)) x.val.val

theorem exists_rule (hv : v.base = some p) (hb : 0 < b) : Nonempty (Rule φ v p b) := by
  obtain ⟨t, I, hf, d, hn, ht, r, hr, hc⟩ := Digit.simultaneous φ hv hb
  have h : ∀ i, IsIntegral ℤ (φ (d i)) := fun i => (d i).isIntegral_coe.map φ.toIntAlgHom
  obtain ⟨D, hD, hd⟩ := alphabet (fun i => φ (d i)) h
  refine ⟨t, hn, ht, hv, fun o ho h' => ?_, I, hf, fun i => d i, h, D, hD, hd, r, hr⟩
  exact ⟨(hc o ho h').1, (hc o ho h').2.1⟩

end
end SectionConjecture.LogBound.MovingGates.Radial.Ground
