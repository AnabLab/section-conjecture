import SectionConjecture.LogBound.Coding.JetNormalization

/-!
# Reading the two changes at their actual endpoints

Pocode 85–122 and 162–176. The equations on the middle endpoint
are imposed only on the centres. Retain all transverse derivatives
of the independent time and shutter coordinates in the output jet.
-/

namespace SectionConjecture.LogBound.Coding.OutputJets

noncomputable section

open MvPolynomial Equations.Jet JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters

variable {V : FI} {z : output V → ℂ} {d R : ℕ}

/-- At the middle endpoint the difference is the sum of two
displacements, so its R-th power vanishes in the ambient jet. -/
theorem middle (hd : d ≤ R) {θ : ℂ} (hw : z (.inr 4) = 1 + θ - z (.inr 0)) :
    (letter d z .w - (1 + algebraMap ℂ (Ambient.Space ℂ (output V) d) θ - letter d z .t)) ^ R =
      0 := by
  have he : letter d z .w -
      (1 + algebraMap ℂ (Ambient.Space ℂ (output V) d) θ - letter d z .t) =
        Ambient.delta ℂ (output V) d (.inr 4) + Ambient.delta ℂ (output V) d (.inr 0) := by
    simp only [letter, Ambient.coord, hw, map_sub, map_add, map_one]
    ring
  rw [he]
  have h := Ideal.pow_mem_pow ((Ambient.origin ℂ (output V) d).add_mem
    (Ambient.member ℂ (output V) d (.inr 4)) (Ambient.member ℂ (output V) d (.inr 0))) d
  rw [Ambient.nilpotent, Ideal.mem_bot] at h
  exact pow_eq_zero_of_le hd h

theorem two (hd : d ≤ R) (hw : z (.inr 4) = 2) :
    (letter d z .w - 2) ^ R = 0 := by
  simp only [letter, Ambient.coord, hw, map_ofNat, add_sub_cancel_right]
  exact nil d hd _

theorem one (hd : d ≤ R) (hw : z (.inr 4) = 1) :
    (letter d z .w - 1) ^ R = 0 := by
  simp only [letter, Ambient.coord, hw, map_one, add_sub_cancel_right]
  exact nil d hd _

abbrev Payload (V : FI) := MvPolynomial (Option (withBasis V).α) ℚ

/-- The last conclusion of `code.transmit_arc`, specialized to the
output algebra. The same code can be read at different centres. -/
def Switched (D J a r R K : ℕ) (U : MvPolynomial (Key (arity V)) ℚ) (f : Payload V)
    (u : IntegerEncodingPolynomial (arity V)) (d : ℕ) : Prop :=
  ∀ x : ThetaLimit (arity V) → Ambient.Space ℂ (output V) d,
    (2 - x .b) ^ R = 0 → (x .j - J) ^ R = 0 → (1 - D * x .c) ^ R = 0 →
    let y := aeval (x ∘ port) U
    let v := (r - 1).factorial * response x r K u
    ((x .w - 1 + y) ^ R = 0 → v = 0) ∧
    ((x .w - 1) ^ R = 0 → v = R.factorial * x .u * x .j ^ R *
      (-(y ^ (2 * R - 1)) * (a * aeval (x ∘ port) (rename (key V) f))))

variable {D J a r K : ℕ} {f : Payload V} {u : IntegerEncodingPolynomial (arity V)}
  (b : Base D J z) (hd : d ≤ R)

include hd

/-- The first extra operation vanishes at 2 and gives the original
payload with its common unit at 1. -/
theorem first (hR : 1 ≤ R) (h : Switched D J a r R K (-1) f u d) :
    let v := (r - 1).factorial * response (letter d z) r K u
    (z (.inr 4) = 2 → v = 0) ∧
    (z (.inr 4) = 1 → v = (b.unit R d).val *
      (a * aeval (Ambient.coord d z ∘ position V) f)) := by
  obtain ⟨hb, hj, hc⟩ := b.settings hd
  have ht := first_change (a := a) (f := rename (key V) f) (letter d z) hR
    (h _ hb hj hc)
  rw [Base.unit_val, ← payload d z f]
  exact ⟨fun hw => ht.1 (two hd hw), fun hw => ht.2 (one hd hw)⟩

/-- The second operation vanishes on the full middle jet and gives
the signed odd power times the quotient with that same unit at 1. -/
theorem second {fixed : MvPolynomial (Key (arity V)) ℚ} {θ : ℂ}
    (hθ : aeval (letter d z ∘ port) fixed = algebraMap ℂ (Ambient.Space ℂ (output V) d) θ)
    (h : Switched D J a r R K (difference fixed) f u d) :
    let v := (r - 1).factorial * response (letter d z) r K u
    (z (.inr 4) = 1 + θ - z (.inr 0) → v = 0) ∧
    (z (.inr 4) = 1 → v = (b.unit R d).val *
      (-((letter d z .t - algebraMap ℂ (Ambient.Space ℂ (output V) d) θ) ^ (2 * R - 1)) *
        (a * aeval (Ambient.coord d z ∘ position V) f))) := by
  obtain ⟨hb, hj, hc⟩ := b.settings hd
  have ht := second_change (a := a) (f := rename (key V) f) (letter d z) hθ
    (h _ hb hj hc)
  rw [Base.unit_val, ← payload d z f]
  exact ⟨fun hw => ht.1 (middle hd hw), fun hw => ht.2 (one hd hw)⟩

/-- The shared operation retains its payload with exactly the same
unit and no hypothesis on the shutter centre. -/
theorem shared (h : ∀ x : ThetaLimit (arity V) → Ambient.Space ℂ (output V) d,
    (2 - x .b) ^ R = 0 → (x .j - J) ^ R = 0 → x .v = 1 →
    (r - 1).factorial * response x r K u =
      R.factorial * x .u * x .j ^ R * aeval (x ∘ port) (rename (key V) f)) :
    (r - 1).factorial * response (letter d z) r K u =
      (b.unit R d).val * aeval (Ambient.coord d z ∘ position V) f := by
  obtain ⟨hb, hj, _⟩ := b.settings hd
  rw [Base.unit_val, ← payload d z f]
  exact h _ hb hj rfl

end
end SectionConjecture.LogBound.Coding.OutputJets
