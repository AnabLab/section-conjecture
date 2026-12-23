import SectionConjecture.LogBound.Fibres.Dense
import SectionConjecture.LogBound.Markings.Events

/-!
# Unrestricted mass in (12.3) from the complete fibres

The packet theorem counts relative to the residue degree over E.
Normalize instead by the absolute degree, using the degree of the
affine marked graph over E and all its labels.
-/

open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.Fibres

noncomputable section

variable {E T F ι : Type} [Field E] [CommRing T] [Algebra E T] [Field F]
  {s : Sample E T} {a : Set (ι → F)} {coord : ι → T} {e : E →+* F}

private theorem normalize {ρ b r i g w m d l : ℝ}
    (hb : 0 < b) (hr : 0 < r) (hg : 0 < g) (hw : 0 < w) (hl : 0 < l)
    (hdeg : b * l = d * g) (hpacket : ρ / l ≤ i / r) (hcount : i * g ≤ w * m) :
    ρ / (d * w) ≤ m / (b * r) := by
  have hd : 0 < d := pos_of_mul_pos_left (hdeg ▸ mul_pos hb hl : 0 < d * g) hg.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = b * (ρ * r) := by ring
    _ ≤ b * (i * l) := mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hl hr).mp hpacket) hb.le
    _ = d * (i * g) := by rw [mul_left_comm, hdeg]; ring
    _ ≤ d * (w * m) := mul_le_mul_of_nonneg_left hcount hd.le
    _ = _ := by ring

namespace Representatives.Lifts

variable {p : ℕ} [Fact p.Prime] {disk : Set (ι → ℂ_[p])} {place : E →+* ℂ_[p]}
  {R : Representatives s disk coord place}
  {H W : Type} [Group H] [Finite H] [AddCommGroup W] [Finite W] [MulAction H W]
  (B : R.Lifts H) (seed : R.reps → W) [NumberField E]

/-- The shift is chosen once on the sample. Both the sample and the
shift precede the quantifier on the requested translations. -/
theorem mass {ρ : ℝ} {d : ℕ} (hl : 0 < sheetDegree E coord)
    (degree : Module.finrank ℚ E * sheetDegree E coord = d * Nat.card H)
    (packet : ρ / sheetDegree E coord ≤ (R.reps.ncard : ℝ) / Module.finrank E s.L) :
    ∃ z : W, ∀ w : W, (∃ g : H, ∀ y : W, g • y = y + w) →
      ρ / (d * (Nat.card W : ℝ)) ≤
        (Nat.card (B.event seed (z + w)) : ℝ) / Nat.card (s.L →+* ℂ_[p]) := by
  obtain ⟨z, hz⟩ := B.uniform seed
  refine ⟨z, fun w hw => ?_⟩
  have hc := hz w hw
  rw [Nat.card_coe_set_eq] at hc
  have hh : 0 < Nat.card H := Nat.card_pos
  have hW : 0 < Nat.card W := Nat.card_pos
  have he : 0 < Module.finrank ℚ E := Module.finrank_pos
  have hr : 0 < Module.finrank E s.L := Module.finrank_pos
  rw [@Nat.card_eq_fintype_card (s.L →+* ℂ_[p]) _, NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E s.L, Nat.cast_mul]
  exact normalize (by positivity) (by positivity) (g := Nat.card H)
    (by positivity) (by positivity) (by positivity) (by exact_mod_cast degree)
    packet (by exact_mod_cast hc)

end Representatives.Lifts

end
end SectionConjecture.LogBound.Fibres
