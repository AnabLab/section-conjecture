import SectionConjecture.LogBound.Fibres.Mass
import SectionConjecture.LogBound.Fibres.Translations

/-!
# Simultaneous receivers from one shifted marking in Proposition 12.1

Use the same shift z of the algebraic division at every place. At a
receiving embedding the original record is z plus the request. The
shifted division therefore has precisely the offset in (12.4).
-/

open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.Fibres.Representatives.Lifts

open Marking

noncomputable section

variable {E T ι : Type} [Field E] [CommRing T] [Algebra E T]
  {s : Sample E T} {coord : ι → T}
  {p : ℕ} [Fact p.Prime] {disk : Set (ι → ℂ_[p])} {place : E →+* ℂ_[p]}
  {R : Representatives s disk coord place} {H : Type} [Group H]
  {h : ℕ} {c : Tower} [MulAction H (Records h c.n)]
  (B : R.Lifts H) (seed : R.reps → Records h c.n)

/-- The unshifted record class giving the desired shifted offset. -/
def receiver (z : Records h c.n) (w : Records h c.D) (ν : Fin h → ℤ) :
    Set (s.L →+* ℂ_[p]) := B.event seed (z + c.request w ν)

theorem offset {z : Records h c.n} {w : Records h c.D} {ν : Fin h → ℤ}
    {τ : s.L →+* ℂ_[p]} (ht : τ ∈ B.receiver seed z w ν)
    {A : Type} [AddCommGroup A] (b : Basis h c.n A) (r r₀ : A)
    (record : ∀ i g, B.embedding (i, g) = τ → r = r₀ + b.map (g • seed i)) :
    c.alternative b (r - b.map z) w = r₀ + (c.shortBasis b).map (reduce c.N ν) ∧
      c.Q b (r - b.map z) w = c.N • r₀ := by
  obtain ⟨⟨i, g⟩, he, heq⟩ := ht
  have hr := record i g heq
  change g • seed i = z + c.request w ν at he
  rw [he, map_add] at hr
  apply c.offset
  rw [hr]
  abel

variable [Finite H] [NumberField E]

/-- (12.3) before substituting the subpower bound on d. -/
theorem receivers {ρ : ℝ} {d : ℕ} (hl : 0 < sheetDegree E coord)
    (degree : Module.finrank ℚ E * sheetDegree E coord = d * Nat.card H)
    (packet : ρ / sheetDegree E coord ≤ (R.reps.ncard : ℝ) / Module.finrank E s.L)
    (tr : ∀ v : Records h c.n, ∃ g : H, ∀ y : Records h c.n, g • y = y + c.M • v) :
    ∃ z : Records h c.n, ∀ w : Records h c.D, ∀ ν : Fin h → ℤ,
      ρ / (d * (Nat.card (Records h c.n) : ℝ)) ≤
        (Nat.card (B.receiver seed z w ν) : ℝ) / Nat.card (s.L →+* ℂ_[p]) := by
  let _ : NeZero c.n := ⟨c.full.ne'⟩
  obtain ⟨z, hz⟩ := B.mass seed hl degree packet
  refine ⟨z, fun w ν => hz _ ?_⟩
  have he : c.request w ν = c.M • (-reduce c.n (Marking.reps w) + c.D • reduce c.n ν) := by
    rw [Tower.request, Tower.shift, smul_add, smul_neg, ← mul_smul c.M, ← c.factors]
  rw [he]
  exact tr _

/-- All numerical losses and all requests use one shift. -/
theorem cost {ρ k β : ℝ} {d : ℕ} (hρ : 0 < ρ) (hk : 0 < k)
    (hl : 0 < sheetDegree E coord)
    (degree : Module.finrank ℚ E * sheetDegree E coord = d * Nat.card H)
    (packet : ρ / sheetDegree E coord ≤ (R.reps.ncard : ℝ) / Module.finrank E s.L)
    (tr : ∀ v : Records h c.n, ∃ g : H, ∀ y : Records h c.n, g • y = y + c.M • v)
    (hb : (Nat.card (Records h c.n) : ℝ) ≤ k ^ β) :
    ∃ z : Records h c.n, ∀ w : Records h c.D, ∀ ν : Fin h → ℤ,
      ∀ ε : ℝ, d ≤ k ^ ε → ρ / k ^ (β + ε) ≤
        (Nat.card (B.receiver seed z w ν) : ℝ) / Nat.card (s.L →+* ℂ_[p]) := by
  let _ : NeZero c.n := ⟨c.full.ne'⟩
  have hW : 0 < Nat.card (Records h c.n) := Nat.card_pos
  have hd : 0 < d := Nat.pos_of_mul_pos_right (degree ▸ Nat.mul_pos Module.finrank_pos hl)
  obtain ⟨z, hz⟩ := B.receivers seed hl degree packet tr
  refine ⟨z, fun w ν ε hε => le_trans ?_ (hz w ν)⟩
  apply div_le_div_of_nonneg_left hρ.le (by positivity)
  rw [Real.rpow_add hk, mul_comm]
  exact mul_le_mul hb hε (by positivity) (by positivity)

end
end SectionConjecture.LogBound.Fibres.Representatives.Lifts
