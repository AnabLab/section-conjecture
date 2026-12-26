import SectionConjecture.LogBound.MovingGates.PlaceComparison
import SectionConjecture.LogBound.MovingGates.BoundaryJet

/-!
# Transferring a vanishing jet across compatible embeddings

Proof-ArcField §2. The boundary sum in every Taylor degree
belongs to the original field F. Use the strict comparison
for integers after clearing the denominator of each sum.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Digit

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds NumberField Filter
open scoped Topology

variable {F : Type} [Field F] [NumberField F] (φ : F →+* qbar)
  {v o : Emb qbar} {p : Nat.Primes}

theorem compare_fraction (hv : v.base ≠ none) (ho : o.base ≠ none)
    (hc : ∀ z : 𝓞 F, v.abv (φ z) < 1 → o.abv (φ z) < 1)
    {x : F} {y : 𝓞 F} (h : v.abv (φ x) < v.abv (φ y)) :
    o.abv (φ x) < o.abv (φ y) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝓞 F) x
  have hn := mt RingOfIntegers.coe_eq_zero_iff.mp (nonZeroDivisors.ne_zero hb)
  have he (w : Emb qbar) : w.abv (φ ((y * b : 𝓞 F) : F)) =
      w.abv (φ y) * w.abv (φ b) := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, map_mul]
  rw [map_div₀, map_div₀, div_lt_iff₀
    (v.abv.pos ((map_ne_zero_iff _ φ.injective).mpr hn)), ← he] at h
  rw [map_div₀, map_div₀, div_lt_iff₀
    (o.abv.pos ((map_ne_zero_iff _ φ.injective).mpr hn)), ← he]
  exact compare_strict φ hv ho hc h

theorem transfer_zero (hv : v.base = some p) (ho : o.base = some p)
    (hc : ∀ z : 𝓞 F, v.abv (φ z) < 1 → o.abv (φ z) < 1)
    {a : ℕ → qbar} (ha : ∀ n, a n ∈ Set.range φ)
    (h : Tendsto (fun n => v.abv (a n)) atTop (𝓝 0)) :
    Tendsto (fun n => o.abv (a n)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun ε hε => Eventually.of_forall fun n =>
    hε.trans_le (o.abv.nonneg _), ?_⟩
  intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (prime_lt ho)
  let y : 𝓞 F := (p.val : 𝓞 F) ^ m
  have hy : y ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero)
  have hy' := v.abv.pos ((map_ne_zero_iff _ φ.injective).mpr
    (mt RingOfIntegers.coe_eq_zero_iff.mp hy))
  filter_upwards [(tendsto_order.mp h).2 _ hy'] with i hi
  obtain ⟨x, hx⟩ := ha i
  change v.abv (a i) < _ at hi
  change o.abv (a i) < _
  rw [← hx] at hi ⊢
  refine (compare_fraction φ (by simp [hv]) (by simp [ho]) hc hi).trans ?_
  unfold y
  rw [RingOfIntegers.coe_eq_algebraMap, map_pow, map_natCast, map_pow, map_natCast, map_pow]
  exact hm

/-- Full local vanishing need only be tested at the chosen place. -/
theorem transfer_jet (hv : v.base = some p) (ho : o.base = some p)
    (hc : ∀ z : 𝓞 F, v.abv (φ z) < 1 → o.abv (φ z) < 1)
    {θ : F} {f : PowerSeries F} {b : ℕ}
    (h : Jet.Vanishes (φ θ) (PowerSeries.map φ f) v b) :
    Jet.Vanishes (φ θ) (PowerSeries.map φ f) o b := by
  intro j hj
  refine transfer_zero φ hv ho hc (fun n => ?_) (h j hj)
  refine ⟨∑ i ∈ Finset.range n, (i.choose j : F) * θ ^ (i - j) * PowerSeries.coeff i f, ?_⟩
  simp only [Jet.partialSum, Jet.term, map_sum, map_mul, map_natCast, map_pow, PowerSeries.coeff_map]

end
end SectionConjecture.LogBound.MovingGates.Radial.Digit
