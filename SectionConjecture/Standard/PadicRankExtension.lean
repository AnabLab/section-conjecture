import SectionConjecture.Standard.PadicallyClosedDefs
import SectionConjecture.Standard.PadicValuationRing

/-!
# Extensions of p-valuations of the same p-rank

Let `L / K` be a field extension and `W` a valuation ring of `L` with `W ∩ K = V`, where `V` is a
p-valuation of p-rank `d`. The map `V / pV → W / pW` is injective
(`injective_quotientMap_comap`), so `W` has p-rank `d` too exactly when `W = V + p W`
(`isPValuation_iff_isDenseMod`). This is the form in which Prestel–Roquette, *Formally p-adic
fields*, LNM 1050, §3.1, is used in `PadicallyClosedCriterion.lean`.
-/

open IsLocalRing

namespace SectionConjecture.Standard

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- `W = V + n W`: every element of `W` is congruent modulo `n` to an element of `V`. -/
def IsDenseMod (n : ℕ) (V : ValuationSubring K) (W : ValuationSubring L) : Prop :=
  ∀ z ∈ W, ∃ a ∈ V, ∃ y ∈ W, z = algebraMap K L a + n * y

variable {V : ValuationSubring K} {W : ValuationSubring L}

/-- An extension of a p-valuation of p-rank `d` has the same p-rank exactly when
`W = V + p W`. -/
theorem isPValuation_iff_isDenseMod {p d : ℕ} (hp : p.Prime) (hV : IsPValuation p d V)
    (hVW : W.comap (algebraMap K L) = V) : IsPValuation p d W ↔ IsDenseMod p V W := by
  subst hVW
  have := hV.charZero
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hinj := injective_quotientMap_comap (algebraMap K L) W p hp0
  constructor
  · intro hW z hz
    have := (finite_and_not_isUnit_of_natCard_eq hp hW.pos hW.card_quotient).1
    obtain ⟨a, ha⟩ := (hinj.bijective_of_nat_card_le
      (by rw [hW.card_quotient, hV.card_quotient])).2 (Ideal.Quotient.mk _ ⟨z, hz⟩)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.quotientMap_mk, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at ha
    obtain ⟨y, hy⟩ := ha
    refine ⟨a, a.2, y, y.2, ?_⟩
    have hy' : (y : L) * p = z - algebraMap K L a := congrArg Subtype.val hy
    rw [mul_comm, hy']
    ring
  · intro h
    refine ⟨charZero_of_injective_algebraMap (algebraMap K L).injective, hV.pos, ?_⟩
    rw [← hV.card_quotient]
    refine (Nat.card_congr (Equiv.ofBijective _ ⟨hinj, fun z ↦ ?_⟩)).symm
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, ha, y, hy, hz⟩ := h z z.2
    refine ⟨Ideal.Quotient.mk _ ⟨a, ha⟩, ?_⟩
    rw [Ideal.quotientMap_mk, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton']
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    change y * ((p : W) : L) = (z : L) - algebraMap K L a
    rw [hz]
    push_cast
    ring

/-- `W = V + n W` implies `W = V + n ^ m W`. -/
theorem IsDenseMod.pow {n : ℕ} (h : IsDenseMod n V W) (m : ℕ) : IsDenseMod (n ^ m) V W := by
  induction m with
  | zero => exact fun z hz ↦ ⟨0, V.zero_mem, z, hz, by simp⟩
  | succ m ih =>
    intro z hz
    obtain ⟨a, ha, y, hy, rfl⟩ := ih z hz
    obtain ⟨b, hb, x, hx, rfl⟩ := h y hy
    refine ⟨a + n ^ m * b, V.add_mem _ _ ha (V.mul_mem _ _ (pow_mem (natCast_mem V n) m) hb),
      x, hx, ?_⟩
    push_cast [map_add, map_mul, map_pow, map_natCast]
    ring

/-- The valuations of `W` and `V = W ∩ K` compare elements of `K` in the same way. -/
theorem valuation_algebraMap_le_iff (hVW : W.comap (algebraMap K L) = V) (x y : K) :
    W.valuation (algebraMap K L x) ≤ W.valuation (algebraMap K L y) ↔
      V.valuation x ≤ V.valuation y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have h1 : 0 < V.valuation y := (Valuation.pos_iff _).2 hy
  have h2 : 0 < W.valuation (algebraMap K L y) :=
    (Valuation.pos_iff _).2 ((map_ne_zero _).2 hy)
  rw [← div_le_one₀ h1, ← div_le_one₀ h2, ← map_div₀, ← map_div₀, ← map_div₀,
    ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, ← hVW,
    ValuationSubring.mem_comap]

/-- Strict version of `valuation_algebraMap_le_iff`. -/
theorem valuation_algebraMap_lt_iff (hVW : W.comap (algebraMap K L) = V) (x y : K) :
    W.valuation (algebraMap K L x) < W.valuation (algebraMap K L y) ↔
      V.valuation x < V.valuation y := by
  rw [← not_le, ← not_le, valuation_algebraMap_le_iff hVW]

/-- Equality version of `valuation_algebraMap_le_iff`. -/
theorem valuation_algebraMap_eq_iff (hVW : W.comap (algebraMap K L) = V) (x y : K) :
    W.valuation (algebraMap K L x) = W.valuation (algebraMap K L y) ↔
      V.valuation x = V.valuation y := by
  rw [le_antisymm_iff, le_antisymm_iff, valuation_algebraMap_le_iff hVW,
    valuation_algebraMap_le_iff hVW]

/-- The residue characteristic of a p-valuation is `p`. -/
theorem IsPValuation.valuation_natCast_lt_one {p d : ℕ} (hp : p.Prime) (hV : IsPValuation p d V) :
    V.valuation (p : K) < 1 := by
  have h := (finite_and_not_isUnit_of_natCard_eq hp hV.pos hV.card_quotient).2
  have := (ValuationSubring.valuation_lt_one_iff V (p : V)).1 h
  simpa using this

/-- If the terms of a finite sum that are not zero have distinct values, no term has a larger
value than the sum. -/
theorem valuation_le_valuation_sum {ι : Type*} (s : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → W.valuation (f i) = W.valuation (f j) → i = j)
    {i : ι} (hi : i ∈ s) : W.valuation (f i) ≤ W.valuation (∑ j ∈ s, f j) := by
  classical
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun j ↦ W.valuation (f j)) ⟨i, hi⟩
  rcases eq_or_ne (f j) 0 with h0 | h0
  · have := hmax i hi
    simp only [h0, map_zero, le_zero_iff] at this
    rw [this]
    exact zero_le
  · rw [Valuation.map_sum_eq_of_lt _ hj fun k hk ↦ ?_]
    · exact hmax i hi
    · rw [Finset.mem_sdiff, Finset.mem_singleton] at hk
      exact lt_of_le_of_ne (hmax k hk.1) fun h ↦ hk.2 (hf j hj k hk.1 h0 h.symm).symm

/-- For `β` algebraic over `K`, every element of `K(β)` is a polynomial in `β`. -/
theorem surjective_aeval_adjoin_simple {C : Type*} [Field C] [Algebra K C] (β : C)
    (hβ : IsAlgebraic K β) : Function.Surjective (Polynomial.aeval (R := K)
      (⟨β, IntermediateField.mem_adjoin_simple_self K β⟩ : IntermediateField.adjoin K {β})) := by
  rintro ⟨y, hy⟩
  have hy' : y ∈ (IntermediateField.adjoin K {β}).toSubalgebra := hy
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hβ,
    Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨P, hP⟩ := hy'
  refine ⟨P, Subtype.ext ?_⟩
  change algebraMap (IntermediateField.adjoin K {β}) C (Polynomial.aeval _ P) = y
  rw [← Polynomial.aeval_algebraMap_apply]
  exact hP

end SectionConjecture.Standard
