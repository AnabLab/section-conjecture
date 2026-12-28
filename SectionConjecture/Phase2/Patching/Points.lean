import SectionConjecture.Phase2.Patching.Near

/-!
# Valuation rings attached to points of the analytic curve

A point of the analytic curve is a multiplicative seminorm `φ` on a ring `R` of rational functions,
possibly with a kernel. There is a valuation ring of the function field, in general of rank two,
that compares the elements of `R` as `φ` does. In this way the estimates of
`Phase2/Patching/Near.lean` apply to all points that occur in the gluing step of §3
(`prop:patching`) of *The p-adic section conjecture* (6 October 2026).
-/

namespace SectionConjecture.Phase2

open _root_.ValuationSubring

/-- A valuation ring that compares the elements of a ring of functions as a given
non-archimedean multiplicative seminorm does. -/
theorem exists_valuationSubring_of_seminorm {R M : Type} [CommRing R] [Field M] [Algebra R M]
    (hi : Function.Injective (algebraMap R M)) (φ : MulRingSeminorm R) (hφ : IsNonarchimedean φ) :
    ∃ V : ValuationSubring M,
      (∀ a b : R, V.valuation (algebraMap R M a) ≤ V.valuation (algebraMap R M b) → φ a ≤ φ b) ∧
      ∀ a b : R, φ b ≠ 0 → φ a ≤ φ b →
        V.valuation (algebraMap R M a) ≤ V.valuation (algebraMap R M b) := by
  have hne {b : R} (hb : φ b ≠ 0) : algebraMap R M b ≠ 0 := fun h ↦ hb (by
    rw [(map_eq_zero_iff _ hi).mp h, map_zero])
  have hp {b : R} (hb : φ b ≠ 0) : 0 < φ b := (apply_nonneg φ b).lt_of_ne hb.symm
  let A : Subring M :=
    { carrier := {x | ∃ a b : R, φ b ≠ 0 ∧ φ a ≤ φ b ∧ x * algebraMap R M b = algebraMap R M a}
      zero_mem' := ⟨0, 1, by simp, by simp, by simp⟩
      one_mem' := ⟨1, 1, by simp, le_rfl, by simp⟩
      neg_mem' := fun ⟨a, b, hb, h, he⟩ ↦
        ⟨-a, b, hb, by rwa [map_neg_eq_map], by rw [neg_mul, he, map_neg]⟩
      add_mem' := by
        rintro x y ⟨a, b, hb, h, he⟩ ⟨a', b', hb', h', he'⟩
        refine ⟨a * b' + a' * b, b * b', by simp [hb, hb'], (hφ _ _).trans (max_le ?_ ?_), ?_⟩
        · rw [map_mul, map_mul]; gcongr
        · rw [map_mul, map_mul, mul_comm]; gcongr
        · rw [map_add, map_mul, map_mul, map_mul, ← he, ← he']; ring
      mul_mem' := by
        rintro x y ⟨a, b, hb, h, he⟩ ⟨a', b', hb', h', he'⟩
        refine ⟨a * a', b * b', by simp [hb, hb'], ?_, ?_⟩
        · rw [map_mul, map_mul]; gcongr
        · rw [map_mul, map_mul, ← he, ← he']; ring }
  let I : Ideal A :=
    { carrier := {x | ∃ a b : R, φ b ≠ 0 ∧ φ a < φ b ∧
        (x : M) * algebraMap R M b = algebraMap R M a}
      zero_mem' := ⟨0, 1, by simp, by simp, by simp⟩
      add_mem' := by
        rintro x y ⟨a, b, hb, h, he⟩ ⟨a', b', hb', h', he'⟩
        refine ⟨a * b' + a' * b, b * b', by simp [hb, hb'], (hφ _ _).trans_lt (max_lt ?_ ?_), ?_⟩
        · rw [map_mul, map_mul]
          exact mul_lt_mul_of_pos_right h (hp hb')
        · rw [map_mul, map_mul, mul_comm]
          exact mul_lt_mul_of_pos_left h' (hp hb)
        · rw [Subring.coe_add, map_add, map_mul, map_mul, map_mul, ← he, ← he']; ring
      smul_mem' := by
        rintro ⟨x, a, b, hb, h, he⟩ y ⟨a', b', hb', h', he'⟩
        refine ⟨a * a', b * b', by simp [hb, hb'], ?_, ?_⟩
        · rw [map_mul, map_mul]
          exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h h' (apply_nonneg _ _) (hp hb)
        · change x * (y : M) * _ = _
          rw [map_mul, map_mul, ← he, ← he']; ring }
  have hI : I ≠ ⊤ := by
    intro h
    obtain ⟨a, b, hb, hlt, he⟩ : (1 : A) ∈ I := h ▸ trivial
    rw [Subring.coe_one, one_mul] at he
    exact hlt.ne (congrArg φ (hi he)).symm
  obtain ⟨V, hAV, hIV⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  refine ⟨V, fun a b h ↦ ?_, fun a b hb h ↦ ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have ha : φ a ≠ 0 := ((apply_nonneg φ b).trans_lt hlt).ne'
    have hmem : algebraMap R M b / algebraMap R M a ∈ A :=
      ⟨b, a, ha, hlt.le, div_mul_cancel₀ _ (hne ha)⟩
    have hn : algebraMap R M b / algebraMap R M a ∈ V.nonunits :=
      hIV ⟨⟨_, hmem⟩, ⟨b, a, ha, hlt, div_mul_cancel₀ _ (hne ha)⟩, rfl⟩
    rw [ValuationSubring.mem_nonunits_iff, map_div₀,
      div_lt_one₀ (by simpa [Valuation.pos_iff] using hne ha)] at hn
    exact hn.not_ge h
  · have hvb : 0 < V.valuation (algebraMap R M b) := by simpa [Valuation.pos_iff] using hne hb
    have hmem : algebraMap R M a / algebraMap R M b ∈ V :=
      hAV ⟨a, b, hb, h, div_mul_cancel₀ _ (hne hb)⟩
    rwa [← V.valuation_le_one_iff, map_div₀, div_le_one₀ hvb] at hmem

end SectionConjecture.Phase2
