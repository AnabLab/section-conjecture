import SectionConjecture.PartI.KummerClass
import SectionConjecture.Phase2.InertiaIndex
import SectionConjecture.Phase2.StableEdgeValue

/-!
# Étale expansion from a Kummer class on a preliminary cover

For §4, `lem:stable-edge-root`, of *The p-adic section conjecture* (6 October
2026). A class whose divisor is divisible by ℓ but whose value is not an
ℓ-th power gives an étale cover with expansion divisible by ℓ. We allow the
class to be found after passing to a finite étale cover of the given curve.
-/

namespace SectionConjecture.Phase2

variable {k F : Type} [Field k] [Field F] [Algebra k F] [CharZero k]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- All horizontal inertia fixes the radical. At any given place, divide
the radical by an element of the preliminary field of the same value.
Inertia acts trivially on the residue of this unit. -/
private theorem inertia_fixes_radical (hF : IsCurveFunctionField k F)
    {ℓ : ℕ} [NeZero ℓ] {D : IntermediateField K₀ (Ω F)} [FiniteDimensional K₀ D]
    (het : ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∀ y ∈ D, ∃ a : K₀, V.valuation y = V.valuation (a : Ω F))
    {z : Ω F} (hz : z ^ ℓ ∈ D) (hz0 : z ≠ 0)
    (hdiv : ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∃ c ∈ D, V.valuation (z ^ ℓ) = V.valuation c ^ ℓ) :
    ∀ σ ∈ inertiaSet k F, ∀ y ∈ IntermediateField.adjoin K₀ {z}, σ y = y := by
  have hfix := inertia_pow_fixes_of_index hF (D := D) (n := 1) fun P V hV y hy ↦ by
    simpa only [pow_one] using het P V hV y hy
  simp only [pow_one] at hfix
  rintro _ ⟨V, P, hV, τ, hτ, rfl⟩
  have hd := hfix _ ⟨V, P, hV, τ, hτ, rfl⟩
  obtain ⟨c, hc, he⟩ := hdiv P V hV
  have hn : V.valuation (z ^ ℓ) ≠ 0 := (map_ne_zero V.valuation).mpr (pow_ne_zero _ hz0)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_pow (NeZero.ne ℓ)] at he
    exact hn he
  have hu : V.valuation (z ^ ℓ / c ^ ℓ) = 1 := by
    rw [map_div₀, map_pow V.valuation c, ← he, div_self hn]
  have hτz := Standard.KummerCharacters.inertia_apply_root_of_apply_eq hz0 hc0 hV hu
    τ hτ (hd _ hz) (hd _ hc)
  let T : IntermediateField K₀ (Ω F) :=
    (τ.val.toRingHom.eqLocusField (RingHom.id _)).toIntermediateField
      fun a ↦ hd _ (D.algebraMap_mem a)
  have hle : IntermediateField.adjoin K₀ {z} ≤ T :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hτz)
  exact fun _ hy ↦ hle hy

/-- The last step of `lem:stable-edge-root` in §4. A horizontally unramified
Kummer class on the auxiliary cover `D`, detected at `U`, suffices to expand
the value group over `E`. The auxiliary index need not be prime to ℓ. -/
theorem exists_etale_expansion_of_detected_class (hF : IsCurveFunctionField k F)
    {ℓ : ℕ} (hℓ : ℓ.Prime) {E D : IntermediateField K₀ (Ω F)} (hED : E ≤ D)
    [FiniteDimensional K₀ D]
    (het : ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∀ y ∈ D, ∃ a : K₀, V.valuation y = V.valuation (a : Ω F))
    {g : Ω F} (hg : g ∈ D)
    (hdiv : ∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∃ c ∈ D, V.valuation g = V.valuation c ^ ℓ)
    {U : ValuationSubring (Ω F)} (hdet : ∀ c ∈ D, U.valuation g ≠ U.valuation c ^ ℓ) :
    ∃ Y : IntermediateField K₀ (Ω F), FiniteDimensional K₀ Y ∧
      (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
        ∀ y ∈ Y, ∃ a : K₀, V.valuation y = V.valuation (a : Ω F)) ∧
      ∃ y ∈ Y, ∃ b ∈ E, U.valuation y ^ ℓ = U.valuation b ∧
        ∀ c ∈ E, U.valuation y ≠ U.valuation c := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : Algebra.IsAlgebraic K₀ (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) K₀
  obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq g hℓ.pos
  have hnew (c : Ω F) (hc : c ∈ D) : U.valuation z ≠ U.valuation c := by
    intro h
    exact hdet c hc (by rw [map_pow, h])
  have hz0 : z ≠ 0 := fun h ↦ hnew 0 D.zero_mem (congrArg U.valuation h)
  let Y := IntermediateField.adjoin K₀ {z}
  have hY : FiniteDimensional K₀ Y :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  have hfix : ∀ σ ∈ inertiaSet k F, ∀ y ∈ Y, (σ ^ 1) y = y := by
    simpa only [pow_one] using inertia_fixes_radical hF het hg hz0 hdiv
  obtain ⟨r, b, hb, heq, hne⟩ := exists_power_of_new_value U hℓ hED hg hnew
  refine ⟨Y, hY, ?_, z ^ r, pow_mem (IntermediateField.mem_adjoin_simple_self K₀ z) r,
    b, hb, heq, hne⟩
  intro P V hV y hy
  simpa only [pow_one] using horizontal_index_of_inertia_pow_fixes hF hfix P V hV y hy

end SectionConjecture.Phase2
