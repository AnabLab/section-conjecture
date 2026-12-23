import SectionConjecture.PartI.Selmer
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Simultaneous logarithms on a pointed cover

In Proposition 9.1 (`prop:pairtest`), take the logarithms at all places over
`ℓ` together. This gives one list of coefficients for the test `eq:mv` of §6.
-/

open Filter Topology

namespace SectionConjecture.PartI

/-- The limit argument in Proposition 9.1 (`prop:pairtest`). If `y` is congruent
to a member of the family `a` modulo every power of `ℓ`, its image under a
bounded additive map lies in the span of the images of that family. -/
private theorem mem_span_of_congruent {ℓ : ℕ} [Fact ℓ.Prime]
    {G : Type*} [AddCommGroup G] {I : Type*}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℚ_[ℓ] W] [FiniteDimensional ℚ_[ℓ] W]
    (a : I → G) (y : G) (L : G →+ W) (hL : ∃ B : ℝ, ∀ x, ‖L x‖ ≤ B)
    (h : ∀ n : ℕ, ∃ i : I, ∃ q : G, (ℓ ^ n : ℕ) • q = y - a i) :
    L y ∈ Submodule.span ℚ_[ℓ] (Set.range fun i => L (a i)) := by
  choose i q hq using h
  obtain ⟨B, hB⟩ := hL
  have hpow : Tendsto (fun n : ℕ => (ℓ : ℚ_[ℓ]) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_natCast_lt_one_iff.mpr dvd_rfl)
  have hdiff : Tendsto (fun n => L y - L (a (i n))) atTop (𝓝 0) := by
    simp_rw [← map_sub, ← hq, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], Nat.cast_pow]
    exact NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded (f := fun n => L (q n))
      hpow (isBoundedUnder_of_eventually_le (a := B) (Eventually.of_forall fun n => hB (q n)))
  have hlim : Tendsto (fun n => L (a (i n))) atTop (𝓝 (L y)) := by
    simpa only [sub_sub_cancel, sub_zero] using hdiff.const_sub (L y)
  exact (Submodule.span ℚ_[ℓ] _).closed_of_finiteDimensional.mem_of_tendsto hlim
    (Eventually.of_forall fun n => Submodule.subset_span ⟨i n, rfl⟩)

variable {K : Type} [Field K] [NumberField K] {H : Type} [Group H] [TopologicalSpace H]

/-- The simultaneous logarithm test of §6 (`eq:mv`) for a localized cover cocycle.
The bounded additive map can record all logarithm coordinates above `ℓ` at once. -/
def PassesLogTest (π : H →* SAV.GK K) (f : SAV.GK K → H) : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], Odd ℓ →
    ∀ (J : SAV.AbVar K) (C : CoverCocycle π J ℓ) (y : ∀ v : SAV.Place K, J.Point v.Completion),
      C.Localizes f y →
        ∀ (d : ℕ) (L : (∀ v : SAV.Place K, J.Point v.Completion) →+ (Fin d → ℚ_[ℓ])),
          (∃ B : ℝ, ∀ x, ‖L x‖ ≤ B) →
            L y ∈ Submodule.span ℚ_[ℓ] (Set.range fun P : J.Point K =>
              L (fun v => J.map (Algebra.ofId K v.Completion) P))

/-- Proposition 9.1 (`prop:pairtest`), last paragraph. At each level the same
rational point works at every place, giving the common span required by `eq:mv`. -/
theorem PassesCoverTest.log {π : H →* SAV.GK K} {f : SAV.GK K → H}
    (h : PassesCoverTest π f) : PassesLogTest π f := by
  intro ℓ _ hodd J C y hy d L hL
  let diagonal (P : J.Point K) (v : SAV.Place K) := J.map (Algebra.ofId K v.Completion) P
  refine mem_span_of_congruent (ℓ := ℓ) diagonal y L hL ?_
  intro n
  obtain ⟨P, hP⟩ := h ℓ hodd J C y hy n
  choose Q hQ using hP
  exact ⟨P, Q, funext hQ⟩

end SectionConjecture.PartI
