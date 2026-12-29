import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.Basic.NNReal.Basic
import Mathlib.RingTheory.Valuation.Basic

/-!
# Simultaneous approximation of generators

For the change of constants on a skeleton in §4, `lem:stable-edge-root`,
of *The p-adic section conjecture* (6 October 2026). Compare two valuations
by approximating generators in a common subfield. One only needs to
approximate elements of the generating ring before adjoining constants.
-/

namespace SectionConjecture.Standard

open scoped NNReal

variable {A C L : Type*} [CommRing A] [Field C] [Field L] [Algebra C L]

/-- Two valuations that agree on a subfield agree on the whole field
if each element of a generating ring admits simultaneous approximations
in that subfield. The field may be generated over a larger constant field
than the constants present in the ring. -/
theorem valuation_eq_of_common_approximation (ι : A →+* L) (B : IntermediateField C L)
    (v w : Valuation L ℝ≥0)
    (hgen : IntermediateField.adjoin C (Set.range ι) = ⊤)
    (he : ∀ y ∈ B, v y = w y)
    (h : ∀ a : A, ∀ ε : ℝ≥0, 0 < ε →
      ∃ y ∈ B, v (y - ι a) < ε ∧ w (y - ι a) < ε) : v = w := by
  let P (x : L) := ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ B, v (y - x) < ε ∧ w (y - x) < ε
  have hspan (x : L) (hx : x ∈ Submodule.span C (Set.range ι)) : P x := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact h a
    | zero =>
      intro ε hε
      exact ⟨0, B.zero_mem, by simpa using hε, by simpa using hε⟩
    | add x y _ _ hx hy =>
      intro ε hε
      obtain ⟨a, ha, ha₁, ha₂⟩ := hx ε hε
      obtain ⟨b, hb, hb₁, hb₂⟩ := hy ε hε
      refine ⟨a + b, add_mem ha hb, ?_⟩
      rw [add_sub_add_comm]
      exact ⟨v.map_add_lt ha₁ hb₁, w.map_add_lt ha₂ hb₂⟩
    | smul c x _ hx =>
      intro ε hε
      by_cases hc : c = 0
      · exact ⟨0, B.zero_mem, by simpa [hc] using hε, by simpa [hc] using hε⟩
      have hc' : 0 < v (algebraMap C L c) :=
        v.pos_iff.mpr ((map_ne_zero _).mpr hc)
      obtain ⟨a, ha, ha₁, ha₂⟩ := hx _ (div_pos hε hc')
      refine ⟨algebraMap C L c * a, mul_mem (B.algebraMap_mem c) ha, ?_⟩
      rw [Algebra.smul_def, ← mul_sub, map_mul, map_mul, ← he _ (B.algebraMap_mem c)]
      exact ⟨(lt_div_iff₀' hc').mp ha₁, (lt_div_iff₀' hc').mp ha₂⟩
  have hagree (x : L) (hx : x ∈ Algebra.adjoin C (Set.range ι)) : v x = w x := by
    by_cases h0 : x = 0
    · simp [h0]
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hx
    have hsub : Submonoid.closure (Set.range ι) ≤ ι.range.toSubmonoid :=
      Submonoid.closure_le.mpr (fun _ h ↦ h)
    have hx' : P x := hspan x (Submodule.span_mono (show
      (Submonoid.closure (Set.range ι) : Set L) ⊆ Set.range ι from fun _ h ↦ hsub h) hx)
    have hmin : 0 < min (v x) (w x) := lt_min
      (v.pos_iff.mpr h0) (w.pos_iff.mpr h0)
    obtain ⟨y, hy, hv, hw⟩ := hx' _ hmin
    rw [← v.map_eq_of_sub_lt (lt_min_iff.mp hv).1,
      ← w.map_eq_of_sub_lt (lt_min_iff.mp hw).2, he _ hy]
  apply DFunLike.ext
  intro x
  have hx : x ∈ IntermediateField.adjoin C (Set.range ι) := by
    rw [hgen]
    exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  rw [map_div₀, map_div₀, hagree r hr, hagree s hs]

end SectionConjecture.Standard
