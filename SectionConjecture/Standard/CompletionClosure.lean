import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import SectionConjecture.Standard.CompletionClosureAux
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Completing a valued field along a discretely valued subfield

Let `v` be a valuation on a field `L` whose values are, up to powers, values on a subfield `K`
on which `v` is discrete. The completion `L̂` of `L` contains the closure `K̂` of `K`, a complete
discretely valued field in which `K` is dense for the valuation of `L̂`
(`exists_completion_closure`).
-/

namespace SectionConjecture.Standard

open IsLocalRing

universe u

/-- **Standard result.** (The closure of a discretely valued subfield in a completion.)
Let `L` be a field with a valuation subring `v`, and `σ : K → L` a field embedding such that
`v ∩ σ(K)` is a discrete valuation ring and every value of `v` has a positive power that is a
value on `σ(K)`. Then there are a field `L̂` with a valuation subring `v̂`, an embedding
`j : L → L̂` with `v̂ ∩ j(L) = j(v)`, and a subfield `K̂ ⊇ j(σ(K))` of `L̂` such that `v̂ ∩ K̂` is
a complete discrete valuation ring, and every element of `K̂` is approximated by elements of
`j(σ(K))` to within every nonzero value of `v̂`.

Take for `L̂` the completion of `L` and for `K̂` the closure of `j(σ(K))`. The valuation
extends to `L̂` with the same value group (N. Bourbaki, *Commutative Algebra*, Chapter VI, §5,
no. 3, Proposition 5), so every value of `v̂` has a positive power that is a value on `K`, and the
topology of `L̂` induces on `K` the topology of its discrete valuation. Hence `K̂`, closed in the
complete `L̂`, is a completion of `K` (Bourbaki, *General Topology*, Chapter II, §3), and its
valuation ring is the completion of `v ∩ σ(K)`, a complete discrete valuation ring
(J.-P. Serre, *Local Fields*, Springer GTM 67, 1979, Chapter II, §1, the paragraph before
Proposition 1).

Searched Mathlib, TauCeti, openai/math and Stacks. Mathlib has the completion of a valued field
(`Valued.Completion`, `Valued.extensionValuation`) but not the closure of a subfield in it; Stacks
completes a discrete valuation ring on its own (`AdicCompletion`), not inside a completion of a
larger field. -/
theorem exists_completion_closure {L : Type u} {K : Type*} [Field L] [Field K]
    (v : ValuationSubring L) (σ : K →+* L) [IsDiscreteValuationRing (v.comap σ)]
    (hrank : ∀ y : L, y ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ c : K, v.valuation y ^ n = v.valuation (σ c)) :
    ∃ (Lh : Type u) (_ : Field Lh) (vh : ValuationSubring Lh) (j : L →+* Lh) (Kh : Subfield Lh),
      vh.comap j = v ∧ (∀ c, j (σ c) ∈ Kh) ∧ IsDiscreteValuationRing (vh.comap Kh.subtype) ∧
      IsAdicComplete (maximalIdeal (vh.comap Kh.subtype)) (vh.comap Kh.subtype) ∧
      ∀ x ∈ Kh, ∀ y : Lh, y ≠ 0 → ∃ c : K, vh.valuation (x - j (σ c)) < vh.valuation y := by
  let : Valued L v.ValueGroup := Valued.mk' v.valuation
  let E := UniformSpace.Completion L
  let w : Valuation E v.ValueGroup := Valued.v
  let j : L →+* E := UniformSpace.Completion.coeRingHom
  let Kh : Subfield E := (j.comp σ).fieldRange.topologicalClosure
  have hwj (x : L) : w (j x) = v.valuation x := Valued.valuedCompletion_apply x
  have hmem (c : K) : j (σ c) ∈ Kh := Subfield.le_topologicalClosure _ ⟨c, rfl⟩
  -- Every value of the completion is a value of `L`.
  have hsurj (y : E) : ∃ x : L, w y = v.valuation x := Valued.exists_coe_eq_v y
  have happrox (x : E) (hx : x ∈ Kh) (y : E) (hy : y ≠ 0) : ∃ c : K, w (x - j (σ c)) < w y := by
    obtain ⟨_, ⟨c, rfl⟩, hc⟩ :=
      CompletionClosure.exists_valuation_sub_lt_of_mem_closure (hv := inferInstance) hx hy
    exact ⟨c, hc⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (v.comap σ)
  have hϖ1 : w (j (σ ϖ)) < 1 := by
    rw [hwj]
    exact CompletionClosure.valuation_uniformizer_lt_one hϖ
  have hϖ0 : j (σ ϖ) ≠ 0 := by
    rw [map_ne_zero, map_ne_zero]
    exact fun h ↦ hϖ.ne_zero (Subtype.ext h)
  -- The nonzero integral elements of the closure have the values of the powers of `ϖ`.
  have hval (x : E) (hx : x ∈ Kh) (hx0 : x ≠ 0) (hx1 : w x ≤ 1) :
      ∃ n : ℕ, w x = w (j (σ ϖ)) ^ n := by
    obtain ⟨c, hc⟩ := happrox x hx x hx0
    have hcx : w (j (σ c)) = w x :=
      Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, map_zero] at hcx
      exact hx0 ((Valuation.zero_iff _).mp hcx.symm)
    rw [← hcx, hwj] at hx1
    rw [← hcx, hwj, hwj]
    exact CompletionClosure.exists_valuation_eq_pow hϖ hc0 hx1
  -- The powers of `ϖ` get below every nonzero value.
  have hcof (y : E) (hy : y ≠ 0) : ∃ n : ℕ, w (j (σ ϖ)) ^ n < w y := by
    obtain ⟨x, hx⟩ := hsurj y
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy ((Valuation.zero_iff _).mp (hx.trans (map_zero _)))
    rw [hx, hwj]
    exact CompletionClosure.exists_pow_uniformizer_lt hrank hϖ hx0
  refine ⟨E, inferInstance, w.valuationSubring, j, Kh, ?_, hmem,
    CompletionClosure.isDiscreteValuationRing_comap_subtype (hmem ϖ) hϖ1 hϖ0 hval,
    CompletionClosure.isAdicComplete_comap_subtype (hmem ϖ) hϖ1 hϖ0 hval fun f hf h ↦
      CompletionClosure.exists_limit_of_pow (hv := inferInstance) hϖ0 hcof
        (Subfield.isClosed_topologicalClosure _) f hf h, fun x hx y hy ↦ ?_⟩
  · ext x
    rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff, hwj,
      ValuationSubring.valuation_le_one_iff]
  · obtain ⟨c, hc⟩ := happrox x hx y hy
    exact ⟨c, (Valuation.isEquiv_valuation_valuationSubring w).lt_iff_lt.mp hc⟩

end SectionConjecture.Standard
