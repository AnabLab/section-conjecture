import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Generators of a finite extension of a complete discretely valued field

Let `K` be complete for a discrete valuation with perfect residue field, of characteristic zero,
and let `L / K` be finite. Then `L = K(α, ϖ)`, where `α` is a root of a monic polynomial over the
valuation ring of `K` with separable reduction, and `ϖ` is a uniformizer of `L`, a root of a
monic polynomial of degree `e = e(L/K)` over `K(α)`
(`exists_unramified_eisenstein_generators`).
-/

namespace SectionConjecture.Standard

open Polynomial IsLocalRing

/-- **Standard result.** (Unramified and totally ramified generators over a complete field.)
Let `K` be a field of characteristic zero, `L / K` a finite extension and `v` a valuation subring
of `L` such that `A = v ∩ K` is a complete discrete valuation ring with perfect residue field.
Then there are `α, ϖ ∈ L` with `L = K(α, ϖ)`, a monic `g ∈ A[X]` with separable reduction and
`g(α) = 0`, an integer `e > 0`, a monic polynomial of degree `e` over `K(α)` with root `ϖ`, a
uniformizer `π` of `A` and a unit `u` of `v` with `ϖ ^ e = π u`.

Source: J.-P. Serre, *Local Fields*, Springer GTM 67, 1979. By Chapter II, §2, Proposition 3 and
its Corollary 2, `v` is the integral closure of `A` in `L`, a discrete valuation ring. As the
residue field of `A` is perfect, Chapter III, §5, Corollary 3 to Theorem 3 gives the maximal
unramified subextension `T` of `L / K`, with `e(L/T) = e(L/K) = e`, `f(L/T) = 1`, and residue
field of `T` equal to that of `L`, separable over that of `A`. By Chapter I, §6, Proposition 16,
applied to `T / K` and an element `α` of the valuation ring of `T` whose residue generates the
residue extension, `T = K(α)` and the characteristic polynomial `g` of `α` lies in `A[X]` and
reduces to the minimal polynomial of that residue, which is separable. By Chapter I, §6,
Proposition 18, applied to the totally ramified `L / T`, a uniformizer `ϖ` of `L` has an Eisenstein
characteristic polynomial of degree `e` over `T` and `L = T(ϖ)`. A uniformizer `π` of `A` is one
of `T`, so `ϖ ^ e = π u` with `u` a unit of `v`.

Searched Mathlib, TauCeti, openai/math and Stacks. TauCeti proves both halves for nonarchimedean
local fields only, whose residue fields are finite
(`TauCeti.IsTotallyRamified.exists_eisenstein_adjoin_eq_top`,
`TauCeti.maximalUnramifiedExtension`), openai/math only over `ℚ_p`, and Stacks has the
totally ramified predicate `IsDiscreteValuationRing.IsTotallyRamifiedWithRespectTo` but not the
maximal unramified subextension. -/
theorem exists_unramified_eisenstein_generators {K L : Type*} [Field K] [Field L] [CharZero K]
    [Algebra K L] [FiniteDimensional K L] (v : ValuationSubring L)
    [IsDiscreteValuationRing (v.comap (algebraMap K L))]
    [IsAdicComplete (maximalIdeal (v.comap (algebraMap K L))) (v.comap (algebraMap K L))]
    [PerfectField (ResidueField (v.comap (algebraMap K L)))] :
    ∃ (α ϖ : L) (g : (v.comap (algebraMap K L))[X]) (e : ℕ)
      (h : (IntermediateField.adjoin K {α})[X]) (π : v.comap (algebraMap K L)) (u : vˣ),
      g.Monic ∧ (g.map (residue (v.comap (algebraMap K L)))).Separable ∧
      g.eval₂ ((algebraMap K L).comp (v.comap (algebraMap K L)).subtype) α = 0 ∧
      0 < e ∧ h.Monic ∧ h.natDegree = e ∧ aeval ϖ h = 0 ∧
      Irreducible π ∧ ϖ ^ e = algebraMap K L π * (u : L) ∧
      IntermediateField.adjoin K {α, ϖ} = ⊤ := by
  sorry

end SectionConjecture.Standard
