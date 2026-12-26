import SectionConjecture.Standard.HasseNormFunctionField.Injective
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Valuation.RamificationGroup
import TauCeti.FieldTheory.FunctionField.Basic

/-!
# The Hasse norm theorem for global function fields
-/

namespace SectionConjecture.Standard

open _root_.ValuationSubring

/-- **Standard result.** The Hasse norm theorem over a function field `K` in one variable over a
finite field: if `L/K` is a cyclic extension and `a ∈ K` is a norm from `L` locally at all places
of `K`, then `a` is a norm from `L`. J. Tate, *Global class field theory*, Chapter VII of
J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic Number Theory*, 1967, §9.6, for cyclic
extensions of global fields; it is the injectivity of `Br(K) → ∏ᵥ Br(Kᵥ)` (Brauer, Hasse and
Noether) on the classes split by `L`.

Here `L` lies in an algebraic closure `Λ` of `K`, and the places are given by the valuation rings
`w ≠ Λ` of `Λ`: these contain the finite constants, so `w ∩ K` is the ring of a place `v` of `K`,
and every place occurs. The fixed field `Z` of the decomposition group of `w` in the automorphism
group of `Λ/K` is the henselisation `Kᵛ` of `K` at `v`, up to a purely inseparable extension, and
`Z L` is the corresponding extension of `Kᵛ L`. The condition is that `a` is a norm from `Z L`
to `Z`. It implies that `a` is a norm from the completion of `L` to `Kᵥ`: a power of `a` with
exponent a power of the characteristic `p` is a norm from `Kᵛ L`, and so is the power with
exponent `[Kᵛ L : Kᵛ]`, which divides `[L : K]` and is prime to `p` by `hL`.

The hypothesis `hL` cannot be dropped, because `Z` is perfect. For `K = 𝔽_p(t)`, `L = 𝔽_{p^p}(t)`
and `a = t`, the condition holds at every `w`: if `[Z L : Z] = p`, then `t` is the norm of its
`p`-th root in `Z`, and otherwise `Z L = Z`. But `t` is no norm from `L`, as the place `t = 0`
is inert in `L` and the valuation of `t` there is `1`.

Searched Mathlib, openai/math, ClassFieldTheory, TauCeti and the other pinned dependencies:
openai/math (`OAI.NumberTheory.Transcendence.Arith.CFT.HasseNorm.assemblyStep`) and
ClassFieldTheory (`ClassFieldTheory.cyclicHasseNormTheorem`) have the theorem for number fields,
but nothing was found for function fields. The proof below uses finite Galois factor sets. -/
theorem exists_norm_eq_of_forall_decompositionField (k K : Type) [Field k] [Finite k] [Field K]
    [Algebra k K] (hK : TauCeti.IsFunctionField k K) (Λ : Type) [Field Λ] [Algebra K Λ]
    [IsAlgClosure K Λ] (L : IntermediateField K Λ) [FiniteDimensional K L] [IsGalois K L]
    [IsCyclic (L ≃ₐ[K] L)] (hL : (Module.finrank K L : K) ≠ 0) (a : K)
    (h : ∀ w : ValuationSubring Λ, w ≠ ⊤ →
      ∃ z : IntermediateField.adjoin (IntermediateField.fixedField (decompositionSubgroup K w))
        (L : Set Λ), Algebra.norm (IntermediateField.fixedField (decompositionSubgroup K w)) z =
          algebraMap K (IntermediateField.fixedField (decompositionSubgroup K w)) a) :
    ∃ z : L, Algebra.norm K z = a := by
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha, Algebra.norm_zero]⟩
  obtain ⟨u⟩ := HasseNorm.Numbering.exists_of_cyclic (G := Gal(L/K))
  apply u.norm_of_splits ha
  apply HasseNorm.FactorSet.splits_of_local k K hK Λ L
  intro w hw
  obtain ⟨z, hz⟩ := h w hw
  obtain ⟨b, hb⟩ := u.splitBy_of_norm ha _ z hz
  exact (u.factor ha).separable_splitBy _ hL hb

end SectionConjecture.Standard
