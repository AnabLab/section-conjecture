import SectionConjecture.Standard.HasseNormFunctionField.Local
import SectionConjecture.Standard.HasseNormFunctionField.Global
import TauCeti.FieldTheory.FunctionField.Basic

/-!
# Brauer injectivity for global function fields
-/

set_option autoImplicit false

namespace SectionConjecture.Standard.HasseNorm

open _root_.ValuationSubring

/-- **Standard result.** The injective part of the Albert–Brauer–Hasse–Noether
theorem for global function fields, in terms of finite Galois factor sets
(W. Hürlimann, *A short proof of the Albert-Brauer-Hasse-Noether theorem*,
Astérisque 209 (1992), (2.4) and Theorem 4, and
Tate, *Global class field theory*, §9.6).

Proof, over the exact field of constants `k` of `K`:
* by Tsen's theorem `f` splits over a finite constant extension `F = K k'`
  (`exists_splitBy_constantCompositum`), so its inflation to `F L` is cohomologous to the factor
  set of some `a ∈ Kˣ` for the cyclic extension `F/K` (`Numbering.exists_factor_cls_eq`);
* by the local splittings, whose values are separable, the residue degree of every place of `F`
  over `K` divides the order of `a` (`relativeDegree_dvd_ord_of_decompositionSubgroup`);
* so `a` is a norm from `F` (`exists_norm_eq_of_relativeDegree_dvd`), which uses that a subgroup
  of the divisor class group containing `t [P]` whenever `[k' : k]` divides `t deg P` contains
  all classes of degree zero (`ClassCharacter.ker_degreeClass_le`);
* inflation of factor sets is injective by Hilbert 90 (`FactorSet.splits_of_inflate`). -/
theorem FactorSet.splits_of_local (k K : Type) [Field k] [Finite k] [Field K]
    [Algebra k K] (hK : TauCeti.IsFunctionField k K) (Λ : Type) [Field Λ] [Algebra K Λ]
    [IsAlgClosure K Λ] (L : IntermediateField K Λ) [FiniteDimensional K L] [IsGalois K L]
    (f : FactorSet K L)
    (h : ∀ w : ValuationSubring Λ, w ≠ ⊤ →
      ∃ b, f.SplitBy (decompositionSubgroup K w) b ∧ ∀ g, IsSeparable K (b g)) :
    f.Splits := by
  let k₀ := algebraicClosure k K
  have : FiniteDimensional k k₀ := hK.finiteDimensional_algebraicClosure
  have : Finite k₀ := Module.finite_of_finite k
  exact f.splits_of_local_of_isIntegrallyClosedIn hK.algebraicClosure
    TauCeti.isIntegrallyClosedIn_algebraicClosure L h

end SectionConjecture.Standard.HasseNorm
