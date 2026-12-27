import Mathlib.NumberTheory.Padics.PadicNumbers
import SectionConjecture.Curves.Places
import SectionConjecture.Standard.ConstantClassCocycle
import SectionConjecture.Standard.ConstantClassDescent
import SectionConjecture.Standard.LichtenbaumIndex
import SectionConjecture.Standard.BrauerLocalCocycle

/-!
# Brauer classes of a p-adic curve that vanish at all closed points are constant

Let `K` be the function field of a smooth proper geometrically integral curve `X` over a finite
extension `k` of `ℚ_p`. By Tsen's theorem and Tate's local duality for the Jacobian, a class of
`Br(K)` that is trivial at every closed point of `X` comes from `Br(k)`
(`exists_constant_of_hasTrivialCocycleAt`).
-/

open TauCeti TauCeti.BrauerGroup
open scoped TensorProduct

namespace SectionConjecture.Standard

/-- **A class that is trivial at every closed point is constant.** Let `X` be a smooth proper
geometrically integral curve over a finite extension `k` of `ℚ_p`, with function field `K`, and let
`A` be a central simple `K`-algebra. Suppose that for every finite Galois extension `E/K` that
splits `A` and every closed point `x` of `X`, with local ring `O`, the class of `A` is given by a
two-cocycle of `E/K` with values `≡ 1` modulo the maximal ideals over `x`. Then the class of `A` is
the image of a class of `Br(k)`: there is a central simple `k`-algebra `C` such that `A` and `K ⊗ C`
are Brauer equivalent.

This is the step of the proof of S. Lichtenbaum, *Duality theorems for curves over p-adic fields*,
Invent. Math. 7 (1969), 120–136, §5, Theorem 4, that uses the duality with the Jacobian: a class of
`Br(X)` that is orthogonal to the divisor classes of degree zero on `X` is constant. (A class that
is orthogonal to all of `Pic(X)` is then zero, by `isSplittingField_of_forall_index_dvd_degree`.)
The duality used is that of J. Tate, *WC-groups over p-adic fields*, Séminaire Bourbaki 156
(1957/58); see J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Corollary I.3.4.

**The statement is true.** A cocycle with values `≡ 1` over `x` becomes trivial over the completion
at `x`: on a decomposition group its values lie in the group of units `≡ 1` of a complete discrete
valuation ring of residue characteristic zero, which is uniquely divisible. So the class of `A` lies
in `Br(X)` and vanishes at every closed point, and by Lichtenbaum's theorem it is zero. This is not
a way to prove the statement here: Lichtenbaum's theorem is
`exists_matrix_algEquiv_of_forall_isAzumaya`, which is deduced from this statement.

**Outline of the proof.** Let `k̄/k` be an algebraic closure, `G` its Galois group and `L` the
function field of `X_{k̄}`.
1. By Tsen's theorem `L` splits `A`, so a finite Galois extension `E/K` with `E ⊆ L` does
   (`exists_finiteGalois_isSplittingField`). As `G = Gal(L/K)`, the class of `A` is given by a
   locally constant cocycle `f` of `G` with values in `Lˣ` (`pullCocycle`).
2. By the hypothesis for `E`, at every point `f` is up to a coboundary `≡ 1`
   (`isTrivialAt_pullCocycle`). The orders of these cochains give divisors `D_σ` of degree zero on
   `X_{k̄}` with `σ D_τ - D_{στ} + D_σ = div f(σ, τ)` (`exists_divisor_cochain`).
3. `Pic⁰(X_{k̄})` is divisible with torsion `H¹`, so one can change `D_σ` by a coboundary such that
   `n [D_σ] = 0` for some `n > 0`.
4. The cup product of `[D_σ]` and the Kummer cocycle of a divisor class of degree zero under the
   Weil pairing is, up to coboundaries, the value of `f` at a divisor
   (`isUnitCoboundary_eval_div_cup`). It vanishes if the class contains an invariant divisor
   (`isUnitCoboundary_unitCup_of_isTrivialAt`).
5. The classes that contain an invariant divisor are the kernel of the Brauer obstruction, which is
   the pairing with `[σ D₁ - D₁]` for a divisor `D₁` of degree one such that the class of `n D₁` is
   invariant. So for some integer `m` the class `[D_σ] - m [σ D₁ - D₁]` is orthogonal to the Kummer
   cocycles.
6. By Tate's duality (`mem_kummerCocycles_of_forall_isUnitCoboundary`) it is a coboundary in
   `Pic⁰(X_{k̄})`. So `f` is a cochain of constants times a coboundary
   (`exists_eq_constL_mul_funCob`), and the constants are the cocycle of a central simple
   `k`-algebra (`exists_constant_of_pullCocycle_eq`). -/
theorem exists_constant_of_hasTrivialCocycleAt (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (K : Type) [Field K] [Algebra k K]
    (hK : IsCurveFunctionField k K) (A : Type) [Ring A] [Algebra K A] [FiniteDimensional K A]
    [Algebra.IsCentral K A] [IsSimpleRing A]
    (h : ∀ (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E],
      TauCeti.Algebra.IsSplittingField K A E →
        ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → O ≠ ⊤ →
          HasTrivialCocycleAt O E (mk (CSA.of K A))) :
    ∃ (C : Type) (_ : Ring C) (_ : Algebra k C) (_ : FiniteDimensional k C)
      (_ : Algebra.IsCentral k C) (_ : IsSimpleRing C),
      mk (CSA.of K (K ⊗[k] C)) = mk (CSA.of K A) := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  -- the curve over the algebraic closure of `k`, with its Jacobian
  let := isFractionRing_geomField k K hK
  have hLc := isCurveFunctionField_geomField hK
  have : Algebra.EssFiniteType (Kbar k K) (geomField k K) :=
    IntermediateField.fg_top_iff.mp hLc.fg
  have hL : TauCeti.IsFunctionField (Kbar k K) (geomField k K) :=
    TauCeti.isFunctionField_iff_trdeg_eq_one.mpr hLc.trdeg_eq_one
  obtain ⟨ab, hab⟩ := exists_abelIso_transport hK (geomField k K) hL
  let := pointAction hK.jacobian (Kbar k K)
  have : IsAlgClosed (Kbar k K) := IsAlgClosure.isAlgClosed k
  have : CharZero (geomField k K) :=
    charZero_of_injective_algebraMap (algebraMap (Kbar k K) (geomField k K)).injective
  let : Algebra K (geomField k K) :=
    (ConstantExtension.inc (K := k) (Kbar k K) (geomField k K)).toAlgebra
  have hinc (x : K) : algebraMap K (geomField k K) x =
      ConstantExtension.inc (K := k) (Kbar k K) (geomField k K) x := rfl
  -- a finite Galois extension inside it that splits `A`, and its cocycle
  have : IsGalois K (geomField k K) := isGalois_of_inc hinc
  obtain ⟨E, hE⟩ := exists_finiteGalois_isSplittingField
    ((TauCeti.Algebra.isSplittingField_baseChange_self_iff K A (geomField k K)).mp
      (isSplittingField_self_of_curve hLc))
  obtain ⟨w, hw⟩ := exists_crossedProductClass_eq_of_isSplittingField hE
  -- it is constant up to a coboundary
  obtain ⟨c, ψ, -, hψ, hcψ⟩ := exists_eq_constL_mul_funCob p hK ab hab
    (fun x ↦ isLocallyConstant_map_apply x)
    (fun n hn ↦ Nat.finite_of_card_ne_zero (by
      rw [card_torsionBy_point _ _ hn]
      exact pow_ne_zero _ hn))
    (fun n hn ↦ (card_fixedPoints_quotient_nsmul hK.jacobian (Kbar k K) p hn).le)
    (isLocallyConstant_pullCocycle hinc w)
    (fun Q ↦ isTrivialAt_pullCocycle hinc hL Q w (by
      rw [hw]
      let v := placeUnder (k := k) (F := K) Q
      exact h E hE v.1 v.2.2 v.2.1))
  exact exists_constant_of_pullCocycle_eq hinc hE hw hψ hcψ

end SectionConjecture.Standard
