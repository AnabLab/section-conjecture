import SectionConjecture.Standard.EtaleCurveCover
import SectionConjecture.Standard.EtaleCurveCoverField
import SectionConjecture.Standard.EtaleCurveCoverFree
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# Descent of finite étale covers of a proper curve along algebraically closed fields
-/

namespace SectionConjecture.Standard

open scoped TensorProduct

/-- **Descent of étale covers of a proper curve to smaller constants.** This is the essential
surjectivity in the invariance of finite étale covers of a proper curve under extension of
algebraically closed fields: A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1),
LNM 224 (1971), Exp. X, Cor. 1.8 (if `Y` is proper and connected over an algebraically closed
field `K` and `C ⊇ K` is algebraically closed, then `π₁(Y_C) → π₁(Y)` is an isomorphism).

Let `Y` be the smooth proper connected curve over `K` with function field `M`, and let `M'` be
the function field of `Y_C`: it is a curve function field over `C`, generated over `C` by `M`.
Then each finite étale cover `N'` of `Y_C` is the base change of a finite étale cover `N` of `Y`.
*The p-adic section conjecture* (6 October 2026) quotes this in §4, proof of `prop:first-stage`
(`build/sections/04-tame-roots.tex`, line 306).

It is derived from the project's theorem `geometric_cover_le_of_free_action`
(`PartI/PointedRestriction.lean`). Write `N'` as a finite product of fields `E`. As `E` is
unramified over `Y_C` and the residue fields are `C`, the Galois group of the Galois closure of `E`
acts freely on the places. So the theorem applies: inside an algebraic closure of `M'`, the field
`E` lies in the compositum of `C` and the algebraic closure of `M`
(`mem_compositum_of_isEtaleCurveCover`). Since `M` is algebraically closed in `M'`, linear
disjointness gives `E = M' ⊗ N₀` for a finite extension `N₀` of `M` (`exists_descent_field`). A
uniformizer of `M` remains one in `M'`, so `N₀` is unramified over `Y`
(`isEtaleCurveCover_of_baseChange`). Then `N` is the product of the fields `N₀`. -/
theorem exists_descent_etaleCurveCover (K C M M' N' : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field C] [IsAlgClosed C] [Algebra K C] [Field M] [Algebra K M] [Field M']
    [Algebra C M'] [Algebra K M'] [Algebra M M'] [IsScalarTower K C M'] [IsScalarTower K M M']
    (hM : IsCurveFunctionField K M) (hM' : IsCurveFunctionField C M')
    (hgen : IntermediateField.adjoin C (Set.range (algebraMap M M')) = ⊤)
    [CommRing N'] [Algebra M' N'] (hN' : IsEtaleCurveCover C M' N') :
    ∃ (N : Type) (_ : CommRing N) (_ : Algebra M N), IsEtaleCurveCover K M N ∧
      Nonempty (M' ⊗[M] N ≃ₐ[M'] N') := by
  classical
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  have : CharZero M' := charZero_of_injective_algebraMap (algebraMap M M').injective
  let T := AlgebraicClosure M'
  have := hN'.etale
  obtain ⟨ι, _, E, _, _, e, hE⟩ := (Algebra.Etale.iff_exists_algEquiv_prod M' N').mp hN'.etale
  have := Fintype.ofFinite ι
  have hfin (i : ι) : FiniteDimensional M' (E i) := (hE i).1
  let j (i : ι) : E i →ₐ[M'] T := IsAlgClosed.lift
  let p (i : ι) : N' →ₐ[M'] E i := (Pi.evalAlgHom M' E i).comp e.toAlgHom
  have hp (i : ι) : Function.Surjective (p i) := fun y ↦
    ⟨e.symm (Pi.single i y), by simp [p]⟩
  have h (i : ι) := exists_descent_field (T := T) hM hM' hgen (j i)
    (mem_compositum_of_isEtaleCurveCover (T := T) hM hM' hgen hN' (p i) (hp i) (j i))
  choose N hNfin hNj hNe using h
  refine ⟨∀ i, N i, inferInstance, inferInstance, IsEtaleCurveCover.pi fun i ↦ ?_, ⟨?_⟩⟩
  · refine isEtaleCurveCover_of_baseChange hM hM' hgen hN' ((j i).comp (p i)) (N i) fun O x hx ↦ ?_
    obtain ⟨y, hy⟩ := hNj i x x.2
    have hy' : IsIntegral O y := by
      rw [← hy] at hx
      exact (isIntegral_algHom_iff ((j i).restrictScalars O) (j i).toRingHom.injective).mp hx
    have hs : IsIntegral O (Pi.single i y : ∀ i, E i) := isIntegral_pi fun k ↦ by
      by_cases hk : k = i
      · subst hk
        rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hk]
        exact isIntegral_zero
    refine ⟨e.symm (Pi.single i y), hs.map (e.symm.toAlgHom.restrictScalars O), ?_⟩
    change j i (e (e.symm (Pi.single i y)) i) = x
    rw [e.apply_symm_apply, Pi.single_eq_same, hy]
  · exact (Algebra.TensorProduct.piRight M M' M' fun i ↦ N i).trans
      ((AlgEquiv.piCongrRight fun i ↦ (hNe i).some).trans e.symm)

end SectionConjecture.Standard
