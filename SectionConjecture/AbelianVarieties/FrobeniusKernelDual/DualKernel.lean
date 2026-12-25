import Mathlib.AlgebraicGeometry.Noetherian
import OAI.AlgebraicGeometry.AbelianScheme.CartierDuality.PicardMonomorphism
import OAI.AlgebraicGeometry.AbelianScheme.FrobeniusKernel.CharacterPicard
import OAI.AlgebraicGeometry.CartierDuality.PolarizedTorsion
import OAI.AlgebraicGeometry.Picard.Homomorphisms.UnbundledDualGroupComparison

/-!
# Annihilators of kernels of dual isogenies

Draft §2, proof of Lemma 2.2 (`intnorms.tex`, lines 117–122). To transfer an annihilator
of the dual kernel to the original kernel we need only the injection of the character
sheaf into the dual kernel. Descent of the character line gives the map, and evaluation
into the Cartier bidual detects triviality of a point.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped MonObj CategoryTheory.Obj
open OAI.AlgebraicGeometry.AbelianScheme.CartierDuality
open OAI.AlgebraicGeometry.CartierDuality.PolarizedTorsion.Construction
  (cartierDualGroupRepresentation cartierDualGroupScheme cartierBidualEvaluation_isIso_affine)
open OAI.AlgebraicGeometry.AbelianScheme.FrobeniusKernel.CharacterPicard.Construction
open OAI.AlgebraicGeometry.Picard.Homomorphisms
open UnbundledDualData.Construction.UnbundledPicard (DualData)
open UnbundledDualPullback.Construction.UnbundledPicard
open Kernel.Construction (kernelScheme kernelInclusion kernelScheme_finiteLocallyFree
  kernelScheme_universal)
open CharacterSheaf.Construction.Schemes (characterSheaf)
open ParameterizedCharacterProducts.Construction.KernelCharacters
open ParameterizedCharacterLines.Construction.KernelCharacters (parameterCharacterDualPoint)
open PicardMonomorphism.Construction.KernelCharacters (parameterCharacterPicardHom_injective)
open UnbundledDualGroupComparison.Construction.UnbundledPicard

namespace SectionConjecture.AV

/-- Cartier biduality transfers annihilation of all characters to annihilation of the
finite commutative group scheme itself, as used in the proof of Draft Lemma 2.2
(`intnorms.tex`, lines 117–122). -/
theorem pow_eq_one_of_character_pow_eq_one {k : Type} [Field k]
    (K : Over (Spec (.of k))) [GrpObj K] [IsCommMonObj K] [IsFinite K.hom] [Flat K.hom]
    (n : ℕ)
    (h : ∀ (T : Over (Spec (.of k)))
      (χ : (CharacterSheaf.Construction.Schemes.characterSheaf (Spec (.of k))
        (Grp.mk K)).obj.obj (.op T)), χ ^ n = 1)
    (T : Over (Spec (.of k))) (x : T ⟶ K) : x ^ n = 1 := by
  let G := Grp.mk K
  let D := cartierDualGroupRepresentation (Spec (.of k)) G
  let E := cartierDualGroupRepresentation (Spec (.of k)) (cartierDualGroupScheme (Spec (.of k)) G)
  have : IsIso (D.bidualEvaluation E) := cartierBidualEvaluation_isIso_affine (.of k) G
  have hd (V : Over (Spec (.of k))) (d : V ⟶ D.dual.X) : d ^ n = 1 := by
    apply (D.sectionEquiv V).injective
    rw [map_pow, map_one]
    exact h V (D.sectionEquiv V d)
  apply (cancel_mono (D.bidualEvaluation E).hom.hom).mp
  apply (E.sectionEquiv T).injective
  simp only [D.bidualEvaluation_character, D.evaluationCharacter_one]
  apply NatTrans.ext
  funext U
  apply GrpCat.hom_ext
  apply MonoidHom.ext
  intro d
  let value := Evaluation.Construction.CharacterEvaluation.value (D.sectionEquiv U.unop.left d)
  let eval := ((D.evaluationCharacter T x).app U).hom
  change value (U.unop.hom ≫ x ^ n) = 1
  rw [MonObj.comp_pow]
  exact (map_pow value (U.unop.hom ≫ x) n).trans ((map_pow eval d n).symm.trans
    ((congrArg eval (hd U.unop.left d)).trans (map_one eval)))

universe u

/-- The descended line of a kernel character pulls back to the trivial line, so the
associated dual point lies in the dual kernel (draft §2, `intnorms.tex`, lines 113–122). -/
theorem parameterCharacterDualPoint_comp_dualPicardPullback
    {S : Scheme.{u}} {A B : Over S} [GrpObj A] [GrpObj B]
    (f : A ⟶ B) [IsMonHom f] [IsAffineHom f.left] [Flat f.left] [Surjective f.left]
    [LocallyOfFinitePresentation f.left] (D : DualData A) (E : DualData B) (T : Over S)
    (χ : (CharacterSheaf.Construction.Schemes.characterSheaf S
      (Grp.mk (Kernel.Construction.kernelScheme f))).obj.obj (.op T)) :
    parameterCharacterDualPoint f T χ E ≫ dualPicardPullback D E f = 1 := by
  have hχ : E.representable.homEquiv (parameterCharacterDualPoint f T χ E) =
      parameterCharacterPicardHom f T χ := E.representable.homEquiv.apply_symm_apply _
  apply D.representable.homEquiv.injective
  rw [dualPicardPullback_representation, hχ, D.origin]
  exact parameterCharacterPicardHom_pullback f T χ

section Duality

variable {k : Type} [Field k] [IsAlgClosed k]
    {A B : Over (Spec (.of k))} [GrpObj A] [GrpObj B] [IsCommMonObj A] [IsCommMonObj B]
    [IsProper A.hom] [Smooth A.hom] [GeometricallyConnected A.hom]
    (D : DualData A) (E : DualData B) (f : A ⟶ B) [IsMonHom f]
    [IsFinite f.left] [Flat f.left] [Surjective f.left] [LocallyOfFinitePresentation f.left]

omit [IsProper A.hom] [Smooth A.hom] [GeometricallyConnected A.hom]
    [IsCommMonObj A] [IsCommMonObj B] in
/-- The character line respects powers for the given group law on the dual. -/
theorem parameterCharacterDualPoint_pow (T : Over (Spec (.of k)))
    (χ : (characterSheaf _ (Grp.mk (kernelScheme f))).obj.obj (.op T)) (n : ℕ) :
    parameterCharacterDualPoint f T (χ ^ n) E = (parameterCharacterDualPoint f T χ E) ^ n := by
  have h :
      letI := UnbundledDualGroup.Construction.UnbundledPicard.dualPicardGroup E
      parameterCharacterDualPoint f T (χ ^ n) E = (parameterCharacterDualPoint f T χ E) ^ n := by
    let := UnbundledDualGroup.Construction.UnbundledPicard.dualPicardGroup E
    exact map_pow (parameterCharacterDualPointHom f T E) χ n
  rw [dualPicardGroup_eq_given E] at h
  exact h

/-- An integer annihilating the kernel of the dual isogeny annihilates the original
kernel. It suffices to embed its Cartier characters in the dual kernel. -/
theorem pow_eq_one_of_dual_kernel (m : ℕ)
    (h : ∀ (T : Over (Spec (.of k))) (x : T ⟶ E.abelian),
      x ≫ dualPicardPullback D E f = 1 → x ^ m = 1)
    (T : Over (Spec (.of k))) (x : T ⟶ A) (hx : x ≫ f = 1) : x ^ m = 1 := by
  have hfin := kernelScheme_finiteLocallyFree f ⟨inferInstance, inferInstance, inferInstance⟩
  have : IsFinite (kernelScheme f).hom := hfin.1
  have : Flat (kernelScheme f).hom := hfin.2.1
  obtain ⟨y, hy, -⟩ := (kernelScheme_universal f T x).mp hx
  have hym : y ^ m = 1 := by
    refine pow_eq_one_of_character_pow_eq_one (kernelScheme f) m ?_ T y
    intro U χ
    have hc := h U (parameterCharacterDualPoint f U χ E)
      (parameterCharacterDualPoint_comp_dualPicardPullback f D E U χ)
    rw [← parameterCharacterDualPoint_pow E f] at hc
    apply parameterCharacterPicardHom_injective f U
    rw [map_one]
    have h' := congrArg E.representable.homEquiv hc
    rw [E.origin,
      UnbundledGroup.Construction.UnbundledPicard.trivialHomogeneousPicardClass_eq_one] at h'
    exact (E.representable.homEquiv.apply_symm_apply
      (parameterCharacterPicardHom f U (χ ^ m))).symm.trans h'
  rw [← hy, ← MonObj.pow_comp, hym, MonObj.one_comp]

end Duality

end SectionConjecture.AV
