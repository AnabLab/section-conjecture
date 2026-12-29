import SectionConjecture.Standard.IdeleClassFormation.SourceFormation

/-!
# Evaluation on idèles over the absolute Galois group

The invariant of a class represented by restricted idèles is the sum of the
local invariants of their image over the absolute Galois group. This statement
uses the localizations of TauCeti, with all finite and infinite places included.
-/

noncomputable section

namespace SectionConjecture.Standard

open CategoryTheory Abelian NumberField PartI DiscreteMod QuotientLayer TauCeti
  TauCeti.ContCohomology TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [NumberField K]

local notation "Γ" => AbsoluteGaloisGroup K
local notation "J" => ClassFieldTheory.IdeleCoeff K
local notation "C" => IdeleClassCoeff K
local notation "eJ" => ideleCoeffEquivIdeleFormation K
local notation "heJ" => ideleCoeffEquivIdeleFormation_smul K
local notation "eC" => ideleClassCoeffEquivGlobalFormation K
local notation "heC" => ideleClassCoeffEquivGlobalFormation_smul K

/-- The map from idèles to classes on explicit continuous cohomology. -/
def ideleClassMapTwo (U : OpenSubgroup Γ) :
    H2 U.toSubgroup J →+ H2 U.toSubgroup C :=
  explicitMap2 U.toSubgroup J U.toSubgroup C (ContinuousMonoidHom.id _)
    (ideleClassMk K).toAddMonoidHom continuous_of_discreteTopology
    (fun g m ↦ map_smul (ideleClassMk K) g.val m)

private theorem inv_layer (L : NormalLayer Γ) (y : L.H (ideleFormation K) 2) :
    continuousInv (globalClassFormation K) eC heC L.ground
      (ideleClassMapTwo K L.ground (L.explicitInfl2 eJ heJ y)) = ideleSumLocalInv K L y := by
  have hmap : ideleClassMapTwo K L.ground (L.explicitInfl2 eJ heJ y) =
      L.explicitInfl2 eC heC (ideleToClassH2 K L y) :=
    (L.explicitInfl2_map_repMap (F := ideleFormation K) (F' := globalFormation K) eJ heJ eC heC
      (ideleClassHom K) (ideleClassMk K)
      (ideleClassHom_hom_apply K) y).symm
  refine (congrArg (continuousInv (globalClassFormation K) eC heC L.ground) hmap).trans ?_
  refine (continuousInv_infl (globalClassFormation K) eC heC L (ideleToClassH2 K L y)).trans ?_
  exact (DFunLike.congr_fun (globalClassFormation_inv L) _).trans
    (globalInv_ideleToClassH2 L y)

/-- The continuous invariant takes the class of an idèle to the sum of the
local invariants of its corestriction. -/
theorem continuousInv_ideleClassMapTwo (U : OpenSubgroup Γ) (x : H2 U.toSubgroup J) :
    continuousInv (globalClassFormation K) eC heC U (ideleClassMapTwo K U x) =
      sumLocalInv K (ideleLocalization K (explicitCor2 Γ J U.toSubgroup U.isOpen x)) := by
  obtain ⟨L, h, y, _, hy⟩ := exists_layer_inflation (F := ideleFormation K)
    eJ heJ (le_refl U) x
  subst U
  rw [restrictTwo_self] at hy
  subst x
  refine (inv_layer K L y).trans ((ideleSumLocalInv_apply K L y).trans ?_)
  exact congrArg (fun z ↦ sumLocalInv K (ideleLocalization K z))
    (ideleLayerCorInfl_apply K L y)

variable (S : Finset ℕ)
local notation "G" => GalS K (SeparableClosure K) S
local notation "Nₛ" => ramKernel K (SeparableClosure K) S
local notation "q" => ContinuousMonoidHom.quotientMk Nₛ
local notation "T" => placesAboveS K S
local notation "B" => restrictedIdeles (S : Set ℕ) T
local notation "M" => FixedPoints.addSubgroup Nₛ C
local notation "X" => restrictedSequence K S
local notation "U₀" => ground q (⊤ : Subgroup G) isOpen_univ

/-- Forget the restriction away from S, viewing a restricted idèle as an idèle
of the separable closure. -/
def restrictedInclusion : B →+ J :=
  (FixedPoints.addSubgroup Nₛ J).subtype.comp (B).subtype

/-- Pull back restricted idèle cohomology to the absolute Galois group. -/
def absoluteIdeleMap : H2 G B →+ H2 Γ J :=
  explicitMap2 G B Γ J q (restrictedInclusion K S) continuous_of_discreteTopology
    (fun _ _ ↦ rfl)

omit [NumberField K] in
private theorem ground_top : (U₀).toSubgroup = ⊤ := by
  exact Subgroup.comap_top _

private theorem cor_res_top (x : H2 Γ J) :
    explicitCor2 Γ J (U₀).toSubgroup (U₀).isOpen (explicitRes2 Γ J (U₀).toSubgroup x) = x := by
  rw [explicitCor2_comp_res2, ground_top, Subgroup.index_top, one_smul]

section

variable [ContinuousSMul (GalS K (SeparableClosure K) S)
  (FixedPoints.addSubgroup (ramKernel K (SeparableClosure K) S) (IdeleClassCoeff K))]

private def classAtTop : H2 G B →+ H2 (⊤ : Subgroup G) M :=
  explicitMap2 G B (⊤ : Subgroup G) M (subgroupIncl ⊤)
    (restrictedIdeleClassMk (S : Set ℕ) T) continuous_of_discreteTopology
    (fun g m ↦ (restrictedIdeleShortExact (S : Set ℕ) T).proj_equivariant g.val m)

private theorem pullback_classAtTop (x : H2 G B) :
    (classCoefficients K S).pullback eC ⊤ isOpen_univ heC (classAtTop K S x) =
      ideleClassMapTwo K (U₀) (explicitRes2 Γ J (U₀).toSubgroup (absoluteIdeleMap K S x)) := by
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    simp only [FixedCoefficients.pullback, classAtTop, ideleClassMapTwo,
      absoluteIdeleMap, explicitRes2_eq_explicitMap2]
    refine congrArg _ (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
    simp only [cocyclesMap2_apply]
    rfl

private theorem ext_classAtTop (c : ExtComparison G) (x : Ext (trivialZ G) (X).X₂ 2) :
    toExplicit M (⊤ : OpenSubgroup G)
        (resExt (subgroupIncl ⊤) (X).X₃ 2 (x.comp (Ext.mk₀ (X).g) (add_zero 2))) =
      classAtTop K S (extToExplicitTwo B c x) := by
  refine (congrArg (toExplicit M (⊤ : OpenSubgroup G))
    (resExt_comp_mk₀ (subgroupIncl ⊤) (X).g 2 x)).trans ?_
  exact extToExplicitTwo_map B c (comparison (⊤ : OpenSubgroup G)) (subgroupIncl ⊤)
    (restrictedIdeleClassMk (S : Set ℕ) T)
    (fun g m ↦ (restrictedIdeleShortExact (S : Set ℕ) T).proj_equivariant g.val m) x

end

/-- Evaluate the invariant on restricted idèles using the absolute localizations.
The comparison with continuous cohomology can be chosen arbitrarily. -/
theorem invTop_restrictedInvariant (c : ExtComparison G) (x : Ext (trivialZ G) (X).X₂ 2) :
    invTop (restrictedInvariant K S) (x.comp (Ext.mk₀ (X).g) (add_zero 2)) =
      sumLocalInv K (ideleLocalization K (absoluteIdeleMap K S (extToExplicitTwo B c x))) := by
  have := continuousSMul_quotient_fixedPoints_addSubgroup Nₛ C
  let y := resExt (subgroupIncl ⊤) (X).X₃ 2 (x.comp (Ext.mk₀ (X).g) (add_zero 2))
  refine ((classCoefficients K S).extInv_eq (globalClassFormation K) eC heC ⊤
    isOpen_univ y).trans ?_
  let z := extToExplicitTwo B c x
  refine (congrArg ((classCoefficients K S).inv (globalClassFormation K) eC ⊤ isOpen_univ heC)
    (ext_classAtTop K S c x)).trans ?_
  refine (congrArg (continuousInv (globalClassFormation K) eC heC (U₀))
    (pullback_classAtTop K S z)).trans ?_
  refine (continuousInv_ideleClassMapTwo K (U₀)
    (explicitRes2 Γ J (U₀).toSubgroup (absoluteIdeleMap K S z))).trans ?_
  exact congrArg (fun a ↦ sumLocalInv K (ideleLocalization K a))
    (cor_res_top K S (absoluteIdeleMap K S z))

/-- Evaluation on the S-idèle class of a projection uses the same absolute sum. -/
theorem invTop_ideleClassesSInvariant_projection (c : ExtComparison G)
    (x : Ext (trivialZ G) (X).X₂ 2) :
    invTop (ideleClassesSInvariant K S)
      ((x.comp (Ext.mk₀ (projectionSequence K S).g) (add_zero 2)).comp
        (Ext.mk₀ (ideleShortComplexS K (SeparableClosure K) S).g) (add_zero 2)) =
      sumLocalInv K (ideleLocalization K (absoluteIdeleMap K S (extToExplicitTwo B c x))) :=
  (invTop_transportInvariant_projection K S (restrictedInvariant K S) x).trans
    (invTop_restrictedInvariant K S c x)

end SectionConjecture.Standard
