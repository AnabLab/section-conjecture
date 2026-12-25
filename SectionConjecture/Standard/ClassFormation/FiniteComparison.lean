import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic
import TauCeti.Algebra.Category.ModuleCat.Topology.Homology
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution

/-! # Continuous cohomology on a discrete group -/

noncomputable section

namespace SectionConjecture.Standard.FiniteComparison

open CategoryTheory TopRep

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G]

private def uncurry (X : TopRep.{u} k G) :
    (n : ℕ) → (resolutionX X n).V ≃ₗ[k] ((Fin n → G) → X.V)
  | 0 => {
      toFun := fun x _ => x
      invFun := fun f => f Fin.elim0
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun s => congrArg f (Subsingleton.elim _ s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  | n + 1 => {
      toFun := fun F s => uncurry X n (F (s 0)) (Fin.tail s)
      invFun := fun f => ⟨fun g => (uncurry X n).symm (fun s => f (Fin.cons g s)),
        continuous_of_discreteTopology⟩
      left_inv := fun F => ContinuousMap.ext fun g => by
        change (uncurry X n).symm (fun s => uncurry X n (F g) s) = F g
        exact (uncurry X n).symm_apply_apply _
      right_inv := fun f => funext fun s => by
        change uncurry X n ((uncurry X n).symm (fun t => f (Fin.cons (s 0) t)))
          (Fin.tail s) = f s
        rw [LinearEquiv.apply_symm_apply, Fin.cons_self_tail]
      map_add' := fun F F' => funext fun s => by
        change uncurry X n (F (s 0) + F' (s 0)) (Fin.tail s) = _
        rw [map_add]
        rfl
      map_smul' := fun r F => funext fun s => by
        change uncurry X n (r • F (s 0)) (Fin.tail s) = _
        rw [map_smul]
        rfl }

private theorem uncurry_succ (X : TopRep.{u} k G) (n : ℕ) (F : (resolutionX X (n + 1)).V)
    (s : Fin (n + 1) → G) :
    uncurry X (n + 1) F s = uncurry X n (F (s 0)) (Fin.tail s) := rfl

private theorem uncurry_smul_tuple (X : TopRep.{u} k G) (n : ℕ) (g : G) (F : (resolutionX X n).V)
    (s : Fin n → G) : uncurry X n ((resolutionX X n).ρ g F) (g • s) = X.ρ g (uncurry X n F s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [uncurry_succ, uncurry_succ, resolutionX_succ_ρ_apply_apply]
    change uncurry X n ((resolutionX X n).ρ g (F (g⁻¹ * (g * s 0))))
      (g • Fin.tail s) = _
    rw [inv_mul_cancel_left]
    exact ih _ _

private theorem uncurry_d (X : TopRep.{u} k G) (n : ℕ)
    (F : (resolutionX X n).V) (s : Fin (n + 1) → G) :
    uncurry X (n + 1) ((d X n).hom F) s =
      ∑ i : Fin (n + 1), (-1 : k) ^ (i : ℕ) • uncurry X n F (s ∘ i.succAbove) := by
  induction n with
  | zero => simp [uncurry, d_zero]
  | succ n ih =>
    rw [uncurry_succ, hom_d_succ_apply_apply, map_sub, Pi.sub_apply, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← neg_smul, Fin.val_succ, pow_succ, mul_neg_one]
    rw [uncurry_succ]
    simp only [Function.comp_apply, Fin.succ_succAbove_zero]
    apply congrArg (fun t => (-((-1 : k) ^ (i : ℕ))) • uncurry X n (F (s 0)) t)
    funext j
    exact congrArg s (Fin.succ_succAbove_succ i j).symm

/-- The algebraic representation obtained by forgetting the coefficient topology. -/
abbrev underlyingRep (X : TopRep.{u} k G) : Rep.{u} k G := Rep.of X.ρ.toRepresentation

private abbrev tupleRep (k G : Type u) [CommRing k] [Group G] (n : ℕ) :=
  Rep.ofMulAction k G (Fin (n + 1) → G)

private def evalLinear (X : TopRep.{u} k G) (n : ℕ) (F : (homogeneousCochains X).X n) :
    (tupleRep k G n).V →ₗ[k] X.V :=
  Finsupp.lift X.V k (Fin (n + 1) → G) (uncurry X (n + 1) F.val) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

private theorem evalLinear_single (X : TopRep.{u} k G) (n : ℕ)
    (F : (homogeneousCochains X).X n) (s : Fin (n + 1) → G) :
    evalLinear X n F (.single s 1) = uncurry X (n + 1) F.val s := by
  simp [evalLinear, Finsupp.lift_apply]

private def cochainHom (X : TopRep.{u} k G) (n : ℕ) (F : (homogeneousCochains X).X n) :
    tupleRep k G n ⟶ underlyingRep X :=
  Rep.ofHom ⟨evalLinear X n F, fun g => MonoidAlgebra.lhom_ext' fun s => LinearMap.ext_ring <| by
    change evalLinear X n F
        (Representation.ofMulAction k G (Fin (n + 1) → G) g (.single s 1)) =
      X.ρ g (evalLinear X n F (.single s 1))
    rw [Representation.ofMulAction_single, evalLinear_single, evalLinear_single]
    simpa only [F.property g] using uncurry_smul_tuple X (n + 1) g F.val s⟩

private theorem cochainHom_single (X : TopRep.{u} k G) (n : ℕ)
    (F : (homogeneousCochains X).X n) (s : Fin (n + 1) → G) :
    (cochainHom X n F).hom (.single s 1) = uncurry X (n + 1) F.val s :=
  evalLinear_single X n F s

omit [TopologicalSpace k] [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] in
private theorem hom_ext_single {A : Rep.{u} k G} {n : ℕ}
    {f f' : tupleRep k G n ⟶ A}
    (h : ∀ s : Fin (n + 1) → G, f.hom (.single s 1) = f'.hom (.single s 1)) : f = f' :=
  Rep.hom_ext <| Representation.IntertwiningMap.toLinearMap_injective _ _ <|
    MonoidAlgebra.lhom_ext' fun s => LinearMap.ext_ring (h s)

private def cochainEquiv (X : TopRep.{u} k G) (n : ℕ) :
    (homogeneousCochains X).X n ≃ₗ[k] (tupleRep k G n ⟶ underlyingRep X) where
  toFun := cochainHom X n
  invFun := fun F => ⟨(uncurry X (n + 1)).symm (fun s => F.hom (.single s 1)), fun g => by
    let x := (uncurry X (n + 1)).symm (fun s => F.hom (.single s 1))
    change (resolutionX X (n + 1)).ρ g x = x
    apply (uncurry X (n + 1)).injective
    ext s
    obtain ⟨t, rfl⟩ := (MulAction.surjective g : Function.Surjective (fun t : Fin (n + 1) → G => g • t)) s
    rw [uncurry_smul_tuple]
    dsimp only [x]
    simp only [LinearEquiv.apply_symm_apply]
    rw [← Representation.ofMulAction_single]
    exact (Rep.hom_comm_apply F g _).symm⟩
  left_inv := fun F => Subtype.ext <| by
    change (uncurry X (n + 1)).symm (fun s => (cochainHom X n F).hom (.single s 1)) = F.val
    exact (congrArg (uncurry X (n + 1)).symm (funext (cochainHom_single X n F))).trans
      ((uncurry X (n + 1)).symm_apply_apply _)
  right_inv := fun F => hom_ext_single fun s => by
    rw [cochainHom_single]
    exact congrFun ((uncurry X (n + 1)).apply_symm_apply _) s
  map_add' := fun F F' => hom_ext_single fun s => by
    change (cochainHom X n (F + F')).hom (.single s 1) =
      (cochainHom X n F).hom (.single s 1) + (cochainHom X n F').hom (.single s 1)
    rw [cochainHom_single X n (F + F') s, cochainHom_single X n F s, cochainHom_single X n F' s]
    change uncurry X (n + 1) (F.val + F'.val) s = _
    rw [map_add]
    rfl
  map_smul' := fun r F => hom_ext_single fun s => by
    change (cochainHom X n (r • F)).hom (.single s 1) = r • (cochainHom X n F).hom (.single s 1)
    rw [cochainHom_single X n (r • F) s, cochainHom_single X n F s]
    change uncurry X (n + 1) (r • F.val) s = _
    rw [map_smul]
    rfl

local notation "U" => forget₂ (TopModuleCat k) (ModuleCat k)

/-- The homogeneous cochain comparison over a discrete group, in every degree. -/
def cochainIso (X : TopRep.{u} k G) :
    ((U).mapHomologicalComplex _).obj (homogeneousCochains X) ≅
      (Rep.standardComplex k G).linearYonedaObj k (underlyingRep X) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n => (cochainEquiv X n).toModuleIso) ?_
  rintro n _ (rfl : n + 1 = _)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro F
  apply hom_ext_single
  intro (s : Fin (n + 2) → G)
  symm
  change (cochainHom X (n+1) (((homogeneousCochains X).d n (n + 1)).hom F)).hom (.single s 1) =
    (cochainHom X n F).hom (((Rep.standardComplex k G).d (n + 1) n).hom (.single s 1))
  have hd : ((Rep.standardComplex k G).d (n + 1) n).hom (.single s 1) =
      Rep.standardComplex.d k G (n + 1) (.single s 1) :=
    Rep.standardComplex.d_apply (f := .single s 1)
  rw [cochainHom_single, homogeneousCochains.d_apply, uncurry_d, hd,
    Rep.standardComplex.d_of, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_one ((-1 : k) ^ _), ← smul_eq_mul, ← MonoidAlgebra.smul_single, map_smul,
    cochainHom_single, smul_eq_mul, mul_one]

private def ordinaryCochainIso (A : Rep.{u} k G) :
    (Rep.standardComplex k G).linearYonedaObj k A ≅ groupCohomology.inhomogeneousCochains A :=
  ((HomologicalComplex.unopFunctor _ _).mapIso
    ((((linearYoneda k (Rep k G)).obj A).rightOp.mapHomologicalComplex _).mapIso
      (Rep.barComplex.isoStandardComplex k G)).op) ≪≫
    (groupCohomology.inhomogeneousCochainsIso A).symm

/-- The algebraic morphism obtained by forgetting continuity. -/
def underlyingMap {X Y : TopRep.{u} k G} (f : X ⟶ Y) : underlyingRep X ⟶ underlyingRep Y :=
  Rep.ofHom ⟨f.hom.toContinuousLinearMap.toLinearMap, fun g => LinearMap.ext fun x => by
    exact congrFun (congrArg DFunLike.coe (f.hom.isIntertwining' g)) x⟩

private abbrev continuousMap {X Y : TopRep.{u} k G} (f : X ⟶ Y) :
    homogeneousCochains X ⟶ homogeneousCochains Y :=
  _root_.ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) f

private theorem uncurry_map {X Y : TopRep.{u} k G} (f : X ⟶ Y) (n : ℕ)
    (F : (resolutionX X n).V) (s : Fin n → G) :
    uncurry Y n (_root_.ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) f n F) s =
      f.hom (uncurry X n F s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact ih (F (s 0)) (Fin.tail s)

private theorem cochainHom_natural {X Y : TopRep.{u} k G} (f : X ⟶ Y) (n : ℕ)
    (F : (homogeneousCochains X).X n) :
    cochainHom Y n ((continuousMap f).f n F) = cochainHom X n F ≫ underlyingMap f := by
  apply hom_ext_single
  intro s
  change (cochainHom Y n ((continuousMap f).f n F)).hom (.single s 1) =
    f.hom ((cochainHom X n F).hom (.single s 1))
  rw [cochainHom_single Y n _ s, cochainHom_single X n F s]
  exact uncurry_map f _ _ _

/-- The comparison expressed in the ordinary inhomogeneous cochain complex. -/
def compareCochains (X : TopRep.{u} k G) :
    ((U).mapHomologicalComplex _).obj (homogeneousCochains X) ≅
      groupCohomology.inhomogeneousCochains (underlyingRep X) :=
  cochainIso X ≪≫ ordinaryCochainIso (underlyingRep X)

/-- The cochain comparison commutes with coefficient maps. -/
theorem compareCochains_natural {X Y : TopRep.{u} k G} (f : X ⟶ Y) :
    ((U).mapHomologicalComplex _).map (continuousMap f) ≫ (compareCochains Y).hom =
      (compareCochains X).hom ≫ groupCohomology.cochainsMap (MonoidHom.id G) (underlyingMap f) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro F
  funext s
  let w := (Rep.diagonalSuccIsoFree k G n).inv.hom
    (Finsupp.single s (MonoidAlgebra.single 1 1))
  change (cochainHom Y n ((continuousMap f).f n F)).hom w = f.hom ((cochainHom X n F).hom w)
  rw [cochainHom_natural]
  rfl

/-- On a discrete group, continuous and ordinary cohomology agree over the same coefficient ring. -/
def discreteCohomologyEquiv (X : TopRep.{u} k G) (n : ℕ) :
    continuousCohomology n X ≃ₗ[k] groupCohomology (underlyingRep X) n :=
  ((((homogeneousCochains X).sc n).mapHomologyIso U).symm ≪≫
      HomologicalComplex.homologyMapIso (compareCochains X) n).toLinearEquiv

/-- Positive-degree Tate cohomology agrees with continuous cohomology on a finite discrete group. -/
def discreteTateEquiv [Fintype G] (X : TopRep.{u} k G) (n : ℕ) (hn : 0 < n) :
    continuousCohomology n X ≃ₗ[k] tateCohomology (underlyingRep X) (n : ℤ) := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  exact (discreteCohomologyEquiv X n).trans
    (((TateCohomology.isoGroupCohomology n).app (underlyingRep X)).symm.toLinearEquiv)

end SectionConjecture.Standard.FiniteComparison
