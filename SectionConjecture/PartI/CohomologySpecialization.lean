import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Cohomological specialization with change of coefficients -/

namespace SectionConjecture.PartI

open CategoryTheory CategoryTheory.Limits TopRep ContRepresentation

section Homology

variable {R S : Type} [Ring R] [Ring S] [TopologicalSpace R] [TopologicalSpace S]

private noncomputable def boundaryToKernel (A : ShortComplex (TopModuleCat R)) :
    A.X₁ ⟶ TopModuleCat.ker A.g :=
  (TopModuleCat.isLimitKer A.g).lift (KernelFork.ofι A.f A.zero)

private theorem boundaryToKernel_val (A : ShortComplex (TopModuleCat R)) (x : A.X₁) :
    (boundaryToKernel A x).val = A.f x := by
  exact ConcreteCategory.congr_hom ((TopModuleCat.isLimitKer A.g).fac
    (KernelFork.ofι A.f A.zero) WalkingParallelPair.zero) x

private noncomputable def quotientHomologyData (A : ShortComplex (TopModuleCat R)) :
    A.LeftHomologyData where
  K := TopModuleCat.ker A.g
  H := TopModuleCat.coker (boundaryToKernel A)
  i := TopModuleCat.kerι A.g
  π := TopModuleCat.cokerπ (boundaryToKernel A)
  wi := TopModuleCat.kerι_comp A.g
  hi := TopModuleCat.isLimitKer A.g
  wπ := TopModuleCat.comp_cokerπ _
  hπ := TopModuleCat.isColimitCoker _

private noncomputable def shortComplexHomologySpecialization
    (A : ShortComplex (TopModuleCat R)) (B : ShortComplex (TopModuleCat S))
    (σ : R →+* S) (f₁ : A.X₁ →ₛₗ[σ] B.X₁) (f₂ : A.X₂ →ₛₗ[σ] B.X₂)
    (f₃ : A.X₃ →ₛₗ[σ] B.X₃)
    (h₁ : ∀ x, f₂ (A.f x) = B.f (f₁ x)) (h₂ : ∀ x, f₃ (A.g x) = B.g (f₂ x)) :
    A.homology →ₛₗ[σ] B.homology := by
  let c : TopModuleCat.ker A.g →ₛₗ[σ] TopModuleCat.ker B.g :=
    (f₂.comp A.g.hom.ker.subtype).codRestrict B.g.hom.ker fun x ↦ by
      have hx : A.g x.val = 0 := x.prop
      change B.g (f₂ x.val) = 0
      rw [← h₂, hx, map_zero]
  let q : (quotientHomologyData A).H →ₛₗ[σ] (quotientHomologyData B).H :=
    Submodule.mapQ _ _ c (by
      rintro _ ⟨x, rfl⟩
      refine ⟨f₁ x, Subtype.ext ?_⟩
      change (boundaryToKernel B (f₁ x)).val = f₂ (boundaryToKernel A x).val
      rw [boundaryToKernel_val, boundaryToKernel_val, h₁])
  exact (quotientHomologyData B).homologyIso.inv.hom.toLinearMap.comp
    (q.comp (quotientHomologyData A).homologyIso.hom.hom.toLinearMap)

/-- The specialization on homology sends the class of a cycle to the class of any cycle lying
over its image. -/
private theorem shortComplexHomologySpecialization_π
    (A : ShortComplex (TopModuleCat R)) (B : ShortComplex (TopModuleCat S))
    (σ : R →+* S) (f₁ : A.X₁ →ₛₗ[σ] B.X₁) (f₂ : A.X₂ →ₛₗ[σ] B.X₂)
    (f₃ : A.X₃ →ₛₗ[σ] B.X₃)
    (h₁ : ∀ x, f₂ (A.f x) = B.f (f₁ x)) (h₂ : ∀ x, f₃ (A.g x) = B.g (f₂ x))
    (z : A.cycles) (z' : B.cycles) (hz : B.iCycles z' = f₂ (A.iCycles z)) :
    shortComplexHomologySpecialization A B σ f₁ f₂ f₃ h₁ h₂ (A.homologyπ z) =
      B.homologyπ z' := by
  have hA : (quotientHomologyData A).homologyIso.hom.hom (A.homologyπ.hom z) =
      (quotientHomologyData A).π.hom ((quotientHomologyData A).cyclesIso.hom.hom z) :=
    congrArg (fun φ ↦ φ.hom z) (quotientHomologyData A).homologyπ_comp_homologyIso_hom
  have hB : (quotientHomologyData B).homologyIso.inv.hom ((quotientHomologyData B).π.hom
      ((quotientHomologyData B).cyclesIso.hom.hom z')) = B.homologyπ.hom z' := by
    refine (congrArg (fun φ ↦ φ.hom ((quotientHomologyData B).cyclesIso.hom.hom z'))
      (quotientHomologyData B).π_comp_homologyIso_inv).trans ?_
    exact congrArg B.homologyπ.hom
      (congrArg (fun φ ↦ φ.hom z') (quotientHomologyData B).cyclesIso.hom_inv_id)
  have hiA : ((quotientHomologyData A).cyclesIso.hom.hom z).val = A.iCycles z :=
    congrArg (fun φ ↦ φ.hom z) (quotientHomologyData A).cyclesIso_hom_comp_i
  have hiB : ((quotientHomologyData B).cyclesIso.hom.hom z').val = B.iCycles z' :=
    congrArg (fun φ ↦ φ.hom z') (quotientHomologyData B).cyclesIso_hom_comp_i
  have hK : ((f₂.comp A.g.hom.ker.subtype).codRestrict B.g.hom.ker fun x ↦ by
        have hx : A.g x.val = 0 := x.prop
        change B.g (f₂ x.val) = 0
        rw [← h₂, hx, map_zero]) ((quotientHomologyData A).cyclesIso.hom.hom z) =
      (quotientHomologyData B).cyclesIso.hom.hom z' := by
    refine Subtype.ext ?_
    change f₂ ((quotientHomologyData A).cyclesIso.hom.hom z).val = _
    rw [hiA, hiB, hz]
  rw [← hB, ← hK]
  unfold shortComplexHomologySpecialization
  refine congrArg (quotientHomologyData B).homologyIso.inv.hom ?_
  let c : TopModuleCat.ker A.g →ₛₗ[σ] TopModuleCat.ker B.g :=
    (f₂.comp A.g.hom.ker.subtype).codRestrict B.g.hom.ker fun x ↦ by
      have hx : A.g x.val = 0 := x.prop
      change B.g (f₂ x.val) = 0
      rw [← h₂, hx, map_zero]
  let q : (quotientHomologyData A).H →ₛₗ[σ] (quotientHomologyData B).H :=
    Submodule.mapQ _ _ c (by
      rintro _ ⟨x, rfl⟩
      refine ⟨f₁ x, Subtype.ext ?_⟩
      change (boundaryToKernel B (f₁ x)).val = f₂ (boundaryToKernel A x).val
      rw [boundaryToKernel_val, boundaryToKernel_val, h₁])
  exact congrArg q hA

end Homology

section Cohomology

variable {R S G : Type} [CommRing R] [CommRing S] [Algebra R S]
  [TopologicalSpace R] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {X : TopRep R G} {Y : TopRep S G}

private def resolutionSpecialization (f : X →SL[algebraMap R S] Y) :
    (i : ℕ) → resolutionX X i →SL[algebraMap R S] resolutionX Y i
  | 0 => f
  | i + 1 =>
    { toFun := fun x ↦ (resolutionSpecialization f i : C(_, _)).comp x
      map_add' := fun x y ↦ ContinuousMap.ext fun g ↦ map_add (resolutionSpecialization f i)
        (x g) (y g)
      map_smul' := fun r x ↦ ContinuousMap.ext fun g ↦
        (resolutionSpecialization f i).map_smulₛₗ r (x g)
      cont := ContinuousMap.continuous_postcomp _ }

private theorem resolutionSpecialization_equivariant (f : X →SL[algebraMap R S] Y)
    (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (i : ℕ) (g : G) (x : resolutionX X i) :
    resolutionSpecialization f i ((resolutionX X i).ρ g x) =
      (resolutionX Y i).ρ g (resolutionSpecialization f i x) := by
  induction i with
  | zero => exact hf g x
  | succ i ih =>
    apply ContinuousMap.ext
    intro a
    exact ih (x (g⁻¹ * a))

private theorem resolutionSpecialization_comm_d (f : X →SL[algebraMap R S] Y) (i : ℕ)
    (x : resolutionX X i) :
    resolutionSpecialization f (i + 1) ((d X i).hom x) =
      (d Y i).hom (resolutionSpecialization f i x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [hom_d_succ, ContIntertwiningMap.sub_apply, map_sub]
    congr 1
    apply ContinuousMap.ext
    intro g
    exact ih (x g)

private def cochainsSpecialization (f : X →SL[algebraMap R S] Y)
    (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (i : ℕ) :
    (homogeneousCochains X).X i →ₛₗ[algebraMap R S] (homogeneousCochains Y).X i where
  toFun x := ⟨resolutionSpecialization f (i + 1) x.val, fun g ↦ by
    rw [← resolutionSpecialization_equivariant f hf, x.prop g]⟩
  map_add' x y := Subtype.ext (map_add (resolutionSpecialization f (i + 1)) x.val y.val)
  map_smul' a x := Subtype.ext ((resolutionSpecialization f (i + 1)).map_smulₛₗ a x.val)

private theorem cochainsSpecialization_comm_d (f : X →SL[algebraMap R S] Y)
    (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (i j : ℕ)
    (x : (homogeneousCochains X).X i) :
    cochainsSpecialization f hf j ((homogeneousCochains X).d i j x) =
      (homogeneousCochains Y).d i j (cochainsSpecialization f hf i x) := by
  by_cases h : i + 1 = j
  · subst j
    apply Subtype.ext
    change resolutionSpecialization f (i + 2)
        (((homogeneousCochains X).d i (i + 1)).hom x).val =
      (((homogeneousCochains Y).d i (i + 1)).hom (cochainsSpecialization f hf i x)).val
    rw [homogeneousCochains.d_apply, homogeneousCochains.d_apply]
    exact resolutionSpecialization_comm_d f (i + 1) x.val
  · rw [(homogeneousCochains X).shape i j h, (homogeneousCochains Y).shape i j h]
    simp

/-- An equivariant continuous semilinear coefficient map induces a semilinear map on continuous
cohomology. It postcomposes homogeneous cochains with the coefficient map and passes to classes. -/
noncomputable def cohomologySpecialization (f : X →SL[algebraMap R S] Y)
    (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (i : ℕ) :
    continuousCohomology i X →ₛₗ[algebraMap R S] continuousCohomology i Y :=
  shortComplexHomologySpecialization ((homogeneousCochains X).sc i)
    ((homogeneousCochains Y).sc i) (algebraMap R S)
    (cochainsSpecialization f hf _) (cochainsSpecialization f hf i)
    (cochainsSpecialization f hf _) (cochainsSpecialization_comm_d f hf _ i)
    (cochainsSpecialization_comm_d f hf i _)

/-- The target cohomology modulo the scalar span of the specialized classes. -/
abbrev CohomologySpecializationQuotient (f : X →SL[algebraMap R S] Y)
    (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (i : ℕ) :=
  continuousCohomology i Y ⧸ Submodule.span S (Set.range (cohomologySpecialization f hf i))

/-- The codimension of the scalar span of the specialized cohomology. For the finite-dimensional
quotient this is its dimension over the target coefficient ring. -/
noncomputable def cohomologySpecializationCodim (f : X →SL[algebraMap R S] Y)
    (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (i : ℕ) : ℕ :=
  Module.finrank S (CohomologySpecializationQuotient f hf i)

end Cohomology

section CochainLevel

/-! ### The specialization on cochains and cocycles

Public descriptions of `cohomologySpecialization` on homogeneous cochains, for comparisons with
other maps on cohomology (restriction, coefficient maps, cup products). -/

variable {R S G : Type} [CommRing R] [CommRing S] [Algebra R S]
  [TopologicalSpace R] [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {X : TopRep R G} {Y : TopRep S G}

/-- Postcomposition with a continuous semilinear coefficient map on the terms of the coinduced
resolution. -/
def resolutionSpec (f : X →SL[algebraMap R S] Y) (i : ℕ) :
    resolutionX X i →SL[algebraMap R S] resolutionX Y i :=
  resolutionSpecialization f i

/-- In degree zero the specialization is the coefficient map. -/
theorem resolutionSpec_zero_apply (f : X →SL[algebraMap R S] Y) (x : resolutionX X 0) :
    resolutionSpec f 0 x = f x :=
  rfl

/-- In positive degree the specialization acts on values. -/
theorem resolutionSpec_succ_apply (f : X →SL[algebraMap R S] Y) (i : ℕ)
    (x : resolutionX X (i + 1)) (g : G) :
    (resolutionSpec f (i + 1) x : C(G, resolutionX Y i)) g =
      resolutionSpec f i ((x : C(G, resolutionX X i)) g) :=
  rfl

/-- The specialization on homogeneous cochains. -/
def cochainSpec (f : X →SL[algebraMap R S] Y) (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x))
    (i : ℕ) : (homogeneousCochains X).X i →ₛₗ[algebraMap R S] (homogeneousCochains Y).X i :=
  cochainsSpecialization f hf i

/-- The specialization of a homogeneous cochain, as an element of the resolution. -/
theorem coe_cochainSpec (f : X →SL[algebraMap R S] Y) (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x))
    (i : ℕ) (x : (homogeneousCochains X).X i) :
    (cochainSpec f hf i x).val = resolutionSpec f (i + 1) x.val :=
  rfl

/-- The specialization on cocycles. -/
noncomputable def cocyclesSpecialization (f : X →SL[algebraMap R S] Y)
    (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (n : ℕ) :
    ContinuousCohomology.cocycles X n →ₛₗ[algebraMap R S] ContinuousCohomology.cocycles Y n :=
  let A := (homogeneousCochains X).sc n
  let B := (homogeneousCochains Y).sc n
  let c : TopModuleCat.ker A.g →ₛₗ[algebraMap R S] TopModuleCat.ker B.g :=
    ((cochainsSpecialization f hf n).comp A.g.hom.ker.subtype).codRestrict B.g.hom.ker
      fun x ↦ by
        have hx : A.g x.val = 0 := x.prop
        exact (cochainsSpecialization_comm_d f hf n _ x.val).symm.trans
          ((congrArg _ hx).trans (map_zero _))
  (quotientHomologyData B).cyclesIso.inv.hom.toLinearMap.comp
    (c.comp (quotientHomologyData A).cyclesIso.hom.hom.toLinearMap)

/-- The underlying cochain of the specialization of a cocycle. -/
theorem iCycles_cocyclesSpecialization (f : X →SL[algebraMap R S] Y)
    (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (n : ℕ) (z : ContinuousCohomology.cocycles X n) :
    (homogeneousCochains Y).iCycles n (cocyclesSpecialization f hf n z) =
      cochainSpec f hf n ((homogeneousCochains X).iCycles n z) := by
  have hB := ConcreteCategory.congr_hom
    (quotientHomologyData ((homogeneousCochains Y).sc n)).cyclesIso_inv_comp_iCycles
    (((cochainsSpecialization f hf n).comp
      ((homogeneousCochains X).sc n).g.hom.ker.subtype).codRestrict
      ((homogeneousCochains Y).sc n).g.hom.ker (fun x ↦ by
        have hx : ((homogeneousCochains X).sc n).g x.val = 0 := x.prop
        exact (cochainsSpecialization_comm_d f hf n _ x.val).symm.trans
          ((congrArg _ hx).trans (map_zero _)))
      ((quotientHomologyData ((homogeneousCochains X).sc n)).cyclesIso.hom z))
  have hA := ConcreteCategory.congr_hom
    (quotientHomologyData ((homogeneousCochains X).sc n)).cyclesIso_hom_comp_i z
  change ((homogeneousCochains Y).sc n).iCycles _ = _
  refine hB.trans ?_
  change cochainsSpecialization f hf n _ = cochainsSpecialization f hf n _
  exact congrArg _ hA

/-- **The specialization on classes**: the class of a cocycle goes to the class of its
specialization. -/
theorem cohomologySpecialization_π (f : X →SL[algebraMap R S] Y)
    (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (n : ℕ) (z : ContinuousCohomology.cocycles X n) :
    cohomologySpecialization f hf n (ContinuousCohomology.π X n z) =
      ContinuousCohomology.π Y n (cocyclesSpecialization f hf n z) :=
  shortComplexHomologySpecialization_π _ _ _ _ _ _ _ _ z _
    (iCycles_cocyclesSpecialization f hf n z)

end CochainLevel

end SectionConjecture.PartI
