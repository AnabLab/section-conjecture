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

end SectionConjecture.PartI
