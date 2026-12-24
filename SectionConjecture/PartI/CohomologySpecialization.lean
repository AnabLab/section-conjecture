import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality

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

/-- The specialization on the resolution is equivariant. -/
theorem resolutionSpec_equivariant (f : X →SL[algebraMap R S] Y)
    (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (i : ℕ) (g : G) (x : resolutionX X i) :
    resolutionSpec f i ((resolutionX X i).ρ g x) = (resolutionX Y i).ρ g (resolutionSpec f i x) :=
  resolutionSpecialization_equivariant f hf i g x

/-- The specialization on the resolution commutes with the differentials. -/
theorem resolutionSpec_comm_d (f : X →SL[algebraMap R S] Y) (i : ℕ) (x : resolutionX X i) :
    resolutionSpec f (i + 1) ((d X i).hom x) = (d Y i).hom (resolutionSpec f i x) :=
  resolutionSpecialization_comm_d f i x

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

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti ContRepresentation PartI

section SpecCompat

open TopRep

variable {R S G : Type} [CommRing R] [CommRing S] [Algebra R S]
  [TopologicalSpace R] [TopologicalSpace S] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Specialization on the resolution commutes with the maps induced by compatible pairs. -/
theorem resolutionSpec_resolutionMap {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : H →ₜ* G) {X : TopRep R G} {X' : TopRep S G} {Y : TopRep R H}
    {Y' : TopRep S H} (f : X →SL[algebraMap R S] X') (g : TopRep.res (φ : H →* G) X ⟶ Y)
    (g' : TopRep.res (φ : H →* G) X' ⟶ Y') (f' : Y →SL[algebraMap R S] Y')
    (hc : ∀ x, f' (g x) = g' (f x)) :
    ∀ (i : ℕ) (F : resolutionX X i),
      resolutionSpec f' i (ContinuousCohomology.resolutionMap φ g i F) =
        ContinuousCohomology.resolutionMap φ g' i (resolutionSpec f i F)
  | 0, F => hc F
  | i + 1, F => ContinuousMap.ext fun h ↦ by
      rw [resolutionSpec_succ_apply, ContinuousCohomology.resolutionMap_succ_apply,
        ContinuousCohomology.resolutionMap_succ_apply, resolutionSpec_succ_apply]
      exact resolutionSpec_resolutionMap φ f g g' f' hc i _

/-- **Specialization commutes with the maps induced by compatible pairs**: for coefficient maps
with `f' ∘ g = g' ∘ f`, `spec f' ∘ map φ g = map φ g' ∘ spec f`. -/
theorem cohomologySpecialization_map {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : H →ₜ* G) {X : TopRep R G} {X' : TopRep S G} {Y : TopRep R H}
    {Y' : TopRep S H} (f : X →SL[algebraMap R S] X') (hf : ∀ g x, f (X.ρ g x) = X'.ρ g (f x))
    (g : TopRep.res (φ : H →* G) X ⟶ Y) (g' : TopRep.res (φ : H →* G) X' ⟶ Y')
    (f' : Y →SL[algebraMap R S] Y') (hf' : ∀ g x, f' (Y.ρ g x) = Y'.ρ g (f' x))
    (hc : ∀ x, f' (g x) = g' (f x)) (n : ℕ) (a : continuousCohomology n X) :
    cohomologySpecialization f' hf' n (ContinuousCohomology.map φ g n a) =
      ContinuousCohomology.map φ g' n (cohomologySpecialization f hf n a) := by
  obtain ⟨a, rfl⟩ := (homogeneousCochains X).homologyπ_surjective n a
  change cohomologySpecialization f' hf' n
      (ContinuousCohomology.map φ g n (ContinuousCohomology.π X n a)) =
    ContinuousCohomology.map φ g' n
      (cohomologySpecialization f hf n (ContinuousCohomology.π X n a))
  rw [ContinuousCohomology.map_π_apply, cohomologySpecialization_π, cohomologySpecialization_π,
    ContinuousCohomology.map_π_apply]
  congr 1
  apply (homogeneousCochains Y').iCycles_injective n
  rw [iCycles_cocyclesSpecialization, ContinuousCohomology.iCycles_cocyclesMap_apply,
    ContinuousCohomology.iCycles_cocyclesMap_apply, iCycles_cocyclesSpecialization]
  apply Subtype.ext
  rw [coe_cochainSpec, ContinuousCohomology.coe_cochainsMap_f_apply,
    ContinuousCohomology.coe_cochainsMap_f_apply, coe_cochainSpec]
  exact resolutionSpec_resolutionMap φ f g g' f' hc (n + 1) _

/-- **Specialization after a coefficient map** is the specialization along the composite. -/
theorem cohomologySpecialization_map_id {X Y : TopRep R G} {Y' : TopRep S G} (g : X ⟶ Y)
    (f' : Y →SL[algebraMap R S] Y') (hf' : ∀ h y, f' (Y.ρ h y) = Y'.ρ h (f' y))
    (f : X →SL[algebraMap R S] Y') (hc : ∀ x, f' (g.hom x) = f x) (n : ℕ)
    (a : continuousCohomology n X) :
    cohomologySpecialization f' hf' n (ContinuousCohomology.map (ContinuousMonoidHom.id G) g n a) =
      cohomologySpecialization f
        (fun h x ↦ by rw [← hc, ← hc, TopRep.hom_comm_apply, hf']) n a := by
  have := cohomologySpecialization_map (ContinuousMonoidHom.id G) f
    (fun h x ↦ by rw [← hc, ← hc, TopRep.hom_comm_apply, hf']) g (𝟙 _) f' hf' hc n a
  refine this.trans ?_
  have h := ContinuousCohomology.map_id Y' n
  exact congrArg (fun F : continuousCohomology n Y' ⟶ continuousCohomology n Y' ↦
    F (cohomologySpecialization f _ n a)) h

/-- **A coefficient map after a specialization** is the specialization along the composite. -/
theorem coeffMap_cohomologySpecialization {X : TopRep R G} {Y Y' : TopRep S G}
    (f : X →SL[algebraMap R S] Y) (hf : ∀ h x, f (X.ρ h x) = Y.ρ h (f x)) (g : Y ⟶ Y')
    (f' : X →SL[algebraMap R S] Y') (hc : ∀ x, g.hom (f x) = f' x) (n : ℕ)
    (a : continuousCohomology n X) :
    ContinuousCohomology.coeffMap g n (cohomologySpecialization f hf n a) =
      cohomologySpecialization f'
        (fun h x ↦ by rw [← hc, ← hc, hf, TopRep.hom_comm_apply]) n a := by
  have := cohomologySpecialization_map (ContinuousMonoidHom.id G) f hf (𝟙 X) g f'
    (fun h x ↦ by rw [← hc, ← hc, hf, TopRep.hom_comm_apply]) (fun x ↦ (hc x).symm) n a
  rw [ContinuousCohomology.coeffMap_def]
  refine this.symm.trans ?_
  have h := ContinuousCohomology.map_id X n
  exact congrArg (cohomologySpecialization f' _ n)
    (congrArg (fun F : continuousCohomology n X ⟶ continuousCohomology n X ↦ F a) h)

/-- Specialization on the resolution is additive in the coefficient map. -/
theorem resolutionSpec_add {X : TopRep R G} {Y : TopRep S G} (f f₁ f₂ : X →SL[algebraMap R S] Y)
    (h : ∀ x, f x = f₁ x + f₂ x) :
    ∀ (i : ℕ) (x : resolutionX X i),
      resolutionSpec f i x = resolutionSpec f₁ i x + resolutionSpec f₂ i x
  | 0, x => h x
  | i + 1, x => ContinuousMap.ext fun g ↦ by
      rw [resolutionSpec_succ_apply, resolutionSpec_add f f₁ f₂ h i]
      rfl

/-- Specialization on the resolution along the zero map. -/
theorem resolutionSpec_eq_zero {X : TopRep R G} {Y : TopRep S G} (f : X →SL[algebraMap R S] Y)
    (h : ∀ x, f x = 0) : ∀ (i : ℕ) (x : resolutionX X i), resolutionSpec f i x = 0
  | 0, x => h x
  | i + 1, x => ContinuousMap.ext fun g ↦ by
      rw [resolutionSpec_succ_apply, resolutionSpec_eq_zero f h i]
      rfl

/-- **Specialization is additive in the coefficient map.** -/
theorem cohomologySpecialization_add {X : TopRep R G} {Y : TopRep S G}
    (f f₁ f₂ : X →SL[algebraMap R S] Y) (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x))
    (hf₁ : ∀ g x, f₁ (X.ρ g x) = Y.ρ g (f₁ x)) (hf₂ : ∀ g x, f₂ (X.ρ g x) = Y.ρ g (f₂ x))
    (h : ∀ x, f x = f₁ x + f₂ x) (n : ℕ) (a : continuousCohomology n X) :
    cohomologySpecialization f hf n a =
      cohomologySpecialization f₁ hf₁ n a + cohomologySpecialization f₂ hf₂ n a := by
  obtain ⟨a, rfl⟩ := (homogeneousCochains X).homologyπ_surjective n a
  change cohomologySpecialization f hf n (ContinuousCohomology.π X n a) =
    cohomologySpecialization f₁ hf₁ n (ContinuousCohomology.π X n a) +
      cohomologySpecialization f₂ hf₂ n (ContinuousCohomology.π X n a)
  rw [cohomologySpecialization_π, cohomologySpecialization_π, cohomologySpecialization_π,
    ← map_add]
  congr 1
  apply (homogeneousCochains Y).iCycles_injective n
  rw [map_add, iCycles_cocyclesSpecialization, iCycles_cocyclesSpecialization,
    iCycles_cocyclesSpecialization]
  apply Subtype.ext
  exact (resolutionSpec_add f f₁ f₂ h (n + 1) _).trans rfl

/-- Specialization along the zero map vanishes. -/
theorem cohomologySpecialization_eq_zero {X : TopRep R G} {Y : TopRep S G}
    (f : X →SL[algebraMap R S] Y) (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)) (h : ∀ x, f x = 0)
    (n : ℕ) (a : continuousCohomology n X) : cohomologySpecialization f hf n a = 0 := by
  obtain ⟨a, rfl⟩ := (homogeneousCochains X).homologyπ_surjective n a
  change cohomologySpecialization f hf n (ContinuousCohomology.π X n a) = 0
  have h0 : cocyclesSpecialization f hf n a = 0 := by
    apply (homogeneousCochains Y).iCycles_injective n
    rw [map_zero, iCycles_cocyclesSpecialization]
    apply Subtype.ext
    exact (resolutionSpec_eq_zero f h (n + 1) _).trans rfl
  rw [cohomologySpecialization_π, h0, map_zero]

/-- **Specialization along a finite sum of coefficient maps** is the sum of the
specializations. -/
theorem cohomologySpecialization_sum {X : TopRep R G} {Y : TopRep S G} {I : Type} (t : Finset I)
    (F : I → (X →SL[algebraMap R S] Y)) (hF : ∀ i g x, F i (X.ρ g x) = Y.ρ g (F i x))
    (f : X →SL[algebraMap R S] Y) (hf : ∀ g x, f (X.ρ g x) = Y.ρ g (f x))
    (h : ∀ x, f x = ∑ i ∈ t, F i x) (n : ℕ) (a : continuousCohomology n X) :
    cohomologySpecialization f hf n a = ∑ i ∈ t, cohomologySpecialization (F i) (hF i) n a := by
  classical
  induction t using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.sum_empty]
    exact cohomologySpecialization_eq_zero f hf (fun x ↦ (h x).trans Finset.sum_empty) n a
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    let f' : X →SL[algebraMap R S] Y := ∑ j ∈ t, F j
    have hf'x : ∀ x, f' x = ∑ j ∈ t, F j x := fun x ↦ sum_apply _ _ _
    have hf' : ∀ g x, f' (X.ρ g x) = Y.ρ g (f' x) := fun g x ↦ by
      rw [hf'x, hf'x, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hF j g x
    rw [cohomologySpecialization_add f (F i) f' hf (hF i) hf'
      (fun x ↦ by rw [h, Finset.sum_insert hi, hf'x]) n a, ih f' hf' hf'x]

variable {X Y Z : TopRep R G} {X' Y' Z' : TopRep S G} (P : TopPairing X Y Z)
  (P' : TopPairing X' Y' Z') (fX : X →SL[algebraMap R S] X') (fY : Y →SL[algebraMap R S] Y')
  (fZ : Z →SL[algebraMap R S] Z') (hpair : ∀ x y, fZ (P.bil x y) = P'.bil (fX x) (fY y))

include hpair

/-- Specialization of the pointwise pairing. -/
theorem resolutionSpec_pointwise : ∀ (n k : ℕ) (hk : k = n) (x : X.V)
    (F : (TopRep.resolutionX Y n).V),
    resolutionSpec fZ k (P.pointwise n k hk (x, F)) =
      P'.pointwise n k hk (fX x, resolutionSpec fY n F)
  | 0, 0, _, x, F => by
    rw [TopPairing.pointwise_zero_apply, TopPairing.pointwise_zero_apply]
    exact hpair x F
  | n + 1, k + 1, hk, x, F => ContinuousMap.ext fun h ↦ by
    rw [resolutionSpec_succ_apply, TopPairing.pointwise_succ_apply,
      TopPairing.pointwise_succ_apply, resolutionSpec_succ_apply]
    exact resolutionSpec_pointwise n k (Nat.succ.inj hk) x _
  | 0, _ + 1, hk, _, _ => absurd hk (by omega)
  | _ + 1, 0, hk, _, _ => absurd hk (by omega)

/-- Specialization of the Alexander–Whitney pairing on the resolution. -/
theorem resolutionSpec_resolutionCup : ∀ (m n k : ℕ) (hk : k = n + m)
    (a : (TopRep.resolutionX X (m + 1)).V) (b : (TopRep.resolutionX Y (n + 1)).V),
    resolutionSpec fZ (k + 1) (P.resolutionCup m n k hk (a, b)) =
      P'.resolutionCup m n k hk (resolutionSpec fX (m + 1) a, resolutionSpec fY (n + 1) b)
  | 0, n, k, hk, a, b => ContinuousMap.ext fun h ↦ by
    rw [resolutionSpec_succ_apply, TopPairing.resolutionCup_zero_apply,
      TopPairing.resolutionCup_zero_apply, resolutionSpec_succ_apply, resolutionSpec_succ_apply,
      resolutionSpec_pointwise P P' fX fY fZ hpair]
    rfl
  | m + 1, n, k + 1, hk, a, b => ContinuousMap.ext fun h ↦ by
    rw [resolutionSpec_succ_apply, TopPairing.resolutionCup_succ_apply,
      TopPairing.resolutionCup_succ_apply, resolutionSpec_succ_apply]
    exact resolutionSpec_resolutionCup m n k (Nat.succ.inj hk) _ b
  | _ + 1, _, 0, hk, _, _ => absurd hk (by omega)

/-- **Specialization is compatible with cup products**: for coefficient maps intertwining the
pairings, `spec fZ (a ⌣ b) = spec fX a ⌣ spec fY b`. -/
theorem cohomologySpecialization_cup (hfX : ∀ g x, fX (X.ρ g x) = X'.ρ g (fX x))
    (hfY : ∀ g x, fY (Y.ρ g x) = Y'.ρ g (fY x)) (hfZ : ∀ g x, fZ (Z.ρ g x) = Z'.ρ g (fZ x))
    (m n : ℕ) (a : continuousCohomology m X) (b : continuousCohomology n Y) :
    cohomologySpecialization fZ hfZ (m + n) (P.cup m n a b) =
      P'.cup m n (cohomologySpecialization fX hfX m a) (cohomologySpecialization fY hfY n b) := by
  obtain ⟨a, rfl⟩ := (homogeneousCochains X).homologyπ_surjective m a
  obtain ⟨b, rfl⟩ := (homogeneousCochains Y).homologyπ_surjective n b
  change cohomologySpecialization fZ hfZ (m + n)
      (P.cup m n (ContinuousCohomology.π X m a) (ContinuousCohomology.π Y n b)) =
    P'.cup m n (cohomologySpecialization fX hfX m (ContinuousCohomology.π X m a))
      (cohomologySpecialization fY hfY n (ContinuousCohomology.π Y n b))
  rw [TopPairing.cup_π, cohomologySpecialization_π, cohomologySpecialization_π,
    cohomologySpecialization_π, TopPairing.cup_π]
  congr 1
  apply (homogeneousCochains Z').iCycles_injective (m + n)
  rw [iCycles_cocyclesSpecialization, TopPairing.iCycles_cupCocycles,
    TopPairing.iCycles_cupCocycles, iCycles_cocyclesSpecialization,
    iCycles_cocyclesSpecialization]
  apply Subtype.ext
  rw [coe_cochainSpec, TopPairing.coe_cupCochain, TopPairing.coe_cupCochain, coe_cochainSpec,
    coe_cochainSpec, TopPairing.resolutionCupPairing_apply, TopPairing.resolutionCupPairing_apply]
  exact resolutionSpec_resolutionCup P P' fX fY fZ hpair m n (m + n) _ _ _

end SpecCompat

end SectionConjecture
