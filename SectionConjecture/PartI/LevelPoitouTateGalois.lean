import SectionConjecture.PartI.LevelEdgePairing
import SectionConjecture.PartI.CyclotomicDual
import SectionConjecture.Standard.PoitouTateSinglePlace

/-!
# Poitou–Tate for the edge coefficients at one place

Transport of the edge coefficients `V = H¹(incl(Δ), ℤ/p^m[Γ/P](1))` from `Π ⧸ incl(Δ)` to
`G_{K,S}` and from `Π_v ⧸ incl(Δ)_v` to `G_k` (`toGalV`, `fromGal`), Poitou–Tate at one place for a
self-dual finite module (`exists_locS_eq_of_forall_rootPairing_cup_eq_zero`), and its consequence
for the edge classes (`exists_localizeLevelEdge_eq_of_forall_cup_eq_zero`, draft §5,
splitglobal.tex l.355–372).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Foundations.HochschildSerre

open scoped Semidirect

section StepBGen

open TauCeti.ContCohomology

/-- Two composable maps on continuous cohomology compose. -/
theorem map_map_eq_map_comp {R : Type} [CommRing R] [TopologicalSpace R] {A B C : Type} [Group A]
    [TopologicalSpace A] [IsTopologicalGroup A] [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    {X : TopRep R A} {Y : TopRep R B} {Z : TopRep R C} (φ : B →ₜ* A) (ψ : C →ₜ* B)
    (f : TopRep.res (φ : B →* A) X ⟶ Y) (g : TopRep.res (ψ : C →* B) Y ⟶ Z) (n : ℕ)
    (x : continuousCohomology n X) :
    ContinuousCohomology.map ψ g n (ContinuousCohomology.map φ f n x) =
      ContinuousCohomology.map (φ.comp ψ) ((TopRep.resFunctor (ψ : C →* B)).map f ≫ g) n x := by
  rw [← CategoryTheory.comp_apply, ← ContinuousCohomology.map_comp]

/-- The morphism `res ψ (res φ M₁) ⟶ M₂` of a map of discrete modules compatible with `φ ∘ ψ`. -/
def resResPair {Γ Λ₁ Λ₂ : Type} [Group Γ] [Group Λ₁] [Group Λ₂] (φ : Λ₁ →* Γ) (ψ : Λ₂ →* Λ₁)
    {M₁ M₂ : Type} [AddCommGroup M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
    [DistribMulAction Γ M₁] [AddCommGroup M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
    [DistribMulAction Λ₂ M₂] (f : M₁ →+ M₂) (hf : ∀ (h : Λ₂) (m : M₁), f (φ (ψ h) • m) = h • f m) :
    TopRep.res ψ (TopRep.res φ (ofDiscreteModule ℤ Γ M₁)) ⟶ ofDiscreteModule ℤ Λ₂ M₂ :=
  TopRep.ofHom
    { toContinuousLinearMap :=
        ⟨f.toIntLinearMap, continuous_of_discreteTopology (α := M₁) (β := M₂)⟩
      isIntertwining' h := by ext m; exact hf h m }

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (ρ : G →* ContinuousOut D)
  [CompactSpace (OuterPullback ρ)] [T2Space G]

/-- `Π ⧸ incl(Δ) ≃ G`, as a continuous homomorphism. -/
def quotE : (OuterPullback ρ ⧸ geomKernel ρ) →ₜ* G where
  toMonoidHom := (quotientGeomKernelEquiv ρ).toMonoidHom
  continuous_toFun := continuous_quotientGeomKernelEquiv ρ

omit [CompactSpace D] [IsTopologicalGroup G] in
/-- `quotE` inverts `toQuotientGeomKernel`. -/
theorem quotE_toQuotientGeomKernel (g : G) : quotE ρ (toQuotientGeomKernel ρ g) = g :=
  (quotientGeomKernelEquiv ρ).apply_symm_apply g

omit [CompactSpace D] [IsTopologicalGroup G] in
/-- `toQuotientGeomKernel` inverts `quotE`. -/
theorem toQuotientGeomKernel_quotE (q : OuterPullback ρ ⧸ geomKernel ρ) :
    toQuotientGeomKernel ρ (quotE ρ q) = q :=
  (quotientGeomKernelEquiv ρ).symm_apply_apply q

variable {ρ} {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (ιv : H →* G)
  (hιv : Continuous ιv) [CompactSpace (OuterPullback (ρ.comp ιv))] [T2Space H]
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (P : Subgroup (Gamma ρ)) (m : ℕ) [Finite (Gamma ρ ⧸ P)] (hρ : Continuous ρ)
  (hχ : Continuous χ) (hP : IsOpen (P : Set (Gamma ρ)))

/-- The inverse of `localLevelEdgeCoeffsResEquiv` is equivariant. -/
theorem localLevelEdgeCoeffsResEquiv_symm_smul (h : H)
    (u : (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).V) :
    ViaQuot.ofV ρ _ ((localLevelEdgeCoeffsResEquiv ιv hιv p s χ P m hρ hχ hP).symm
        (toQuotientGeomKernel (ρ.comp ιv) h • u)) =
      ιv h • ViaQuot.ofV ρ _ ((localLevelEdgeCoeffsResEquiv ιv hιv p s χ P m hρ hχ hP).symm u) := by
  change (localLevelEdgeCoeffsResEquiv ιv hιv p s χ P m hρ hχ hP).symm
      (toQuotientGeomKernel (ρ.comp ιv) h • u) =
    toQuotientGeomKernel ρ (ιv h) • (localLevelEdgeCoeffsResEquiv ιv hιv p s χ P m hρ hχ hP).symm u
  rw [AddEquiv.symm_apply_eq, localLevelEdgeCoeffsResEquiv_apply,
    ← quotientGeomKernelComap_toQuotientGeomKernel ιv hιv, localLevelEdgeCoeffsRes_smul,
    ← localLevelEdgeCoeffsResEquiv_apply, AddEquiv.apply_symm_apply]

/-- The coefficient map `V_v → V` along `H → Π_v ⧸ incl(Δ)_v`, `ιv : H → G`. -/
def toGalVPair :
    TopRep.res (toQuotientGeomKernel (ρ.comp ιv) : H →* _)
        (ofDiscreteModule ℤ (OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv))
          (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).V) ⟶
      TopRep.res ιv (ofDiscreteModule ℤ G (ViaQuot ρ (levelEdgeCoeffs p s χ P m hρ hχ hP).V)) :=
  resPair _ ιv ((ViaQuot.ofV ρ _).comp
      (localLevelEdgeCoeffsResEquiv ιv hιv p s χ P m hρ hχ hP).symm.toAddMonoidHom)
    (localLevelEdgeCoeffsResEquiv_symm_smul ιv hιv p s χ P m hρ hχ hP)

/-- Classes of `Π_v ⧸ incl(Δ)_v` with values in `V_v` as classes of `H` with values in `V`. -/
def toGalV (Z : continuousCohomology 1 (ofDiscreteModule ℤ
      (OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv))
      (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).V)) :
    continuousCohomology 1
      (TopRep.res ιv (ofDiscreteModule ℤ G (ViaQuot ρ (levelEdgeCoeffs p s χ P m hρ hχ hP).V))) :=
  ContinuousCohomology.map (toQuotientGeomKernel (ρ.comp ιv))
    (toGalVPair ιv hιv p s χ P m hρ hχ hP) 1 Z

/-- The map `fromGal` is equivariant. -/
theorem fromGal_smul (q : OuterPullback ρ ⧸ geomKernel ρ)
    (v : ViaQuot ρ (levelEdgeCoeffs p s χ P m hρ hχ hP).V) :
    ViaQuot.toV ρ _ (quotE ρ q • v) = q • ViaQuot.toV ρ _ v :=
  (ViaQuot.toV_smul ρ _ (quotE ρ q) v).trans
    (congrArg (· • ViaQuot.toV ρ _ v) (toQuotientGeomKernel_quotE ρ q))

/-- Classes of `G` with values in `V` as classes of `Π ⧸ incl(Δ)`. -/
def fromGal (w : continuousCohomology 1
      (ofDiscreteModule ℤ G (ViaQuot ρ (levelEdgeCoeffs p s χ P m hρ hχ hP).V))) :
    LevelEdgeH p s χ P hρ hχ hP m :=
  ContinuousCohomology.map (quotE ρ)
    (ofDiscreteModulePair (quotE ρ : (OuterPullback ρ ⧸ geomKernel ρ) →* G)
      (ViaQuot.toV ρ _).toIntLinearMap (fromGal_smul p s χ P m hρ hχ hP)) 1 w

/-- **Localization of edge classes in Galois terms**: transported to `H` and `G`, the localization
`localizeLevelEdge` is the restriction along `ιv`. -/
theorem toGalV_localizeLevelEdge_fromGal (w : continuousCohomology 1
      (ofDiscreteModule ℤ G (ViaQuot ρ (levelEdgeCoeffs p s χ P m hρ hχ hP).V))) :
    toGalV ιv hιv p s χ P m hρ hχ hP
        (localizeLevelEdge ιv hιv p s χ P m hρ hχ hP (fromGal p s χ P m hρ hχ hP w)) =
      ContinuousCohomology.map ⟨ιv, hιv⟩ (𝟙 _) 1 w := by
  unfold toGalV fromGal
  change ContinuousCohomology.map _ _ 1 (ContinuousCohomology.map _ _ 1
    (ContinuousCohomology.map _ _ 1 w)) = _
  rw [map_map_eq_map_comp, map_map_eq_map_comp]
  apply ConcreteCategory.congr_hom
  apply map_eq_map_of_eq
  · refine ContinuousMonoidHom.ext fun h ↦ ?_
    change quotE ρ (quotientGeomKernelComap ιv hιv (toQuotientGeomKernel (ρ.comp ιv) h)) = ιv h
    rw [quotientGeomKernelComap_toQuotientGeomKernel, quotE_toQuotientGeomKernel]
  · intro x
    exact (localLevelEdgeCoeffsResEquiv ιv hιv p s χ P m hρ hχ hP).symm_apply_apply x

/-- The map `fromGalV` is equivariant. -/
theorem fromGalV_smul (q : OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv))
    (u : ViaQuot ρ (levelEdgeCoeffs p s χ P m hρ hχ hP).V) :
    ((localLevelEdgeCoeffsRes ιv hιv p s χ P m hρ hχ hP).comp (ViaQuot.toV ρ _))
        (ιv (quotE (ρ.comp ιv) q) • u) =
      q • ((localLevelEdgeCoeffsRes ιv hιv p s χ P m hρ hχ hP).comp (ViaQuot.toV ρ _)) u := by
  change localLevelEdgeCoeffsRes ιv hιv p s χ P m hρ hχ hP
      (toQuotientGeomKernel ρ (ιv (quotE (ρ.comp ιv) q)) • ViaQuot.toV ρ _ u) = _
  rw [← quotientGeomKernelComap_toQuotientGeomKernel ιv hιv, toQuotientGeomKernel_quotE,
    localLevelEdgeCoeffsRes_smul]
  rfl

/-- The inverse of `toGalV`. -/
def fromGalV (Z : continuousCohomology 1
      (TopRep.res ιv (ofDiscreteModule ℤ G (ViaQuot ρ (levelEdgeCoeffs p s χ P m hρ hχ hP).V)))) :
    continuousCohomology 1 (ofDiscreteModule ℤ
      (OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv))
      (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).V) :=
  ContinuousCohomology.map (quotE (ρ.comp ιv))
    (resResPair ιv
      (quotE (ρ.comp ιv) : (OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv)) →* H)
      ((localLevelEdgeCoeffsRes ιv hιv p s χ P m hρ hχ hP).comp (ViaQuot.toV ρ _))
      (fromGalV_smul ιv hιv p s χ P m hρ hχ hP)) 1 Z

/-- `fromGalV` is a left inverse of `toGalV`. -/
theorem fromGalV_toGalV (Z : continuousCohomology 1 (ofDiscreteModule ℤ
      (OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv))
      (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).V)) :
    fromGalV ιv hιv p s χ P m hρ hχ hP (toGalV ιv hιv p s χ P m hρ hχ hP Z) = Z := by
  unfold fromGalV toGalV
  rw [map_map_eq_map_comp]
  refine map_eq_self _ _ (ContinuousMonoidHom.ext fun q ↦ toQuotientGeomKernel_quotE (ρ.comp ιv) q)
    (fun x ↦ ?_) 1 Z
  exact (localLevelEdgeCoeffsResEquiv ιv hιv p s χ P m hρ hχ hP).apply_symm_apply x

/-- **Cup products transported to `H`**: for a pairing `Pβ` of `V` over `G` and an equivariant
`f'' : W → W'` matching it with a pairing `Ploc` of `V_v` over `Π_v ⧸ incl(Δ)_v`, the cup product
of transported classes is the transport of the cup product. -/
theorem cup_toGalV {W W' : Type} [AddCommGroup W] [TopologicalSpace W] [DiscreteTopology W]
    [DistribMulAction (OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv)) W]
    [AddCommGroup W'] [TopologicalSpace W'] [DiscreteTopology W'] [DistribMulAction G W']
    (Ploc : TopPairing
      (ofDiscreteModule ℤ (OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv))
        (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).V)
      (ofDiscreteModule ℤ (OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv))
        (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).V)
      (ofDiscreteModule ℤ (OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv)) W))
    (Pβ : TopPairing (ofDiscreteModule ℤ G (ViaQuot ρ (levelEdgeCoeffs p s χ P m hρ hχ hP).V))
      (ofDiscreteModule ℤ G (ViaQuot ρ (levelEdgeCoeffs p s χ P m hρ hχ hP).V))
      (ofDiscreteModule ℤ G W'))
    (f'' : W →+ W') (hf'' : ∀ (h : H) (u : W),
      f'' (toQuotientGeomKernel (ρ.comp ιv) h • u) = ιv h • f'' u)
    (hcompat : ∀ a b, f'' (Ploc.bil a b) =
      Pβ.bil (ViaQuot.ofV ρ _ ((localLevelEdgeCoeffsResEquiv ιv hιv p s χ P m hρ hχ hP).symm a))
        (ViaQuot.ofV ρ _ ((localLevelEdgeCoeffsResEquiv ιv hιv p s χ P m hρ hχ hP).symm b)))
    (Z₁ Z₂ : continuousCohomology 1 (ofDiscreteModule ℤ
      (OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv))
      (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).V)) :
    (Pβ.res ιv).cup 1 1 (toGalV ιv hιv p s χ P m hρ hχ hP Z₁)
        (toGalV ιv hιv p s χ P m hρ hχ hP Z₂) =
      ContinuousCohomology.map (toQuotientGeomKernel (ρ.comp ιv))
        (resPair (toQuotientGeomKernel (ρ.comp ιv) :
          H →* OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv)) ιv f'' hf'') 2
        (Ploc.cup 1 1 Z₁ Z₂) :=
  (TopPairing.cup_map Ploc (Pβ.res ιv) (toQuotientGeomKernel (ρ.comp ιv))
    (toGalVPair ιv hιv p s χ P m hρ hχ hP) (toGalVPair ιv hιv p s χ P m hρ hχ hP)
    (resPair (toQuotientGeomKernel (ρ.comp ιv) :
          H →* OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv)) ιv f'' hf'') hcompat 1 1
      Z₁ Z₂).symm

/-- `cup_toGalV` for orthogonal classes. -/
theorem cup_toGalV_eq_zero {W W' : Type} [AddCommGroup W] [TopologicalSpace W] [DiscreteTopology W]
    [DistribMulAction (OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv)) W]
    [AddCommGroup W'] [TopologicalSpace W'] [DiscreteTopology W'] [DistribMulAction G W']
    (Ploc : TopPairing
      (ofDiscreteModule ℤ (OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv))
        (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).V)
      (ofDiscreteModule ℤ (OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv))
        (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).V)
      (ofDiscreteModule ℤ (OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv)) W))
    (Pβ : TopPairing (ofDiscreteModule ℤ G (ViaQuot ρ (levelEdgeCoeffs p s χ P m hρ hχ hP).V))
      (ofDiscreteModule ℤ G (ViaQuot ρ (levelEdgeCoeffs p s χ P m hρ hχ hP).V))
      (ofDiscreteModule ℤ G W'))
    (f'' : W →+ W') (hf'' : ∀ (h : H) (u : W),
      f'' (toQuotientGeomKernel (ρ.comp ιv) h • u) = ιv h • f'' u)
    (hcompat : ∀ a b, f'' (Ploc.bil a b) =
      Pβ.bil (ViaQuot.ofV ρ _ ((localLevelEdgeCoeffsResEquiv ιv hιv p s χ P m hρ hχ hP).symm a))
        (ViaQuot.ofV ρ _ ((localLevelEdgeCoeffsResEquiv ιv hιv p s χ P m hρ hχ hP).symm b)))
    (Z₁ Z₂ : continuousCohomology 1 (ofDiscreteModule ℤ
      (OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv))
      (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).V))
    (h : Ploc.cup 1 1 Z₁ Z₂ = 0) :
    (Pβ.res ιv).cup 1 1 (toGalV ιv hιv p s χ P m hρ hχ hP Z₁)
      (toGalV ιv hιv p s χ P m hρ hχ hP Z₂) = 0 := by
  rw [cup_toGalV ιv hιv p s χ P m hρ hχ hP Ploc Pβ f'' hf'' hcompat, h, map_zero]

end StepBGen


section RootPairing

open TauCeti.ContCohomology

variable {K : Type} [Field K] {Kb : Type} [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb] {S : Set ℕ} {p : ℕ} [Fact p.Prime] (hpS : p ∈ S)
  {m N : ℕ} (hN : p ^ m ∣ N) {ζ : Kb} (hζ : IsPrimitiveRoot ζ (p ^ m))
  {V : Type} [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
  [DistribMulAction (PartI.GalS K Kb S) V]

/-- **The pairing `(v, w) ↦ ζ ^ B(v, w)`** into `μ_N(K̄)^{ramKernel}` of a `ℤ/p^m`-valued pairing
twisted by the cyclotomic character. -/
def rootPairing (B : V →+ V →+ ZMod (p ^ m))
    (hB : ∀ (σ : Gal(Kb/K)) (v w : V), B (Standard.galSMk S σ • v) (Standard.galSMk S σ • w) =
      PadicInt.toZModPow m ((cyclotomicCharacter Kb p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) * B v w) :
    TopPairing (ofDiscreteModule ℤ (PartI.GalS K Kb S) V) (ofDiscreteModule ℤ (PartI.GalS K Kb S) V)
      (ofDiscreteModule ℤ (PartI.GalS K Kb S)
        (FixedPoints.addSubgroup (PartI.ramKernel K Kb S) (Standard.RootsCoeff Kb N))) :=
  ofDiscreteModulePairing (B.compr₂ (rootHom hpS hN hζ)) fun g v w ↦ by
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective g
    exact (congrArg (rootHom hpS hN hζ) (hB σ v w)).trans (rootHom_smul hpS hN hζ σ _)

/-- The values of `rootPairing`: `rootHom` of the values of `B`. -/
theorem rootPairing_bil (B : V →+ V →+ ZMod (p ^ m))
    (hB : ∀ (σ : Gal(Kb/K)) (v w : V), B (Standard.galSMk S σ • v) (Standard.galSMk S σ • w) =
      PadicInt.toZModPow m ((cyclotomicCharacter Kb p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) * B v w)
    (v w : V) : (rootPairing hpS hN hζ B hB).bil v w = rootHom hpS hN hζ (B v w) :=
  rfl

end RootPairing

section Aug

variable (G : Type) [Group G] (V : Type) [AddCommGroup V] [DistribMulAction G V] (A : Type)
  [AddCommGroup A]

/-- `v ↦ (v, 0)`. -/
def augInl : V →+[G] V × TrivMod G A where
  toFun v := (v, 0)
  map_smul' g _ := Prod.ext rfl (smul_zero g).symm
  map_zero' := rfl
  map_add' _ _ := Prod.ext rfl (add_zero 0).symm

/-- `(v, a) ↦ v`. -/
def augFst : V × TrivMod G A →+[G] V where
  toFun x := x.1
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable [TopologicalSpace G] [IsTopologicalGroup G]

open TauCeti.ContCohomology in
/-- `v ↦ (v, 0)` on discrete modules. -/
def augInlMor [TopologicalSpace V] [DiscreteTopology V] :
    ofDiscreteModule ℤ G V ⟶ ofDiscreteModule ℤ G (V × TrivMod G A) :=
  ofDiscreteModuleMap (augInl G V A).toAddMonoidHom.toIntLinearMap
    fun g v ↦ map_smul (augInl G V A) g v

open TauCeti.ContCohomology in
/-- `(v, a) ↦ v` on discrete modules. -/
def augFstMor [TopologicalSpace V] [DiscreteTopology V] :
    ofDiscreteModule ℤ G (V × TrivMod G A) ⟶ ofDiscreteModule ℤ G V :=
  ofDiscreteModuleMap (augFst G V A).toAddMonoidHom.toIntLinearMap
    fun g v ↦ map_smul (augFst G V A) g v

open TauCeti.ContCohomology in
/-- The evaluation pairing `V × Hom(V × A, W) → W`, `(v, φ) ↦ φ (v, 0)`. -/
def augPairing [TopologicalSpace V] [DiscreteTopology V] (W : Type) [AddCommGroup W]
    [TopologicalSpace W] [DiscreteTopology W] [DistribMulAction G W] :
    TopPairing (ofDiscreteModule ℤ G V) (ofDiscreteModule ℤ G (InternalHom G (V × TrivMod G A) W))
      (ofDiscreteModule ℤ G W) :=
  ofDiscreteModulePairing (((InternalHom.evalPairing G).flip).comp
      (augInl G V A).toAddMonoidHom) fun g v φ ↦ by
    change (InternalHom.evalPairing G).flip (augInl G V A (g • v)) (g • φ) =
      g • (InternalHom.evalPairing G).flip (augInl G V A v) φ
    rw [show augInl G V A (g • v) = g • augInl G V A v from map_smul (augInl G V A) g v]
    exact InternalHom.evalPairing_flip_equivariant g _ φ

omit [Group G] [AddCommGroup V] [DistribMulAction G V] [TopologicalSpace G]
  [IsTopologicalGroup G] in
/-- `p ^ m` divides the order of `V × ℤ/p^m`. -/
theorem pow_dvd_card_aug (p : ℕ) [Finite V] (m : ℕ) :
    p ^ m ∣ Nat.card (V × TrivMod G (ZMod (p ^ m))) := by
  rw [Nat.card_prod]
  exact dvd_mul_of_dvd_right (dvd_of_eq (Nat.card_zmod (p ^ m)).symm) _

end Aug

section CoeffLoc

open TauCeti.ContCohomology

/-- Restriction commutes with coefficient maps. -/
theorem coeffMap_res_map_id {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] (φ : B →ₜ* A) {X Y : TopRep ℤ A}
    (f : X ⟶ Y) (n : ℕ) (x : continuousCohomology n X) :
    ContinuousCohomology.coeffMap ((TopRep.resFunctor (φ : B →* A)).map f) n
        (ContinuousCohomology.map φ (𝟙 _) n x) =
      ContinuousCohomology.map φ (𝟙 _) n (ContinuousCohomology.coeffMap f n x) :=
  (map_map_eq_map φ (ContinuousMonoidHom.id B) φ (𝟙 _) ((TopRep.resFunctor (φ : B →* A)).map f)
      ((TopRep.resFunctor (φ : B →* A)).map f) rfl (fun _ ↦ rfl) n x).trans
    (map_map_eq_map (ContinuousMonoidHom.id A) φ φ f (𝟙 _)
      ((TopRep.resFunctor (φ : B →* A)).map f) rfl (fun _ ↦ rfl) n x).symm

end CoeffLoc

section SelfDualPT

open TauCeti.ContCohomology

variable {K : Type} [Field K] [NumberField K] {Kb : Type} [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb] (S : Finset ℕ) {p : ℕ} [Fact p.Prime]

/-- **Poitou–Tate at one place for a self-dual module**: let `p` be odd, and `V` a finite discrete
`G_{K,S}`-module killed by `p ^ m`, with a perfect `ℤ/p^m`-valued pairing `B` twisted by the
cyclotomic character. A class of `H¹(k, V)` orthogonal, for `ζ ^ B`, to the localizations of all
classes of `H¹(G_{K,S}, V)` is the localization of a class of `H¹(G_{K,S}, V)`. This is
`Standard.exists_locS_eq_of_forall_cup_eq_zero` for `V × ℤ/p^m`, whose Cartier dual maps onto `V`
by restriction to `V` and the duality `V ≅ Hom(V, μ_N)` of `B` (`exists_dualEquiv`). -/
theorem exists_locS_eq_of_forall_rootPairing_cup_eq_zero (hp : Odd p) (hpS : p ∈ S)
    {V : Type} [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    [DistribMulAction (PartI.GalS K Kb (S : Set ℕ)) V]
    [ContinuousSMul (PartI.GalS K Kb (S : Set ℕ)) V] [Finite V]
    {m : ℕ} (hV : ∀ v : V, p ^ m • v = 0) (B : V →+ V →+ ZMod (p ^ m))
    (hB : ∀ (σ : Gal(Kb/K)) (v w : V),
      B (Standard.galSMk (S : Set ℕ) σ • v) (Standard.galSMk (S : Set ℕ) σ • w) =
        PadicInt.toZModPow m ((cyclotomicCharacter Kb p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) * B v w)
    (hperf : ∀ f : V →+ ZMod (p ^ m), ∃! w, ∀ v, B v w = f v)
    {ζ : Kb} (hζ : IsPrimitiveRoot ζ (p ^ m))
    (k : Type) [Field k] [Algebra K k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    (hk : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤)
    (ι : Kb →ₐ[K] AlgebraicClosure k)
    (x : continuousCohomology 1 (TopRep.res
      (Standard.decompHomS ι (S : Set ℕ) : Field.absoluteGaloisGroup k →* PartI.GalS K Kb S)
      (ofDiscreteModule ℤ (PartI.GalS K Kb (S : Set ℕ)) V)))
    (hx : ∀ w : continuousCohomology 1 (ofDiscreteModule ℤ (PartI.GalS K Kb (S : Set ℕ)) V),
      ((rootPairing (Finset.mem_coe.mpr hpS)
          (pow_dvd_card_aug (PartI.GalS K Kb (S : Set ℕ)) V p m) hζ B hB).res
        (Standard.decompHomS ι (S : Set ℕ) : Field.absoluteGaloisGroup k →* PartI.GalS K Kb S)).cup
          1 1 x ((Standard.locS ι (S : Set ℕ)
            (ofDiscreteModule ℤ (PartI.GalS K Kb (S : Set ℕ)) V) 1).hom w) = 0) :
    ∃ y, (Standard.locS ι (S : Set ℕ)
      (ofDiscreteModule ℤ (PartI.GalS K Kb (S : Set ℕ)) V) 1).hom y = x := by
  classical
  have hN := pow_dvd_card_aug (PartI.GalS K Kb (S : Set ℕ)) V p m
  obtain ⟨Φ, hΦg, hΦB⟩ := exists_dualEquiv (Finset.mem_coe.mpr hpS) hN hζ hV B hB hperf
  have hM : ∀ y : V × TrivMod (PartI.GalS K Kb (S : Set ℕ)) (ZMod (p ^ m)), p ^ m • y = 0 := by
    rintro ⟨v, a⟩
    refine Prod.ext (hV v) ?_
    change p ^ m • (a : ZMod (p ^ m)) = 0
    exact (nsmul_eq_mul (α := ZMod (p ^ m)) (p ^ m) a).trans
      (by
        rw [Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_self]
        exact zero_mul (M₀ := ZMod (p ^ m)) a)
  have hpd : ∀ q : ℕ, q.Prime →
      q ∣ Nat.card (V × TrivMod (PartI.GalS K Kb (S : Set ℕ)) (ZMod (p ^ m))) → q = p := by
    intro q hq hqd
    have := Fact.mk hq
    obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card' q hqd
    have h1 : q ∣ p ^ m := hy ▸ addOrderOf_dvd_of_nsmul_eq_zero (hM y)
    exact (Nat.prime_dvd_prime_iff_eq hq (Fact.out : p.Prime)).mp (hq.dvd_of_dvd_pow h1)
  have hS : ∀ q : ℕ, q.Prime →
      q ∣ Nat.card (V × TrivMod (PartI.GalS K Kb (S : Set ℕ)) (ZMod (p ^ m))) → q ∈ S :=
    fun q hq hqd ↦ (hpd q hq hqd) ▸ hpS
  have hodd : Odd (Nat.card (V × TrivMod (PartI.GalS K Kb (S : Set ℕ)) (ZMod (p ^ m)))) :=
    Nat.not_even_iff_odd.mp fun he ↦ (Nat.not_even_iff_odd.mpr hp)
      ((hpd 2 Nat.prime_two (even_iff_two_dvd.mp he)) ▸ even_two)
  have hΨ (g : PartI.GalS K Kb (S : Set ℕ))
      (φ : InternalHom (PartI.GalS K Kb (S : Set ℕ))
        (V × TrivMod (PartI.GalS K Kb (S : Set ℕ)) (ZMod (p ^ m)))
        (FixedPoints.addSubgroup (PartI.ramKernel K Kb (S : Set ℕ))
          (Standard.RootsCoeff Kb (Nat.card (V × TrivMod (PartI.GalS K Kb (S : Set ℕ))
            (ZMod (p ^ m))))))) :
      (Φ.symm.toAddMonoidHom.comp (InternalHom.precomp (PartI.GalS K Kb (S : Set ℕ))
        (augInl (PartI.GalS K Kb (S : Set ℕ)) V (ZMod (p ^ m)))).toAddMonoidHom).toIntLinearMap
          (g • φ) =
        g • (Φ.symm.toAddMonoidHom.comp (InternalHom.precomp (PartI.GalS K Kb (S : Set ℕ))
          (augInl (PartI.GalS K Kb (S : Set ℕ)) V (ZMod (p ^ m)))).toAddMonoidHom).toIntLinearMap
            φ := by
    change Φ.symm (InternalHom.precomp _ (augInl _ V (ZMod (p ^ m))) (g • φ)) =
      g • Φ.symm (InternalHom.precomp _ (augInl _ V (ZMod (p ^ m))) φ)
    rw [map_smul, Φ.symm_apply_eq, hΦg, Φ.apply_symm_apply]
  refine (Standard.exists_locS_eq_of_forall_cup_eq_zero K Kb S
    (V × TrivMod (PartI.GalS K Kb (S : Set ℕ)) (ZMod (p ^ m))) hS hodd hpS k hk ι
    (ContinuousCohomology.coeffMap ((TopRep.resFunctor (Standard.decompHomS ι (S : Set ℕ) :
      Field.absoluteGaloisGroup k →* PartI.GalS K Kb S)).map
        (augInlMor (PartI.GalS K Kb (S : Set ℕ)) V (ZMod (p ^ m)))) 1 x) fun z ↦ ?_).elim
    fun y' hy' ↦ ?_
  · have h1 := TopPairing.cup_coeffMap
      ((augPairing (PartI.GalS K Kb (S : Set ℕ)) V (ZMod (p ^ m)) _).res
        (Standard.decompHomS ι (S : Set ℕ) : Field.absoluteGaloisGroup k →* PartI.GalS K Kb S))
      ((Standard.cartierPairing K Kb (S : Set ℕ)
        (V × TrivMod (PartI.GalS K Kb (S : Set ℕ)) (ZMod (p ^ m)))).res
        (Standard.decompHomS ι (S : Set ℕ) : Field.absoluteGaloisGroup k →* PartI.GalS K Kb S))
      ((TopRep.resFunctor (Standard.decompHomS ι (S : Set ℕ) :
        Field.absoluteGaloisGroup k →* PartI.GalS K Kb S)).map
          (augInlMor (PartI.GalS K Kb (S : Set ℕ)) V (ZMod (p ^ m)))) (𝟙 _) (𝟙 _)
      (fun _ _ ↦ rfl) 1 1 x ((Standard.locS ι (S : Set ℕ) _ 1).hom z)
    have h2 := TopPairing.cup_coeffMap_left_id
      ((augPairing (PartI.GalS K Kb (S : Set ℕ)) V (ZMod (p ^ m)) _).res
        (Standard.decompHomS ι (S : Set ℕ) : Field.absoluteGaloisGroup k →* PartI.GalS K Kb S))
      ((rootPairing (Finset.mem_coe.mpr hpS) hN hζ B hB).res
        (Standard.decompHomS ι (S : Set ℕ) : Field.absoluteGaloisGroup k →* PartI.GalS K Kb S))
      ((TopRep.resFunctor (Standard.decompHomS ι (S : Set ℕ) :
        Field.absoluteGaloisGroup k →* PartI.GalS K Kb S)).map
          (ofDiscreteModuleMap _ hΨ)) (𝟙 _)
      (fun v φ ↦ (congrArg (fun ψ ↦ ψ.toAddMonoidHom v) (Φ.apply_symm_apply
          (InternalHom.precomp _ (augInl _ V (ZMod (p ^ m))) φ))).symm.trans
        (hΦB v _)) 1 1 x ((Standard.locS ι (S : Set ℕ) _ 1).hom z)
    simp only [ContinuousCohomology.coeffMap_id, CategoryTheory.id_apply] at h1 h2
    exact h1.symm.trans (h2.trans ((congrArg _ (coeffMap_res_map_id _ _ 1 z)).trans (hx _)))
  · refine ⟨ContinuousCohomology.coeffMap
      (augFstMor (PartI.GalS K Kb (S : Set ℕ)) V (ZMod (p ^ m))) 1 y', ?_⟩
    refine (coeffMap_res_map_id _ _ 1 y').symm.trans ((congrArg _ hy').trans ?_)
    refine (ConcreteCategory.congr_hom (ContinuousCohomology.coeffMap_comp _ _ 1) x).symm.trans ?_
    apply map_eq_self
    · rfl
    · intro _
      rfl

end SelfDualPT


section EdgeRoot

open TauCeti.ContCohomology

variable {K : Type} [Field K] {Kb : Type} [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb] {D : Type} [Group D] [TopologicalSpace D]
  [IsTopologicalGroup D] [CompactSpace D] {S : Set ℕ} {p : ℕ} [Fact p.Prime]
  {ρ : PartI.GalS K Kb S →* ContinuousOut D} (hpS : p ∈ S) {m N : ℕ} (hN : p ^ m ∣ N) {ζ : Kb}
  (hζ : IsPrimitiveRoot ζ (p ^ m)) {H : Type} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] (ιv : H →* PartI.GalS K Kb S) (s : AbelianSplitting ρ)
  (χ : PartI.GalS K Kb S →* ℤ_[p]ˣ)

/-- `u ↦ ζ ^ u(1)`, from `ℤ/p^m(χ)^{incl(Δ)_v}` to `μ_N(K̄)^{ramKernel}`. -/
def edgeRootMap :
    FixedPoints.addSubgroup (geomKernel (ρ.comp ιv)) (LocalLevelMod ιv p s χ ⊤ m) →+
      FixedPoints.addSubgroup (PartI.ramKernel K Kb S) (Standard.RootsCoeff Kb N) :=
  (rootHom hpS hN hζ).comp ((levelEv p s χ m).comp ((fromLocalLevelMod ιv p s χ ⊤ m).comp
    (FixedPoints.addSubgroup (geomKernel (ρ.comp ιv)) (LocalLevelMod ιv p s χ ⊤ m)).subtype))

/-- `edgeRootMap` is equivariant along `H → Π_v ⧸ incl(Δ)_v` and `ιv`, when `ιv` factors through a
decomposition map and `χ` is the cyclotomic character. -/
theorem edgeRootMap_smul {k : Type} [Field k] [Algebra K k] (ι : Kb →ₐ[K] AlgebraicClosure k)
    (ιv : Field.absoluteGaloisGroup k →* PartI.GalS K Kb S)
    [CompactSpace (OuterPullback (ρ.comp ιv))] [T2Space (Field.absoluteGaloisGroup k)]
    (hιvS : ∀ h, ιv h =
      (Standard.galSMk (K := K) (Kb := Kb) S).toMonoidHom (Standard.decompHom ι h))
    (hcyc : ∀ g, χ ((Standard.galSMk (K := K) (Kb := Kb) S).toMonoidHom g) =
      cyclotomicCharacter Kb p g.toRingEquiv)
    (h : Field.absoluteGaloisGroup k)
    (u : FixedPoints.addSubgroup (geomKernel (ρ.comp ιv)) (LocalLevelMod ιv p s χ ⊤ m)) :
    edgeRootMap hpS hN hζ ιv s χ (toQuotientGeomKernel (ρ.comp ιv) h • u) =
      ιv h • edgeRootMap hpS hN hζ ιv s χ u := by
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (toQuotientGeomKernel (ρ.comp ιv) h)
  have hpy : OuterPullback.proj (ρ.comp ιv) y = h :=
    (quotientGeomKernelEquiv_mk (ρ.comp ιv) y).symm.trans
      ((congrArg (quotientGeomKernelEquiv (ρ.comp ιv)) hy).trans
        (quotE_toQuotientGeomKernel (ρ.comp ιv) h))
  rw [← hy]
  change rootHom hpS hN hζ (levelEv p s χ m (OuterPullback.comap ρ ιv y •
      fromLocalLevelMod ιv p s χ ⊤ m u.1)) =
    ιv h • rootHom hpS hN hζ (levelEv p s χ m (fromLocalLevelMod ιv p s χ ⊤ m u.1))
  rw [levelEv_smul, OuterPullback.proj_comap, hpy, hιvS h, hcyc]
  exact rootHom_smul hpS hN hζ (Standard.decompHom ι h) _

variable (P : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ P)] (hρ : Continuous ρ) (hχ : Continuous χ)
  (hP : IsOpen (P : Set (Gamma ρ))) (hιv : Continuous ιv)
  [CompactSpace (OuterPullback ρ)]

/-- `edgeRootMap` matches the local pairing of the edge coefficients with `ζ ^ B` for the
`ℤ/p^m`-valued pairing `B = galPairing`. -/
theorem edgeRootMap_localEdgePairing
    (τ : continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m)) →+
      LevelMod p s χ ⊤ m)
    (hτ : ∀ (g : OuterPullback ρ) z,
      τ (Standard.conjH (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m) 2 g z) = g • τ z)
    (hB : ∀ (σ : Gal(Kb/K)) (v w : ViaQuot ρ (levelEdgeCoeffs p s χ P m hρ hχ hP).V),
      galPairing p s χ m P hρ hχ hP τ hτ (Standard.galSMk S σ • v) (Standard.galSMk S σ • w) =
        PadicInt.toZModPow m ((cyclotomicCharacter Kb p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) *
          galPairing p s χ m P hρ hχ hP τ hτ v w)
    (a b : (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).V) :
    edgeRootMap hpS hN hζ ιv s χ ((localEdgePairing ιv hιv p s χ P m hρ hχ hP τ hτ).bil a b) =
      (rootPairing (V := ViaQuot ρ (levelEdgeCoeffs p s χ P m hρ hχ hP).V) hpS hN hζ
          (galPairing p s χ m P hρ hχ hP τ hτ) hB).bil
        (ViaQuot.ofV ρ _ ((localLevelEdgeCoeffsResEquiv ιv hιv p s χ P m hρ hχ hP).symm a))
        (ViaQuot.ofV ρ _ ((localLevelEdgeCoeffsResEquiv ιv hιv p s χ P m hρ hχ hP).symm b)) := by
  have h := localEdgePairing_res ιv hιv p s χ P m hρ hχ hP τ hτ
    ((localLevelEdgeCoeffsResEquiv ιv hιv p s χ P m hρ hχ hP).symm a)
    ((localLevelEdgeCoeffsResEquiv ιv hιv p s χ P m hρ hχ hP).symm b)
  have hab := congrArg₂ (fun a' b' ↦ fromLocalLevelMod ιv p s χ ⊤ m
      (fpVal (geomKernel (ρ.comp ιv)) (LocalLevelMod ιv p s χ ⊤ m)
        ((localEdgePairing ιv hιv p s χ P m hρ hχ hP τ hτ).bil a' b')))
    ((localLevelEdgeCoeffsResEquiv ιv hιv p s χ P m hρ hχ hP).apply_symm_apply a)
    ((localLevelEdgeCoeffsResEquiv ιv hιv p s χ P m hρ hχ hP).apply_symm_apply b)
  exact congrArg (fun z ↦ rootHom hpS hN hζ (levelEv p s χ m z)) (hab.symm.trans h)

end EdgeRoot

section StepBGal

open TauCeti.ContCohomology

variable {K : Type} [Field K] [NumberField K] {Kb : Type} [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] [CharZero Kb] {D : Type} [Group D] [TopologicalSpace D]
  [IsTopologicalGroup D] [CompactSpace D] (S : Finset ℕ) {p : ℕ} [Fact p.Prime]
  {ρ : PartI.GalS K Kb (S : Set ℕ) →* ContinuousOut D}
  {k : Type} [Field k] [Algebra K k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
  (ι : Kb →ₐ[K] AlgebraicClosure k)

/-- **Step B**, for odd `p`: a class `Y` of `H¹(Π_v ⧸ incl(Δ)_v, V_v)` orthogonal, for the pairing
of the edge coefficients through a perfect trace pairing, to the localizations of all classes of
`H¹(Π ⧸ incl(Δ), V)` is such a localization. This is Poitou–Tate at one place for the self-dual
module `V` (`exists_locS_eq_of_forall_rootPairing_cup_eq_zero`), transported along
`G_{K,S} ≃ Π ⧸ incl(Δ)` and `G_k ≃ Π_v ⧸ incl(Δ)_v`. -/
theorem exists_localizeLevelEdge_eq_of_forall_cup_eq_zero (hp : Odd p) (hpS : p ∈ S)
    (s : AbelianSplitting ρ) (χ : PartI.GalS K Kb (S : Set ℕ) →* ℤ_[p]ˣ)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hcyc : ∀ g, χ ((Standard.galSMk (K := K) (Kb := Kb) (S : Set ℕ)).toMonoidHom g) =
      cyclotomicCharacter Kb p g.toRingEquiv)
    (hk : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤)
    (ιv : Field.absoluteGaloisGroup k →* PartI.GalS K Kb (S : Set ℕ)) (hιv : Continuous ιv)
    (hιvS : ιv = (Standard.decompHomS ι (S : Set ℕ) :
      Field.absoluteGaloisGroup k →* PartI.GalS K Kb (S : Set ℕ)))
    (P : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ P)] (hP : IsOpen (P : Set (Gamma ρ))) (m : ℕ)
    [CompactSpace (OuterPullback ρ)] [CompactSpace (OuterPullback (ρ.comp ιv))]
    [Finite (levelEdgeCoeffs p s χ P m hρ hχ hP).V]
    (τ : continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m)) →+
      LevelMod p s χ ⊤ m)
    (hτ : ∀ (g : OuterPullback ρ) z,
      τ (Standard.conjH (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m) 2 g z) = g • τ z)
    (hperf : ∀ f : continuousCohomology 1 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s χ P m))
        →+ LevelMod p s χ ⊤ m,
      ∃! b, ∀ a, τ (((levelDotPairing p s χ P m).res (geomKernel ρ).subtype).cup 1 1 a b) = f a)
    (Y : continuousCohomology 1 (ofDiscreteModule ℤ
      (OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv))
      (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).V))
    (hY : ∀ c : LevelEdgeH p s χ P hρ hχ hP m,
      (localEdgePairing ιv hιv p s χ P m hρ hχ hP τ hτ).cup 1 1 Y
        (localizeLevelEdge ιv hιv p s χ P m hρ hχ hP c) = 0) :
    ∃ c, localizeLevelEdge ιv hιv p s χ P m hρ hχ hP c = Y := by
  subst hιvS
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  have := ViaQuot.continuousSMul ρ (levelEdgeCoeffs p s χ P m hρ hχ hP).V
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed K
  have : NeZero (p : Kb) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Kb (p ^ m)
  have hN := pow_dvd_card_aug (PartI.GalS K Kb (S : Set ℕ))
    (ViaQuot ρ (levelEdgeCoeffs p s χ P m hρ hχ hP).V) p m
  have hB : ∀ (σ : Gal(Kb/K)) (v w : ViaQuot ρ (levelEdgeCoeffs p s χ P m hρ hχ hP).V),
      galPairing p s χ m P hρ hχ hP τ hτ (Standard.galSMk (S : Set ℕ) σ • v)
          (Standard.galSMk (S : Set ℕ) σ • w) =
        PadicInt.toZModPow m ((cyclotomicCharacter Kb p σ.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) *
          galPairing p s χ m P hρ hχ hP τ hτ v w := by
    intro σ v w
    obtain ⟨x, hx⟩ :=
      QuotientGroup.mk_surjective (toQuotientGeomKernel ρ (Standard.galSMk (S : Set ℕ) σ))
    have hpx : OuterPullback.proj ρ x = Standard.galSMk (S : Set ℕ) σ :=
      (quotientGeomKernelEquiv_mk ρ x).symm.trans
        ((congrArg (quotientGeomKernelEquiv ρ) hx).trans (quotE_toQuotientGeomKernel ρ _))
    change galPairing p s χ m P hρ hχ hP τ hτ
        (toQuotientGeomKernel ρ (Standard.galSMk (S : Set ℕ) σ) • ViaQuot.toV ρ _ v)
        (toQuotientGeomKernel ρ (Standard.galSMk (S : Set ℕ) σ) • ViaQuot.toV ρ _ w) = _
    rw [← hx, galPairing_smul, hpx]
    exact congrArg (fun u : ℤ_[p]ˣ ↦ PadicInt.toZModPow m (u : ℤ_[p]) *
      galPairing p s χ m P hρ hχ hP τ hτ v w) (hcyc σ)
  have hloc (w : continuousCohomology 1 (ofDiscreteModule ℤ (PartI.GalS K Kb (S : Set ℕ))
      (ViaQuot ρ (levelEdgeCoeffs p s χ P m hρ hχ hP).V))) :
      (Standard.locS ι (S : Set ℕ) (ofDiscreteModule ℤ (PartI.GalS K Kb (S : Set ℕ))
        (ViaQuot ρ (levelEdgeCoeffs p s χ P m hρ hχ hP).V)) 1).hom w =
      toGalV _ hιv p s χ P m hρ hχ hP
        (localizeLevelEdge _ hιv p s χ P m hρ hχ hP (fromGal p s χ P m hρ hχ hP w)) :=
    (toGalV_localizeLevelEdge_fromGal _ hιv p s χ P m hρ hχ hP w).symm
  have hx : ∀ w : continuousCohomology 1 (ofDiscreteModule ℤ (PartI.GalS K Kb (S : Set ℕ))
      (ViaQuot ρ (levelEdgeCoeffs p s χ P m hρ hχ hP).V)),
      ((rootPairing (V := ViaQuot ρ (levelEdgeCoeffs p s χ P m hρ hχ hP).V)
        (Finset.mem_coe.mpr hpS) hN hζ (galPairing p s χ m P hρ hχ hP τ hτ) hB).res
        (Standard.decompHomS ι (S : Set ℕ) :
          Field.absoluteGaloisGroup k →* PartI.GalS K Kb (S : Set ℕ))).cup 1 1
        (toGalV _ hιv p s χ P m hρ hχ hP Y) ((Standard.locS ι (S : Set ℕ) _ 1).hom w) = 0 := by
    intro w
    refine (congrArg (((rootPairing (V := ViaQuot ρ (levelEdgeCoeffs p s χ P m hρ hχ hP).V)
        (Finset.mem_coe.mpr hpS) hN hζ (galPairing p s χ m P hρ hχ hP τ hτ) hB).res
        (Standard.decompHomS ι (S : Set ℕ) :
          Field.absoluteGaloisGroup k →* PartI.GalS K Kb (S : Set ℕ))).cup 1 1
        (toGalV _ hιv p s χ P m hρ hχ hP Y)) (hloc w)).trans ?_
    exact cup_toGalV_eq_zero _ hιv p s χ P m hρ hχ hP
      (localEdgePairing _ hιv p s χ P m hρ hχ hP τ hτ) _
      (edgeRootMap (Finset.mem_coe.mpr hpS) hN hζ _ s χ)
      (edgeRootMap_smul (Finset.mem_coe.mpr hpS) hN hζ s χ ι _ (fun _ ↦ rfl) hcyc)
      (edgeRootMap_localEdgePairing (Finset.mem_coe.mpr hpS) hN hζ _ s χ P hρ hχ hP hιv τ hτ hB)
      Y _ (hY _)
  obtain ⟨y, hy⟩ := exists_locS_eq_of_forall_rootPairing_cup_eq_zero S hp hpS
    (V := ViaQuot ρ (levelEdgeCoeffs p s χ P m hρ hχ hP).V)
    (fun v ↦ pow_nsmul_levelEdgeCoeffs p s χ m P hρ hχ hP v)
    (galPairing p s χ m P hρ hχ hP τ hτ) hB
    (galPairing_perfect p s χ m P hρ hχ hP τ hτ hperf) hζ k hk ι
    (toGalV _ hιv p s χ P m hρ hχ hP Y) hx
  refine ⟨fromGal p s χ P m hρ hχ hP y, ?_⟩
  have h := congrArg (fromGalV _ hιv p s χ P m hρ hχ hP) ((hloc y).symm.trans hy)
  rwa [fromGalV_toGalV, fromGalV_toGalV] at h

end StepBGal

end SectionConjecture

