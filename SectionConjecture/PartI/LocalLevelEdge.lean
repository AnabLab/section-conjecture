import SectionConjecture.Foundations.HochschildSerreRestriction
import SectionConjecture.PartI.MetroClassesCore
import SectionConjecture.PartI.LocalGamma

/-!
# Local edge classes of the restricted permutation modules

Draft §5, splitglobal.tex l.331–375 (the local group `Π_v` of P3 and Poitou–Tate on its middle
graded piece). The coefficients there are the restriction to `Π_v` of the global permutation
module `ℤ_p[Γ/P](1)`, not a permutation module of the local `Γ_v`. This file sets up their
finite levels and Hochschild–Serre edge classes, for a homomorphism `ιv : H → G`, such as the
decomposition map `G_k → G_{K,S}`, and the local group `Π_v = OuterPullback (ρ.comp ιv)`.

* `LocalLevelMod`: `ℤ/p^m[Γ/P](1)` as a discrete module of `Π_v`, through
  `OuterPullback.comap : Π_v → Π`. Its discrete representation is the restriction of
  `levelModRep` by definition (`res_levelModRep_eq`).
* `localReduceH`: reduction `Hⁿ(Π_v, ℤ_p[Γ/P](1)) → Hⁿ(Π_v, ℤ/p^m[Γ/P](1))`.
* `localLevelEdgeMod`: the edge class at level `m` in
  `H¹(Π_v ⧸ incl(Δ), H¹(incl(Δ), ℤ/p^m[Γ/P](1)))` of the reduction of a class of
  `H²(Π_v, ℤ_p[Γ/P](1))`, the local counterpart of `levelEdgeMod` (l.354–355, "the edge
  calculation").
* `localLevelEdgeMod_comap`: the local edge class of the restriction of a class of geometric
  degree zero is the localization `localizeLevelEdge` of its global edge class.
* `localLevelEdgeCast_localLevelEdgeMod`: the local edge classes are compatible in `m`, and
  `localizeLevelEdge_levelEdgeCast`: so is their comparison `localizeLevelEdge` with the
  global ones.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Foundations.HochschildSerre

open scoped Semidirect

section LocalLevel

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (ιv : H →* G)
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (P : Subgroup (Gamma ρ))
  (m : ℕ)

/-- **`ℤ/p^m[Γ/P](1)` as a module of the local group** `Π_v = OuterPullback (ρ.comp ιv)`
(draft §5, splitglobal.tex l.331–346): `LevelMod`, with `Π_v` acting through
`OuterPullback.comap : Π_v → Π` (`LocalLevelMod.instDistribMulAction`). -/
@[nolint unusedArguments]
def LocalLevelMod (_ιv : H →* G) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ)
    (χ : G →* ℤ_[p]ˣ) (P : Subgroup (Gamma ρ)) (m : ℕ) : Type :=
  LevelMod p s χ P m

namespace LocalLevelMod

instance : AddCommGroup (LocalLevelMod ιv p s χ P m) :=
  inferInstanceAs (AddCommGroup (LevelMod p s χ P m))

instance : TopologicalSpace (LocalLevelMod ιv p s χ P m) := ⊥

instance : DiscreteTopology (LocalLevelMod ιv p s χ P m) := ⟨rfl⟩

instance instDistribMulAction :
    DistribMulAction (OuterPullback (ρ.comp ιv)) (LocalLevelMod ιv p s χ P m) :=
  DistribMulAction.compHom (LevelMod p s χ P m) (OuterPullback.comap ρ ιv)

end LocalLevelMod

omit [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
/-- The discrete representation of `Π_v` on `LocalLevelMod` is the restriction of
`levelModRep` along `Π_v → Π`. -/
theorem res_levelModRep_eq :
    TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m) =
      ofDiscreteModule ℤ (OuterPullback (ρ.comp ιv)) (LocalLevelMod ιv p s χ P m) :=
  rfl

/-- **`ℤ/p^m[Γ/P](1)` is a smooth `Π_v`-module**, for continuous `ρ`, `χ` and `ιv` and an open
subgroup `P` of finite index (`LevelMod.continuousSMul`). -/
theorem LocalLevelMod.continuousSMul (hρ : Continuous ρ) (hχ : Continuous χ)
    (hP : IsOpen (P : Set (Gamma ρ))) [Finite (Gamma ρ ⧸ P)] (hιv : Continuous ιv) :
    ContinuousSMul (OuterPullback (ρ.comp ιv)) (LocalLevelMod ιv p s χ P m) := by
  have h := LevelMod.continuousSMul p s χ P m hρ hχ hP
  rw [continuousSMul_iff_stabilizer_isOpen] at h ⊢
  intro φ
  exact (h (φ : LevelMod p s χ P m)).preimage (OuterPullback.continuous_comap ρ ιv hιv)

/-- The coefficients of the local edge map at level `m`: `M = ℤ/p^m[Γ/P](1)` over `Π_v`,
`N = incl(Δ)` and `V = H¹(N, M)`, the local counterpart of `levelEdgeCoeffs`. -/
def localLevelEdgeCoeffs [CompactSpace D] (hρ : Continuous ρ) (hχ : Continuous χ)
    (hP : IsOpen (P : Set (Gamma ρ))) [Finite (Gamma ρ ⧸ P)] (hιv : Continuous ιv) :
    EdgeCoefficients (OuterPullback (ρ.comp ιv)) (geomKernel (ρ.comp ιv)) :=
  haveI := LocalLevelMod.continuousSMul ιv p s χ P m hρ hχ hP hιv
  haveI := compactSpace_geomKernel (ρ.comp ιv)
  EdgeCoefficients.canonical (geomKernel (ρ.comp ιv)) (LocalLevelMod ιv p s χ P m)

/-- **Reduction** `ℤ_p[Γ/P](1) → ℤ/p^m[Γ/P](1)` over `Π_v`: the restriction of `levelReduce`. -/
def localLevelReduce [Finite (Gamma ρ ⧸ P)] :
    TopRep.restrictScalarsInt.obj (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P)) ⟶
      TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m) :=
  (TopRep.resFunctor (OuterPullback.comap ρ ιv)).map (levelReduce p s χ P m)

/-- **Reduction on the cohomology of `Π_v`**
`Hⁿ(Π_v, ℤ_p[Γ/P](1)) → Hⁿ(Π_v, ℤ/p^m[Γ/P](1))`, the local counterpart of `reduceH`. -/
def localReduceH [Finite (Gamma ρ ⧸ P)] (n : ℕ)
    (c : continuousCohomology n (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P))) :
    continuousCohomology n (TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)) :=
  ContinuousCohomology.map (ContinuousMonoidHom.id _) (localLevelReduce ιv p s χ P m) n
    ((ContCohomology.restrictScalarsIntEquiv _ n).symm c)

/-- **The local edge class at level `m`** (draft §5, splitglobal.tex l.338–346 and l.354–355):
the Hochschild–Serre edge class in `H¹(Π_v ⧸ incl(Δ), H¹(incl(Δ), ℤ/p^m[Γ/P](1)))` of the
reduction mod `p^m` of `Y ∈ H²(Π_v, ℤ_p[Γ/P](1))`. It is the edge class of the middle graded
piece when `Y` has geometric degree zero, and it vanishes exactly when the reduction of `Y` is
inflated from `Π_v ⧸ incl(Δ)` (`Foundations.HochschildSerre.edge_eq_zero_iff`). -/
def localLevelEdgeMod [CompactSpace D] [CompactSpace (OuterPullback (ρ.comp ιv))]
    [TotallyDisconnectedSpace (OuterPullback (ρ.comp ιv))] (hρ : Continuous ρ)
    (hχ : Continuous χ) (hP : IsOpen (P : Set (Gamma ρ))) [Finite (Gamma ρ ⧸ P)]
    (hιv : Continuous ιv)
    (Y : continuousCohomology 2 (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P))) :
    continuousCohomology 1
      (ofDiscreteModule ℤ (OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv))
        (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).V) :=
  edge (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv) (localReduceH ιv p s χ P m 2 Y)

end LocalLevel

section GeomKernelComap

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (ι : H →* G) (hι : Continuous ι)

omit [CompactSpace D] [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- `Π_v → Π` maps `incl(Δ)` for `Π_v` into `incl(Δ)` for `Π`. -/
theorem comapHom_mem_geomKernel (x : geomKernel (ρ.comp ι)) :
    OuterPullback.comapHom ρ ι hι x ∈ geomKernel ρ := by
  obtain ⟨d, hd⟩ := x.2
  exact ⟨d, by rw [← hd, OuterPullback.comapHom_apply, OuterPullback.comap_incl]⟩

omit [CompactSpace D] in
/-- `incl(Δ)` for `Π_v = OuterPullback (ρ ∘ ι)` maps to `incl(Δ)` for `Π = OuterPullback ρ`. -/
def geomKernelComap : geomKernel (ρ.comp ι) →ₜ* geomKernel ρ where
  toMonoidHom := ((OuterPullback.comapHom ρ ι hι : OuterPullback (ρ.comp ι) →* OuterPullback ρ).comp
    (geomKernel (ρ.comp ι)).subtype).codRestrict (geomKernel ρ)
      (comapHom_mem_geomKernel ι hι)
  continuous_toFun :=
    ((OuterPullback.comapHom ρ ι hι).continuous.comp continuous_subtype_val).subtype_mk _

omit [CompactSpace D] in
/-- The arithmetic quotient map `Π_v / Δ → Π / Δ` induced by restriction. -/
def quotientGeomKernelComap :
    (OuterPullback (ρ.comp ι) ⧸ geomKernel (ρ.comp ι)) →ₜ* (OuterPullback ρ ⧸ geomKernel ρ) where
  toMonoidHom := QuotientGroup.map _ _ (OuterPullback.comapHom ρ ι hι).toMonoidHom
    (fun x hx ↦ comapHom_mem_geomKernel ι hι ⟨x, hx⟩)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk (geomKernel (ρ.comp ι))).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp (OuterPullback.comapHom ρ ι hι).continuous)

omit [CompactSpace D] [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- The map of arithmetic quotients corresponds to `ι` under the identifications
`Π_v / Δ ≃ H` and `Π / Δ ≃ G`. This is the square used to restrict a Tate system. -/
theorem quotientGeomKernelComap_toQuotientGeomKernel [CompactSpace (OuterPullback ρ)]
    [CompactSpace (OuterPullback (ρ.comp ι))] [T2Space H] [T2Space G] (x : H) :
    quotientGeomKernelComap (ρ := ρ) ι hι (toQuotientGeomKernel (ρ.comp ι) x) =
      toQuotientGeomKernel ρ (ι x) := by
  have he (y : OuterPullback (ρ.comp ι) ⧸ geomKernel (ρ.comp ι)) :
      quotientGeomKernelEquiv ρ (quotientGeomKernelComap ι hι y) =
        ι (quotientGeomKernelEquiv (ρ.comp ι) y) := by
    induction y using QuotientGroup.induction_on with
    | H g => exact OuterPullback.proj_comap ρ ι g
  apply (quotientGeomKernelEquiv ρ).injective
  rw [he]
  change ι (quotientGeomKernelEquiv (ρ.comp ι) ((quotientGeomKernelEquiv (ρ.comp ι)).symm x)) =
    quotientGeomKernelEquiv ρ ((quotientGeomKernelEquiv ρ).symm (ι x))
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

omit [CompactSpace D] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H]
  [IsTopologicalGroup H] in
/-- An element of `incl(Δ) ⊆ Π` lifts to `Π_v` with trivial Galois component. -/
theorem geomKernelComapInv_mem (x : geomKernel ρ) :
    (((x : OuterPullback ρ) : ContinuousAut D × G).1, (1 : H)) ∈ outerPullback (ρ.comp ι) := by
  obtain ⟨d, hd⟩ := x.2
  change ContinuousOut.mk ((x : OuterPullback ρ) : ContinuousAut D × G).1 = (ρ.comp ι) 1
  rw [_root_.map_one, ← hd]
  exact (OuterPullback.incl ρ d).2.trans (_root_.map_one ρ)

omit [CompactSpace D] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H]
  [IsTopologicalGroup H] in
/-- The lift of `geomKernelComapInv_mem` lies in `incl(Δ)` of `Π_v`. -/
theorem geomKernelComapInv_mem' (x : geomKernel ρ) :
    (⟨_, geomKernelComapInv_mem ι x⟩ : OuterPullback (ρ.comp ι)) ∈ geomKernel (ρ.comp ι) := by
  obtain ⟨d, hd⟩ := x.2
  exact ⟨d, Subtype.ext (Prod.ext
    (congrArg (fun y : OuterPullback ρ ↦ (y : ContinuousAut D × G).1) hd) rfl)⟩

omit [CompactSpace D] in
/-- `incl(Δ)` for `Π_v` and for `Π` are the same group: `geomKernelComap` is an isomorphism, with
inverse `(a, 1) ↦ (a, 1)`. -/
def geomKernelComapEquiv : geomKernel (ρ.comp ι) ≃ₜ* geomKernel ρ where
  toFun := geomKernelComap ι hι
  invFun x := ⟨_, geomKernelComapInv_mem' ι x⟩
  left_inv y := by
    obtain ⟨d, hd⟩ := y.2
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    change (1 : H) = ((y : OuterPullback (ρ.comp ι)) : ContinuousAut D × H).2
    exact congrArg (fun z : OuterPullback (ρ.comp ι) ↦ (z : ContinuousAut D × H).2) hd
  right_inv x := by
    obtain ⟨d, hd⟩ := x.2
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    change ι 1 = ((x : OuterPullback ρ) : ContinuousAut D × G).2
    rw [_root_.map_one]
    exact congrArg (fun z : OuterPullback ρ ↦ (z : ContinuousAut D × G).2) hd
  map_mul' := map_mul (geomKernelComap ι hι)
  continuous_toFun := (geomKernelComap ι hι).continuous
  continuous_invFun := ((((continuous_fst.comp (continuous_subtype_val.comp
    continuous_subtype_val)).prodMk continuous_const).subtype_mk _).subtype_mk _)

omit [CompactSpace D] [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- `geomKernelComapEquiv` is inverse to the map `Π_v → Π` on the geometric kernels. -/
theorem comap_geomKernelComapEquiv_symm (n : geomKernel ρ) :
    OuterPullback.comap ρ ι ((geomKernelComapEquiv ι hι).symm n : OuterPullback (ρ.comp ι)) =
      n :=
  congrArg Subtype.val ((geomKernelComapEquiv ι hι).apply_symm_apply n)

end GeomKernelComap

section LocalRes

open TauCeti.ContCohomology

private theorem restrictScalarsInt_map_symm {k : Type} [CommRing k] [TopologicalSpace k]
    {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {X : TopRep.{0} k G}
    {Y : TopRep.{0} k H} (φ : H →ₜ* G) (f : TopRep.res (φ : H →* G) X ⟶ Y)
    (n : ℕ) (z : continuousCohomology n X) :
    ContinuousCohomology.map φ (TopRep.resRestrictScalarsIntMap (φ : H →* G) f) n
        ((restrictScalarsIntEquiv X n).symm z) =
      (restrictScalarsIntEquiv Y n).symm (ContinuousCohomology.map φ f n z) := by
  apply (restrictScalarsIntEquiv Y n).injective
  rw [AddEquiv.apply_symm_apply, restrictScalarsIntEquiv_apply]
  have h := congrArg (fun F ↦ F ((restrictScalarsIntEquiv X n).symm z))
    (map_comp_restrictScalarsIntIso_hom_of_hom φ f n)
  simp only [CategoryTheory.comp_apply] at h
  refine h.trans ?_
  change (ContinuousCohomology.map φ f n) ((restrictScalarsIntEquiv X n)
    ((restrictScalarsIntEquiv X n).symm z)) = _
  rw [AddEquiv.apply_symm_apply]

private theorem canonical_e_apply {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] [CompactSpace N]
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] (z : H1 N M) :
    (EdgeCoefficients.canonical N M).e (explicitH1AddEquivContinuousCohomology N M z) =
      CanonicalV.equiv N M z :=
  congrArg (CanonicalV.equiv N M) ((explicitH1AddEquivContinuousCohomology N M).symm_apply_apply z)

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (ιv : H →* G)
  (hιv : Continuous ιv) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (P : Subgroup (Gamma ρ)) (m : ℕ)

omit [CompactSpace D] in
/-- The identity `ℤ/p^m[Γ/P](1) → ℤ/p^m[Γ/P](1)` from `Π` to `Π_v`, equivariant along
`Π_v → Π` (`toLocalLevelMod_smul`). -/
def toLocalLevelMod : LevelMod p s χ P m →+ LocalLevelMod ιv p s χ P m :=
  AddMonoidHom.id _

omit [CompactSpace D] [IsTopologicalGroup G] [IsTopologicalGroup H] in
theorem toLocalLevelMod_smul (g : OuterPullback (ρ.comp ιv)) (φ : LevelMod p s χ P m) :
    toLocalLevelMod ιv p s χ P m (OuterPullback.comapHom ρ ιv hιv g • φ) =
      g • toLocalLevelMod ιv p s χ P m φ :=
  rfl

variable [Finite (Gamma ρ ⧸ P)] (hρ : Continuous ρ) (hχ : Continuous χ)
  (hP : IsOpen (P : Set (Gamma ρ)))

/-- **Restriction of the edge coefficients** `H¹(Δ, ℤ/p^m[Γ/P](1)) → H¹(Δ, ℤ/p^m[Γ/P](1))`
from `Π` to `Π_v`, along `incl(Δ)_v → incl(Δ)` (`geomKernelComap`). -/
def localLevelEdgeCoeffsRes :
    (levelEdgeCoeffs p s χ P m hρ hχ hP).V →+
      (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).V :=
  haveI := LevelMod.continuousSMul p s χ P m hρ hχ hP
  haveI := LocalLevelMod.continuousSMul ιv p s χ P m hρ hχ hP hιv
  explicitMap1 (geomKernel ρ) (LevelMod p s χ P m) (geomKernel (ρ.comp ιv))
    (LocalLevelMod ιv p s χ P m) (geomKernelComap ιv hιv) (toLocalLevelMod ιv p s χ P m)
    continuous_of_discreteTopology fun g φ ↦ toLocalLevelMod_smul ιv hιv p s χ P m g φ

/-- The restriction of the edge coefficients is equivariant along `Π_v / Δ → Π / Δ`. -/
theorem localLevelEdgeCoeffsRes_smul
    (a : OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv))
    (v : (levelEdgeCoeffs p s χ P m hρ hχ hP).V) :
    localLevelEdgeCoeffsRes ιv hιv p s χ P m hρ hχ hP (quotientGeomKernelComap ιv hιv a • v) =
      a • localLevelEdgeCoeffsRes ιv hιv p s χ P m hρ hχ hP v := by
  have := LevelMod.continuousSMul p s χ P m hρ hχ hP
  have := LocalLevelMod.continuousSMul ιv p s χ P m hρ hχ hP hιv
  induction a using QuotientGroup.induction_on with
  | H g =>
    have h := explicitMap1_conj (OuterPullback.comapHom ρ ιv hιv) (geomKernelComap ιv hιv)
      (fun _ ↦ rfl) (toLocalLevelMod ιv p s χ P m) (toLocalLevelMod_smul ιv hιv p s χ P m)
      (fun n z ↦ toLocalLevelMod_smul ιv hιv p s χ P m n z) g
    exact h v

private theorem localLevelEdgeCoeffsRes_comm
    (x : H1 (geomKernel ρ) (levelEdgeCoeffs p s χ P m hρ hχ hP).M) :
    localLevelEdgeCoeffsRes ιv hιv p s χ P m hρ hχ hP
        ((levelEdgeCoeffs p s χ P m hρ hχ hP).e (explicitH1AddEquivContinuousCohomology _ _ x)) =
      (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).e
        (explicitH1AddEquivContinuousCohomology _ _
          (explicitMap1 (geomKernel ρ) (levelEdgeCoeffs p s χ P m hρ hχ hP).M
            (geomKernel (ρ.comp ιv)) (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).M
            (geomKernelComap ιv hιv) (toLocalLevelMod ιv p s χ P m) continuous_of_discreteTopology
            (fun g φ ↦ toLocalLevelMod_smul ιv hιv p s χ P m g φ) x)) := by
  have := LevelMod.continuousSMul p s χ P m hρ hχ hP
  have := LocalLevelMod.continuousSMul ιv p s χ P m hρ hχ hP hιv
  have := compactSpace_geomKernel ρ
  have := compactSpace_geomKernel (ρ.comp ιv)
  have he := canonical_e_apply (geomKernel ρ) (LevelMod p s χ P m)
  have he' := canonical_e_apply (geomKernel (ρ.comp ιv)) (LocalLevelMod ιv p s χ P m)
  refine (congrArg (localLevelEdgeCoeffsRes ιv hιv p s χ P m hρ hχ hP) (he x)).trans ?_
  exact (he' (localLevelEdgeCoeffsRes ιv hιv p s χ P m hρ hχ hP x)).symm

omit [CompactSpace D] in
/-- Reduction modulo `p^m` commutes with restriction from `Π` to `Π_v`. -/
theorem localReduceH_comap (n : ℕ) (z : continuousCohomology n (twistPermRep p s χ P)) :
    ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιv)
        (ofDiscreteModulePair _ (toLocalLevelMod ιv p s χ P m).toIntLinearMap
          (toLocalLevelMod_smul ιv hιv p s χ P m)) n (reduceH p s χ P m n z) =
      localReduceH ιv p s χ P m n
        (ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιv)
          (Y := TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P)) (𝟙 _) n z) := by
  have h := restrictScalarsInt_map_symm
    (Y := TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P))
    (OuterPullback.comapHom ρ ιv hιv) (𝟙 _) n z
  unfold localReduceH
  rw [← h]
  exact (ConcreteCategory.congr_hom (TauCeti.ContinuousCohomology.map_comp_coeffMap
    (OuterPullback.comapHom ρ ιv hιv) (TopRep.resRestrictScalarsIntMap _ (𝟙 _))
    (ofDiscreteModulePair _ (toLocalLevelMod ιv p s χ P m).toIntLinearMap
      (toLocalLevelMod_smul ιv hιv p s χ P m))
    (levelReduce p s χ P m) (localLevelReduce ιv p s χ P m) rfl n) _).symm

variable [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]

/-- **Localization of edge classes** `ψ_m : H¹(Π / Δ, V_m) → H¹(Π_v / Δ, V_m)` (draft §5,
splitglobal.tex l.354–357, "the localization of the middle term"): pullback along
`Π_v / Δ → Π / Δ` (`quotientGeomKernelComap`) and the restriction of the coefficients
(`localLevelEdgeCoeffsRes`). -/
def localizeLevelEdge :
    LevelEdgeH p s χ P hρ hχ hP m →+
      continuousCohomology 1 (ofDiscreteModule ℤ
        (OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv))
        (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).V) where
  toFun c := ContinuousCohomology.map (quotientGeomKernelComap ιv hιv)
    (ofDiscreteModulePair _ (localLevelEdgeCoeffsRes ιv hιv p s χ P m hρ hχ hP).toIntLinearMap
      (localLevelEdgeCoeffsRes_smul ιv hιv p s χ P m hρ hχ hP)) 1 c
  map_zero' := map_zero _
  map_add' := map_add _

variable [T2Space (OuterPullback ρ)] [CompactSpace (OuterPullback (ρ.comp ιv))]
  [TotallyDisconnectedSpace (OuterPullback (ρ.comp ιv))]

/-- **Localization of edge classes** (draft §5, splitglobal.tex l.354–357): restricting a class
of geometric degree zero from `Π` to `Π_v` and taking its local edge class at level `m` gives
the image of its edge class under `Π_v / Δ → Π / Δ` and the restriction of the coefficients. -/
theorem localLevelEdgeMod_comap (hc : Subgroup.center D = ⊥)
    (z : continuousCohomology 2 (twistPermRep p s χ P))
    (hz : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z = 0) :
    localizeLevelEdge ιv hιv p s χ P m hρ hχ hP (levelEdgeMod p s χ P hρ hχ hP m z) =
      localLevelEdgeMod ιv p s χ P m hρ hχ hP hιv
        (ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιv)
          (Y := TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P)) (𝟙 _) 2 z) := by
  have hN := (isCompact_iff_compactSpace.mpr (compactSpace_geomKernel ρ)).isClosed
  have hx := reduceH_mem_restrictionKernel p s χ P hc m z hz
  refine (map_edge (C := levelEdgeCoeffs p s χ P m hρ hχ hP)
    (B := localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv)
    (OuterPullback.comapHom ρ ιv hιv) (geomKernelComap ιv hιv) (quotientGeomKernelComap ιv hιv)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (toLocalLevelMod ιv p s χ P m)
    (toLocalLevelMod_smul ιv hιv p s χ P m)
    (localLevelEdgeCoeffsRes ιv hιv p s χ P m hρ hχ hP)
    (localLevelEdgeCoeffsRes_smul ιv hιv p s χ P m hρ hχ hP)
    (localLevelEdgeCoeffsRes_comm ιv hιv p s χ P m hρ hχ hP) hN hx).trans ?_
  exact congrArg (edge _) (localReduceH_comap ιv hιv p s χ P m 2 z)

end LocalRes

section LocalCast

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (ιv : H →* G)
  (hιv : Continuous ιv) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (P : Subgroup (Gamma ρ)) {m m' : ℕ} (h : m ≤ m')

omit [CompactSpace D] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
/-- `levelModCast` as a map of discrete `Π_v`-modules. -/
def localLevelModCastHom :
    LocalLevelMod ιv p s χ P m' →+[OuterPullback (ρ.comp ιv)] LocalLevelMod ιv p s χ P m :=
  { (levelModCastHom p s χ P h : LevelMod p s χ P m' →+ LevelMod p s χ P m) with
    map_smul' := fun g φ ↦ (levelModCastHom p s χ P h).map_smul (OuterPullback.comap ρ ιv g) φ }

omit [CompactSpace D] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H] in
/-- **Reduction between finite levels over `Π_v`**: the restriction of `levelModCast`. -/
def localLevelModCast :
    TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m') ⟶
      TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m) :=
  (TopRep.resFunctor (OuterPullback.comap ρ ιv)).map (levelModCast p s χ P h)

variable [Finite (Gamma ρ ⧸ P)]

omit [CompactSpace D] [IsTopologicalGroup G] in
/-- Reduction on the cohomology of `Π_v` is compatible with the transitions between finite
levels. -/
theorem localLevelModCast_localReduceH (n : ℕ)
    (Y : continuousCohomology n
      (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P))) :
    ContinuousCohomology.map (ContinuousMonoidHom.id _) (localLevelModCast ιv p s χ P h) n
      (localReduceH ιv p s χ P m' n Y) = localReduceH ιv p s χ P m n Y := by
  have hr : localLevelReduce ιv p s χ P m' ≫ localLevelModCast ιv p s χ P h =
      localLevelReduce ιv p s χ P m := by
    exact TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun φ ↦ funext fun y ↦
      PadicInt.cast_toZModPow m m' h (φ y)))
  unfold localReduceH
  rw [← CategoryTheory.comp_apply, ← ContinuousCohomology.map_id_comp]
  erw [hr]

omit [CompactSpace D] [IsTopologicalGroup G] in
/-- Reduction over `Π_v` preserves geometric degree zero. -/
theorem map_incl_localReduceH_eq_zero (m n : ℕ)
    (Y : continuousCohomology n
      (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P)))
    (hY : ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp ιv)) (𝟙 _) n Y = 0) :
    ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp ιv)) (𝟙 _) n
      (localReduceH ιv p s χ P m n Y) = 0 := by
  have h := congrArg (fun f ↦ f ((ContCohomology.restrictScalarsIntEquiv
      (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P)) n).symm Y))
    (ContinuousCohomology.map_comp_res (OuterPullback.inclHom (ρ.comp ιv))
      (localLevelReduce ιv p s χ P m) n)
  simp only [CategoryTheory.comp_apply] at h
  rw [localReduceH, h, map_restrictScalarsIntEquiv_symm_eq_zero _ _ n Y hY, map_zero]

omit [IsTopologicalGroup G] in
/-- For a centre-free `Δ`, the reduction over `Π_v` of a class of geometric degree zero lies in
`H²(Π_v, M)₁` for `N = incl(Δ)`. -/
theorem localReduceH_mem_restrictionKernel [T2Space (OuterPullback (ρ.comp ιv))]
    (hc : Subgroup.center D = ⊥) (m : ℕ)
    (Y : continuousCohomology 2
      (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P)))
    (hY : ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp ιv)) (𝟙 _) 2 Y = 0) :
    localReduceH ιv p s χ P m 2 Y ∈
      restrictionKernel (OuterPullback (ρ.comp ιv)) (LocalLevelMod ιv p s χ P m)
        (geomKernel (ρ.comp ιv)) :=
  res_geomKernel_eq_zero (ρ.comp ιv) hc
    (TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)) 2 _
    (map_incl_localReduceH_eq_zero ιv p s χ P m 2 Y hY)

variable (hρ : Continuous ρ) (hχ : Continuous χ) (hP : IsOpen (P : Set (Gamma ρ)))

/-- The morphism of local edge coefficients `m' → m` induced by `levelModCast`. -/
def localLevelEdgeCoeffsCast :
    (localLevelEdgeCoeffs ιv p s χ P m' hρ hχ hP hιv).Hom
      (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv) :=
  haveI := LocalLevelMod.continuousSMul ιv p s χ P m hρ hχ hP hιv
  haveI := LocalLevelMod.continuousSMul ιv p s χ P m' hρ hχ hP hιv
  haveI := compactSpace_geomKernel (ρ.comp ιv)
  EdgeCoefficients.canonicalHom (geomKernel (ρ.comp ιv)) (localLevelModCastHom ιv p s χ P h)

/-- The map `H¹(Π_v ⧸ incl(Δ), V_{m'}) → H¹(Π_v ⧸ incl(Δ), V_m)` induced by `ℤ/p^{m'} → ℤ/p^m`,
the local counterpart of `levelEdgeCast`. -/
def localLevelEdgeCast :
    continuousCohomology 1 (ofDiscreteModule ℤ (OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv))
        (localLevelEdgeCoeffs ιv p s χ P m' hρ hχ hP hιv).V) →+
      continuousCohomology 1 (ofDiscreteModule ℤ
        (OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv))
        (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).V) where
  toFun y := TauCeti.ContinuousCohomology.coeffMap
    (ofDiscreteModuleMap (localLevelEdgeCoeffsCast ιv hιv p s χ P h hρ hχ hP).u.toIntLinearMap
      fun g v ↦ (localLevelEdgeCoeffsCast ιv hιv p s χ P h hρ hχ hP).u_smul g v) 1 y
  map_zero' := map_zero _
  map_add' := map_add _

/-- The local edge classes of a class of geometric degree zero are compatible in `m`. -/
theorem localLevelEdgeCast_localLevelEdgeMod [CompactSpace (OuterPullback (ρ.comp ιv))]
    [TotallyDisconnectedSpace (OuterPullback (ρ.comp ιv))] [T2Space (OuterPullback (ρ.comp ιv))]
    (hc : Subgroup.center D = ⊥)
    (Y : continuousCohomology 2
      (TopRep.res (OuterPullback.comap ρ ιv) (twistPermRep p s χ P)))
    (hY : ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp ιv)) (𝟙 _) 2 Y = 0) :
    localLevelEdgeCast ιv hιv p s χ P h hρ hχ hP
        (localLevelEdgeMod ιv p s χ P m' hρ hχ hP hιv Y) =
      localLevelEdgeMod ιv p s χ P m hρ hχ hP hιv Y := by
  have hN : IsClosed ((geomKernel (ρ.comp ιv) : Subgroup (OuterPullback (ρ.comp ιv))) :
      Set (OuterPullback (ρ.comp ιv))) := by
    have := compactSpace_geomKernel (ρ.comp ιv)
    exact (isCompact_iff_compactSpace.mpr this).isClosed
  exact (edge_coeffMap hN (localLevelEdgeCoeffsCast ιv hιv p s χ P h hρ hχ hP)
    (localReduceH_mem_restrictionKernel ιv p s χ P hc m' Y hY)).symm.trans
      (congrArg _ (localLevelModCast_localReduceH ιv p s χ P h 2 Y))

/-- The restriction of the edge coefficients commutes with the transitions between levels. -/
theorem localLevelEdgeCoeffsRes_cast (v : (levelEdgeCoeffs p s χ P m' hρ hχ hP).V) :
    localLevelEdgeCoeffsRes ιv hιv p s χ P m hρ hχ hP
        ((levelEdgeCoeffsCast p s χ P hρ hχ hP h).u v) =
      (localLevelEdgeCoeffsCast ιv hιv p s χ P h hρ hχ hP).u
        (localLevelEdgeCoeffsRes ιv hιv p s χ P m' hρ hχ hP v) := by
  induction v using QuotientAddGroup.induction_on with
  | H c => rfl

/-- Localization commutes with the transitions between levels:
`ψ_m ∘ levelEdgeCast = localLevelEdgeCast ∘ ψ_{m'}`. -/
theorem localizeLevelEdge_levelEdgeCast [CompactSpace (OuterPullback ρ)]
    [TotallyDisconnectedSpace (OuterPullback ρ)]
    (c : LevelEdgeH p s χ P hρ hχ hP m') :
    localizeLevelEdge ιv hιv p s χ P m hρ hχ hP (levelEdgeCast p s χ P hρ hχ hP h c) =
      localLevelEdgeCast ιv hιv p s χ P h hρ hχ hP
        (localizeLevelEdge ιv hιv p s χ P m' hρ hχ hP c) := by
  refine (ConcreteCategory.congr_hom (TauCeti.ContinuousCohomology.map_comp_coeffMap
    (quotientGeomKernelComap ιv hιv)
    (ofDiscreteModulePair _
      (localLevelEdgeCoeffsRes ιv hιv p s χ P m' hρ hχ hP).toIntLinearMap
      (localLevelEdgeCoeffsRes_smul ιv hιv p s χ P m' hρ hχ hP))
    (ofDiscreteModulePair _
      (localLevelEdgeCoeffsRes ιv hιv p s χ P m hρ hχ hP).toIntLinearMap
      (localLevelEdgeCoeffsRes_smul ιv hιv p s χ P m hρ hχ hP))
    (ofDiscreteModuleMap (levelEdgeCoeffsCast p s χ P hρ hχ hP h).u.toIntLinearMap
      fun g v ↦ (levelEdgeCoeffsCast p s χ P hρ hχ hP h).u_smul g v)
    (ofDiscreteModuleMap (localLevelEdgeCoeffsCast ιv hιv p s χ P h hρ hχ hP).u.toIntLinearMap
      fun g v ↦ (localLevelEdgeCoeffsCast ιv hιv p s χ P h hρ hχ hP).u_smul g v)
    ?_ 1) c).symm
  exact TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun v ↦
    localLevelEdgeCoeffsRes_cast ιv hιv p s χ P h hρ hχ hP v))

end LocalCast

end SectionConjecture
