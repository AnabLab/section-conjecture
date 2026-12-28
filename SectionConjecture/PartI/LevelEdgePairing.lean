import SectionConjecture.Standard.HochschildSerreCupEdge
import SectionConjecture.PartI.LocalLevelEdge
import SectionConjecture.PartI.MetroClassesLim
import SectionConjecture.PartI.OuterPullbackLocal
import SectionConjecture.PartI.SplitFactor

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Foundations.HochschildSerre

open scoped Semidirect

section EdgePairing

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (N : Subgroup G)
  [N.Normal] {M M' M'' : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [AddCommGroup M'] [TopologicalSpace M'] [DiscreteTopology M']
  [DistribMulAction G M'] [AddCommGroup M''] [TopologicalSpace M''] [DiscreteTopology M'']
  [DistribMulAction G M'']
  (μ : TopPairing (ofDiscreteModule ℤ G M) (ofDiscreteModule ℤ G M') (ofDiscreteModule ℤ G M''))

/-- The cup product on `N` commutes with the conjugation action of `G`. -/
theorem conjH_cup (g : G) (a : continuousCohomology 1 (ofDiscreteModule ℤ N M))
    (b : continuousCohomology 1 (ofDiscreteModule ℤ N M')) :
    Standard.conjH N M'' 2 g ((μ.res N.subtype).cup 1 1 a b) =
      (μ.res N.subtype).cup 1 1 (Standard.conjH N M 1 g a) (Standard.conjH N M' 1 g b) :=
  TopPairing.cup_map (μ.res N.subtype) (μ.res N.subtype) (N.inverseConjugationHom g) _ _ _
    (fun x y ↦ (μ.equivariant g x y).symm) 1 1 a b

variable {N} {W : Type} [AddCommGroup W] [TopologicalSpace W] [DiscreteTopology W]
  [DistribMulAction (G ⧸ N) W]

/-- **The pairing of the edge coefficients through a trace**: for edge coefficients `C`, `C'`
(`V ≅ H¹(N, M)`, `V' ≅ H¹(N, M')`), a pairing `μ : M × M' → M''` and an equivariant map
`τ : H²(N, M'') → W`, the pairing `V × V' → W`, `(e a, e' b) ↦ τ (a ⌣ b)`, of `G ⧸ N`-modules. -/
def edgePairing (C C' : EdgeCoefficients G N)
    (μ : TopPairing (ofDiscreteModule ℤ G C.M) (ofDiscreteModule ℤ G C'.M)
      (ofDiscreteModule ℤ G M''))
    (τ : continuousCohomology 2 (ofDiscreteModule ℤ N M'') →+ W)
    (hτ : ∀ (g : G) z, τ (Standard.conjH N M'' 2 g z) = (g : G ⧸ N) • τ z) :
    TopPairing (ofDiscreteModule ℤ (G ⧸ N) C.V) (ofDiscreteModule ℤ (G ⧸ N) C'.V)
      (ofDiscreteModule ℤ (G ⧸ N) W) :=
  ofDiscreteModulePairing
    (AddMonoidHom.mk' (fun v ↦ (τ.comp ((μ.res N.subtype).cup 1 1 (C.e.symm v)).toAddMonoidHom).comp
      C'.e.symm.toAddMonoidHom) fun v v' ↦ by
        ext w
        change τ ((μ.res N.subtype).cup 1 1 (C.e.symm (v + v')) (C'.e.symm w)) =
          τ ((μ.res N.subtype).cup 1 1 (C.e.symm v) (C'.e.symm w)) +
            τ ((μ.res N.subtype).cup 1 1 (C.e.symm v') (C'.e.symm w))
        rw [map_add C.e.symm]
        exact (congrArg (fun f ↦ τ (f (C'.e.symm w)))
          (map_add ((μ.res N.subtype).cup 1 1) _ _)).trans (map_add τ _ _))
    fun q v w ↦ by
      induction q using QuotientGroup.induction_on with
      | H g =>
        have hv : C.e.symm ((g : G ⧸ N) • v) = Standard.conjH N C.M 1 g (C.e.symm v) := by
          rw [AddEquiv.symm_apply_eq, Standard.conjH_one, C.e_conj, AddEquiv.apply_symm_apply]
        have hw : C'.e.symm ((g : G ⧸ N) • w) = Standard.conjH N C'.M 1 g (C'.e.symm w) := by
          rw [AddEquiv.symm_apply_eq, Standard.conjH_one, C'.e_conj, AddEquiv.apply_symm_apply]
        change τ ((μ.res N.subtype).cup 1 1 (C.e.symm ((g : G ⧸ N) • v))
            (C'.e.symm ((g : G ⧸ N) • w))) =
          (g : G ⧸ N) • τ ((μ.res N.subtype).cup 1 1 (C.e.symm v) (C'.e.symm w))
        rw [hv, hw, ← conjH_cup N μ]
        exact hτ g _

/-- The values of `edgePairing` on `C.e a` and `C'.e b`: the trace of `a ⌣ b`. -/
theorem edgePairing_bil (C C' : EdgeCoefficients G N)
    (μ : TopPairing (ofDiscreteModule ℤ G C.M) (ofDiscreteModule ℤ G C'.M)
      (ofDiscreteModule ℤ G M''))
    (τ : continuousCohomology 2 (ofDiscreteModule ℤ N M'') →+ W)
    (hτ : ∀ (g : G) z, τ (Standard.conjH N M'' 2 g z) = (g : G ⧸ N) • τ z)
    (a : continuousCohomology 1 (ofDiscreteModule ℤ N C.M))
    (b : continuousCohomology 1 (ofDiscreteModule ℤ N C'.M)) :
    (edgePairing C C' μ τ hτ).bil (C.e a) (C'.e b) = τ ((μ.res N.subtype).cup 1 1 a b) := by
  change τ ((μ.res N.subtype).cup 1 1 (C.e.symm (C.e a)) (C'.e.symm (C'.e b))) = _
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

end EdgePairing

section LocalTrace

/-- Compatible pairs with equal homomorphisms and pointwise equal coefficient maps induce the same
map on continuous cohomology. -/
theorem map_eq_map_of_eq {R : Type} [CommRing R] [TopologicalSpace R] {K L : Type} [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K] [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] {X : TopRep R K} {Y : TopRep R L}
    {φ ψ : L →ₜ* K} (h : φ = ψ) (f : TopRep.res (φ : L →* K) X ⟶ Y)
    (g : TopRep.res (ψ : L →* K) X ⟶ Y)
    (hfg : ∀ x : X.V, f.hom.toContinuousLinearMap x = g.hom.toContinuousLinearMap x) (n : ℕ) :
    ContinuousCohomology.map φ f n = ContinuousCohomology.map ψ g n := by
  subst h
  have hfg' : f = g :=
    TopRep.hom_ext (ContIntertwiningMap.ext (DFunLike.coe_injective (funext hfg)))
  rw [hfg']

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (ι : H →* G)
  (hι : Continuous ι)

variable (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (Q : Subgroup (Gamma ρ)) (m : ℕ)

/-- The identity `ℤ/p^m[Γ/Q](χ) → ℤ/p^m[Γ/Q](χ)` from `Π_v` to `Π`. -/
def fromLocalLevelMod : LocalLevelMod ι p s χ Q m →+ LevelMod p s χ Q m :=
  AddMonoidHom.id _

omit [CompactSpace D] [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- `fromLocalLevelMod` is equivariant along `geomKernelComapEquiv`. -/
theorem fromLocalLevelMod_smul (d : geomKernel ρ) (x : LocalLevelMod ι p s χ Q m) :
    fromLocalLevelMod ι p s χ Q m
        (((geomKernelComapEquiv (ρ := ρ) ι hι).symm d : geomKernel (ρ.comp ι)) • x) =
      d • fromLocalLevelMod ι p s χ Q m x := by
  change OuterPullback.comap ρ ι ((geomKernelComapEquiv (ρ := ρ) ι hι).symm d : _) •
      (show LevelMod p s χ Q m from x) = (d : OuterPullback ρ) • (show LevelMod p s χ Q m from x)
  rw [comap_geomKernelComapEquiv_symm]

omit [CompactSpace D] in
/-- `Hⁿ(incl(Δ)_v, ℤ/p^m[Γ/Q](χ)) → Hⁿ(incl(Δ), ℤ/p^m[Γ/Q](χ))` along the inverse of
`geomKernelComap`. -/
def geomKernelTransfer (n : ℕ) :
    continuousCohomology n
        (ofDiscreteModule ℤ (geomKernel (ρ.comp ι)) (LocalLevelMod ι p s χ Q m)) ⟶
      continuousCohomology n (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s χ Q m)) :=
  ContinuousCohomology.map
    (ContinuousMonoidHom.toContinuousMonoidHom (geomKernelComapEquiv (ρ := ρ) ι hι).symm)
    (ofDiscreteModulePair _ (fromLocalLevelMod ι p s χ Q m).toIntLinearMap
      (fromLocalLevelMod_smul ι hι p s χ Q m)) n

omit [CompactSpace D] in
/-- The transfer commutes with the conjugation actions of `Π_v` and of `Π`. -/
theorem geomKernelTransfer_conjH (n : ℕ) (g : OuterPullback (ρ.comp ι))
    (z : continuousCohomology n
      (ofDiscreteModule ℤ (geomKernel (ρ.comp ι)) (LocalLevelMod ι p s χ Q m))) :
    geomKernelTransfer ι hι p s χ Q m n
        (Standard.conjH (geomKernel (ρ.comp ι)) (LocalLevelMod ι p s χ Q m) n g z) =
      Standard.conjH (geomKernel ρ) (LevelMod p s χ Q m) n (OuterPullback.comap ρ ι g)
        (geomKernelTransfer ι hι p s χ Q m n z) := by
  unfold geomKernelTransfer Standard.conjH
  rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply,
    ← ContinuousCohomology.map_comp, ← ContinuousCohomology.map_comp]
  congr 1
  refine congrArg ConcreteCategory.hom (map_eq_map_of_eq ?_ _ _ ?_ n)
  swap
  · intro x
    rfl
  refine ContinuousMonoidHom.ext fun x ↦ (geomKernelComapEquiv (ρ := ρ) ι hι).injective ?_
  have key (y : geomKernel (ρ.comp ι)) : geomKernelComapEquiv (ρ := ρ) ι hι
      (Subgroup.inverseConjugationHom _ g y) = Subgroup.inverseConjugationHom _
        (OuterPullback.comap ρ ι g) (geomKernelComapEquiv (ρ := ρ) ι hι y) := by
    refine Subtype.ext ?_
    change OuterPullback.comap ρ ι ((Subgroup.inverseConjugationHom _ g y :
        geomKernel (ρ.comp ι)) : OuterPullback (ρ.comp ι)) =
      ((Subgroup.inverseConjugationHom _ (OuterPullback.comap ρ ι g)
        (geomKernelComapEquiv (ρ := ρ) ι hι y) : geomKernel ρ) : OuterPullback ρ)
    rw [Subgroup.inverseConjugationHom_apply, Subgroup.inverseConjugationHom_apply, map_mul,
      map_mul, map_inv]
    rfl
  exact (key _).trans ((congrArg _ ((geomKernelComapEquiv (ρ := ρ) ι hι).apply_symm_apply x)).trans
    ((geomKernelComapEquiv (ρ := ρ) ι hι).apply_symm_apply _).symm)

end LocalTrace

section Trivial

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (m : ℕ)

omit [IsTopologicalGroup G] in
/-- `incl(Δ)` acts trivially on `ℤ/p^m(χ) = ℤ/p^m[Γ/Γ](χ)`. -/
theorem smul_levelMod_top_of_mem {x : OuterPullback ρ} (hx : x ∈ geomKernel ρ)
    (φ : LevelMod p s χ ⊤ m) : x • φ = φ := by
  obtain ⟨d, rfl⟩ := hx
  change LevelMod.toFun p s χ ⊤ m (OuterPullback.incl ρ d • φ) = LevelMod.toFun p s χ ⊤ m φ
  funext y
  rw [LevelMod.smul_apply, OuterPullback.proj_incl, _root_.map_one, Units.val_one, _root_.map_one,
    one_mul]
  exact congrArg _ (QuotientGroup.subsingleton_quotient_top.elim _ _)

end Trivial

section LocalTraceDef

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (ι : H →* G)
  (hι : Continuous ι) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (m : ℕ)

omit [CompactSpace D] [IsTopologicalGroup G] [IsTopologicalGroup H] in
include hι in
/-- At level `⊤`, the geometric kernel of `Π_v` acts trivially on the local level module. -/
theorem mem_fixedPoints_localLevelMod_top (φ : LocalLevelMod ι p s χ ⊤ m) :
    φ ∈ FixedPoints.addSubgroup (geomKernel (ρ.comp ι)) (LocalLevelMod ι p s χ ⊤ m) :=
  fun x ↦ smul_levelMod_top_of_mem p s χ m (comapHom_mem_geomKernel ι hι x) φ

/-- **The local trace** `H²(incl(Δ)_v, ℤ/p^m(χ²)) → ℤ/p^m(χ)` of a trace `τ` on `incl(Δ)`. -/
def localTrace
    (τ : continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m)) →+
      LevelMod p s χ ⊤ m) :
    continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel (ρ.comp ι))
        (LocalLevelMod ι p s (χ ^ 2) ⊤ m)) →+
      FixedPoints.addSubgroup (geomKernel (ρ.comp ι)) (LocalLevelMod ι p s χ ⊤ m) :=
  AddMonoidHom.codRestrict
    ((AddMonoidHom.mk' (fun z ↦ τ (geomKernelTransfer ι hι p s (χ ^ 2) ⊤ m 2 z)) fun a b ↦ by
      rw [map_add, map_add] : _ →+ LevelMod p s χ ⊤ m) : _ →+ LocalLevelMod ι p s χ ⊤ m)
    _ fun z ↦ mem_fixedPoints_localLevelMod_top ι hι p s χ m _

omit [CompactSpace D] in
/-- The local trace is equivariant for the conjugation action of `Π_v`. -/
theorem localTrace_conjH
    (τ : continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m)) →+
      LevelMod p s χ ⊤ m)
    (hτ : ∀ (g : OuterPullback ρ) z,
      τ (Standard.conjH (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m) 2 g z) = g • τ z)
    (g : OuterPullback (ρ.comp ι))
    (z : continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel (ρ.comp ι))
      (LocalLevelMod ι p s (χ ^ 2) ⊤ m))) :
    localTrace ι hι p s χ m τ
        (Standard.conjH (geomKernel (ρ.comp ι)) (LocalLevelMod ι p s (χ ^ 2) ⊤ m) 2 g z) =
      (g : OuterPullback (ρ.comp ι) ⧸ geomKernel (ρ.comp ι)) • localTrace ι hι p s χ m τ z := by
  refine Subtype.ext ?_
  rw [coe_quotient_smul_fixedPoints_addSubgroup]
  change τ (geomKernelTransfer ι hι p s (χ ^ 2) ⊤ m 2
      (Standard.conjH (geomKernel (ρ.comp ι)) (LocalLevelMod ι p s (χ ^ 2) ⊤ m) 2 g z)) =
    OuterPullback.comap ρ ι g • τ (geomKernelTransfer ι hι p s (χ ^ 2) ⊤ m 2 z)
  rw [geomKernelTransfer_conjH, hτ]

end LocalTraceDef

section QuotientFixed

/-- The fixed points of a normal subgroup `N` in a discrete smooth `G`-module form a smooth
`G ⧸ N`-module. -/
theorem continuousSMul_quotient_fixedPoints {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] (M : Type) [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] :
    ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M) := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro w
  have h : IsOpen (MulAction.stabilizer G (w : M) : Set G) := stabilizer_isOpen _ _
  convert QuotientGroup.isOpenMap_coe _ h using 1
  ext q
  induction q using QuotientGroup.induction_on with
  | H g =>
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_image]
    constructor
    · intro hg
      refine ⟨g, ?_, rfl⟩
      have := congrArg Subtype.val hg
      rwa [coe_quotient_smul_fixedPoints_addSubgroup] at this
    · rintro ⟨g', hg', hgg'⟩
      rw [← hgg']
      exact Subtype.ext hg'

end QuotientFixed


section StepA

open TauCeti.ContCohomology

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (ιv : H →* G)
  (hιv : Continuous ιv) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (P : Subgroup (Gamma ρ)) (m : ℕ)

omit [CompactSpace D] in
/-- Restriction to `Π_v` preserves geometric degree zero, for discrete coefficients. -/
theorem map_incl_map_comapHom_id_eq_zero {X : TopRep.{0} ℤ (OuterPullback ρ)} (k : ℕ)
    (x : continuousCohomology k X)
    (hx : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) k x = 0) :
    ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp ιv)) (𝟙 _) k
      (ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιv)
        (𝟙 (TopRep.res (OuterPullback.comapHom ρ ιv hιv :
          OuterPullback (ρ.comp ιv) →* OuterPullback ρ) X)) k x) = 0 := by
  have h := ContinuousCohomology.map_comp (OuterPullback.comapHom ρ ιv hιv)
    (OuterPullback.inclHom (ρ.comp ιv))
    (𝟙 (TopRep.res (OuterPullback.comapHom ρ ιv hιv :
      OuterPullback (ρ.comp ιv) →* OuterPullback ρ) X))
    (𝟙 (TopRep.res (OuterPullback.inclHom (ρ.comp ιv) : D →* OuterPullback (ρ.comp ιv))
      (TopRep.res (OuterPullback.comapHom ρ ιv hιv :
        OuterPullback (ρ.comp ιv) →* OuterPullback ρ) X))) k
  rw [CategoryTheory.Functor.map_id] at h
  erw [Category.comp_id] at h
  rw [← CategoryTheory.comp_apply, ← h]
  have e : (OuterPullback.comapHom ρ ιv hιv).comp (OuterPullback.inclHom (ρ.comp ιv)) =
      OuterPullback.inclHom ρ :=
    ContinuousMonoidHom.ext fun d ↦ OuterPullback.comap_incl ρ ιv d
  suffices ∀ ψ : D →ₜ* OuterPullback ρ, ψ = OuterPullback.inclHom ρ →
      ContinuousCohomology.map ψ (𝟙 (TopRep.res (ψ : D →* OuterPullback ρ) X)) k x = 0 from
    this _ e
  rintro ψ rfl
  exact hx

private theorem canonical_e_apply' {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] [CompactSpace N]
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] (z : H1 N M) :
    (EdgeCoefficients.canonical N M).e (explicitH1AddEquivContinuousCohomology N M z) =
      CanonicalV.equiv N M z :=
  congrArg (CanonicalV.equiv N M) ((explicitH1AddEquivContinuousCohomology N M).symm_apply_apply z)

variable [Finite (Gamma ρ ⧸ P)] (hρ : Continuous ρ) (hχ : Continuous χ)
  (hP : IsOpen (P : Set (Gamma ρ)))

private theorem localLevelEdgeCoeffsRes_comm'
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
  have he := canonical_e_apply' (geomKernel ρ) (LevelMod p s χ P m)
  have he' := canonical_e_apply' (geomKernel (ρ.comp ιv)) (LocalLevelMod ιv p s χ P m)
  refine (congrArg (localLevelEdgeCoeffsRes ιv hιv p s χ P m hρ hχ hP) (he x)).trans ?_
  exact (he' (localLevelEdgeCoeffsRes ιv hιv p s χ P m hρ hχ hP x)).symm

variable [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]

/-- **Localization of edge classes** (L1): for a class `z` of `H²(Π, ℤ/p^m[Γ/P](1))` restricting
to zero on `incl(Δ)`, the localization of its edge class is the edge class of its restriction
to `Π_v`. -/
theorem localizeLevelEdge_edge [CompactSpace (OuterPullback (ρ.comp ιv))]
    [TotallyDisconnectedSpace (OuterPullback (ρ.comp ιv))]
    (z : continuousCohomology 2 (levelModRep p s χ P m))
    (hz : z ∈ restrictionKernel (OuterPullback ρ) (LevelMod p s χ P m) (geomKernel ρ)) :
    localizeLevelEdge ιv hιv p s χ P m hρ hχ hP (edge (levelEdgeCoeffs p s χ P m hρ hχ hP) z) =
      edge (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv)
        (ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιv)
          (Y := TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)) (𝟙 _) 2 z) := by
  have hN := (isCompact_iff_compactSpace.mpr (compactSpace_geomKernel ρ)).isClosed
  refine (map_edge (C := levelEdgeCoeffs p s χ P m hρ hχ hP)
    (B := localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv)
    (OuterPullback.comapHom ρ ιv hιv) (geomKernelComap ιv hιv) (quotientGeomKernelComap ιv hιv)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (toLocalLevelMod ιv p s χ P m)
    (toLocalLevelMod_smul ιv hιv p s χ P m)
    (localLevelEdgeCoeffsRes ιv hιv p s χ P m hρ hχ hP)
    (localLevelEdgeCoeffsRes_smul ιv hιv p s χ P m hρ hχ hP)
    (localLevelEdgeCoeffsRes_comm' ιv hιv p s χ P m hρ hχ hP) hN hz).trans ?_
  exact congrArg (edge _) (ConcreteCategory.congr_hom (map_eq_map_of_eq rfl _ _ (fun _ ↦ rfl) 2) z)

end StepA


section LocalDot

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (ιv : H →* G)
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (P : Subgroup (Gamma ρ)) (m : ℕ)

/-- The dot product at level `m` over `Π_v`: the restriction of `levelDotPairing`. -/
def localDotPairing [Finite (Gamma ρ ⧸ P)] :
    TopPairing (ofDiscreteModule ℤ (OuterPullback (ρ.comp ιv)) (LocalLevelMod ιv p s χ P m))
      (ofDiscreteModule ℤ (OuterPullback (ρ.comp ιv)) (LocalLevelMod ιv p s χ P m))
      (ofDiscreteModule ℤ (OuterPullback (ρ.comp ιv)) (LocalLevelMod ιv p s (χ ^ 2) ⊤ m)) :=
  (levelDotPairing p s χ P m).res (OuterPullback.comap ρ ιv)

end LocalDot

section TraceCompare

open TauCeti.ContCohomology

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (ιv : H →* G)
  (hιv : Continuous ιv) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (m : ℕ)

omit [CompactSpace D] in
/-- Restriction `Hⁿ(incl(Δ), ℤ/p^m[Γ/Q](χ)) → Hⁿ(incl(Δ)_v, ℤ/p^m[Γ/Q](χ))`. -/
abbrev geomKernelRes (Q : Subgroup (Gamma ρ)) (n : ℕ) :
    continuousCohomology n (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s χ Q m)) ⟶
      continuousCohomology n
        (ofDiscreteModule ℤ (geomKernel (ρ.comp ιv)) (LocalLevelMod ιv p s χ Q m)) :=
  ContinuousCohomology.map (geomKernelComap ιv hιv)
    (ofDiscreteModulePair _ (toLocalLevelMod ιv p s χ Q m).toIntLinearMap
      fun g φ ↦ toLocalLevelMod_smul ιv hιv p s χ Q m g φ) n

omit [CompactSpace D] in
/-- Restriction from `incl(Δ)` to `incl(Δ)_v`, followed by the transfer back, is the identity. -/
theorem geomKernelTransfer_res (Q : Subgroup (Gamma ρ)) (n : ℕ)
    (z : continuousCohomology n (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s χ Q m))) :
    geomKernelTransfer ιv hιv p s χ Q m n (geomKernelRes ιv hιv p s χ m Q n z) = z := by
  unfold geomKernelTransfer geomKernelRes
  rw [← CategoryTheory.comp_apply, ← ContinuousCohomology.map_comp]
  have h1 : (geomKernelComap ιv hιv).comp
      (ContinuousMonoidHom.toContinuousMonoidHom (geomKernelComapEquiv (ρ := ρ) ιv hιv).symm) =
        ContinuousMonoidHom.id _ :=
    ContinuousMonoidHom.ext fun x ↦ (geomKernelComapEquiv (ρ := ρ) ιv hιv).apply_symm_apply x
  refine (ConcreteCategory.congr_hom (map_eq_map_of_eq h1 _ (𝟙 _) ?_ n) z).trans ?_
  all_goals first
    | (intro x; rfl)
    | exact ConcreteCategory.congr_hom (ContinuousCohomology.map_id _ n) z

variable (P : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ P)]

omit [CompactSpace D] in
/-- The dot product on `incl(Δ)` commutes with restriction to `incl(Δ)_v`. -/
theorem geomKernelRes_cup (a b : continuousCohomology 1
    (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s χ P m))) :
    geomKernelRes ιv hιv p s (χ ^ 2) m ⊤ 2
        (((levelDotPairing p s χ P m).res (geomKernel ρ).subtype).cup 1 1 a b) =
      (((localDotPairing ιv p s χ P m).res (geomKernel (ρ.comp ιv)).subtype).cup 1 1
        (geomKernelRes ιv hιv p s χ m P 1 a) (geomKernelRes ιv hιv p s χ m P 1 b)) :=
  TopPairing.cup_map _ _ (geomKernelComap ιv hιv) _ _ _ (fun _ _ ↦ rfl) 1 1 a b

omit [CompactSpace D] in
/-- The local trace of the local dot product of two restricted classes is the trace of their
dot product on `incl(Δ)`. -/
theorem localTrace_cup_geomKernelRes
    (τ : continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m)) →+
      LevelMod p s χ ⊤ m)
    (a b : continuousCohomology 1 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s χ P m))) :
    fromLocalLevelMod ιv p s χ ⊤ m (localTrace ιv hιv p s χ m τ
        (((localDotPairing ιv p s χ P m).res (geomKernel (ρ.comp ιv)).subtype).cup 1 1
          (geomKernelRes ιv hιv p s χ m P 1 a) (geomKernelRes ιv hιv p s χ m P 1 b))) =
      τ (((levelDotPairing p s χ P m).res (geomKernel ρ).subtype).cup 1 1 a b) := by
  change τ (geomKernelTransfer ιv hιv p s (χ ^ 2) ⊤ m 2 _) = _
  rw [← geomKernelRes_cup]
  exact congrArg τ (geomKernelTransfer_res ιv hιv p s (χ ^ 2) m ⊤ 2 _)

omit [CompactSpace D] in
/-- The local trace of a cup product of restricted classes is the global trace of the cup
product. -/
theorem localTrace_cup_geomKernelRes'
    (τ : continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m)) →+
      LevelMod p s χ ⊤ m)
    (a b : continuousCohomology 1 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s χ P m)))
    (a' b' : continuousCohomology 1
      (ofDiscreteModule ℤ (geomKernel (ρ.comp ιv)) (LocalLevelMod ιv p s χ P m)))
    (ha : a' = geomKernelRes ιv hιv p s χ m P 1 a) (hb : b' = geomKernelRes ιv hιv p s χ m P 1 b) :
    fromLocalLevelMod ιv p s χ ⊤ m (localTrace ιv hιv p s χ m τ
        (((localDotPairing ιv p s χ P m).res (geomKernel (ρ.comp ιv)).subtype).cup 1 1 a' b')) =
      τ (((levelDotPairing p s χ P m).res (geomKernel ρ).subtype).cup 1 1 a b) := by
  subst ha hb
  exact localTrace_cup_geomKernelRes ιv hιv p s χ m P τ a b

end TraceCompare

section GlobalTrace

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (m : ℕ)

/-- **The trace** `H²(incl(Δ), ℤ/p^m(χ²)) → ℤ/p^m(χ)`, valued in the `incl(Δ)`-fixed points (all
of `ℤ/p^m(χ)`), a `Π ⧸ incl(Δ)`-module. -/
def globalTrace
    (τ : continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m)) →+
      LevelMod p s χ ⊤ m) :
    continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m)) →+
      FixedPoints.addSubgroup (geomKernel ρ) (LevelMod p s χ ⊤ m) :=
  AddMonoidHom.codRestrict τ _ fun _ x ↦ smul_levelMod_top_of_mem p s χ m x.2 _

/-- The trace with values in the `incl(Δ)`-fixed points is equivariant for conjugation. -/
theorem globalTrace_conjH
    (τ : continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m)) →+
      LevelMod p s χ ⊤ m)
    (hτ : ∀ (g : OuterPullback ρ) z,
      τ (Standard.conjH (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m) 2 g z) = g • τ z)
    (g : OuterPullback ρ)
    (z : continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m))) :
    globalTrace p s χ m τ (Standard.conjH (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m) 2 g z) =
      (g : OuterPullback ρ ⧸ geomKernel ρ) • globalTrace p s χ m τ z := by
  refine Subtype.ext ?_
  rw [coe_quotient_smul_fixedPoints_addSubgroup]
  exact hτ g z

end GlobalTrace

open TauCeti.ContCohomology in
/-- The cup product argument for a centre-free geometric group, given a lift of the edge
class and a bound on local cohomological dimension. Keeping the groups abstract makes the
comparisons between the two descriptions of local cohomology cheaper for Lean. -/
private theorem edgePairing_cup_localize_of_lift
    {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
    {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (ιv : H →* G) (hιv : Continuous ιv) (p : ℕ) [Fact p.Prime]
    (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (P : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ P)] (hP : IsOpen (P : Set (Gamma ρ))) (m : ℕ)
    [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
    [T2Space (OuterPullback ρ)]
    [CompactSpace (OuterPullback (ρ.comp ιv))]
    [TotallyDisconnectedSpace (OuterPullback (ρ.comp ιv))]
    [T2Space (OuterPullback (ρ.comp ιv))]
    (τ : continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m)) →+
      LevelMod p s χ ⊤ m)
    (hτ : ∀ (g : OuterPullback ρ) z,
      τ (Standard.conjH (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m) 2 g z) = g • τ z)
    (y : continuousCohomology 2 (TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)))
    (hy : ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp ιv)) (𝟙 _) 2 y = 0)
    (horth : ∀ X' : continuousCohomology 2 (levelModRep p s χ P m),
      ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 X' = 0 →
      ((levelDotPairing p s χ P m).res (OuterPullback.comap ρ ιv)).cup 2 2 y
        (ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιv)
          (Y := TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)) (𝟙 _) 2 X') = 0)
    (c : LevelEdgeH p s χ P hρ hχ hP m)
    (hc : Subgroup.center D = ⊥)
    (hcd : CohomologicalDimensionLE.{0} p (geomKernel (ρ.comp ιv)) 2)
    (hsurj : ∃ z ∈ restrictionKernel (OuterPullback ρ) (LevelMod p s χ P m) (geomKernel ρ),
      edge (levelEdgeCoeffs p s χ P m hρ hχ hP) z = c) :
    (edgePairing (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv)
      (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv) (localDotPairing ιv p s χ P m)
      (localTrace ιv hιv p s χ m τ) (localTrace_conjH ιv hιv p s χ m τ hτ)).cup 1 1
      (edge (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv) y)
      (localizeLevelEdge ιv hιv p s χ P m hρ hχ hP c) = 0 := by
  obtain ⟨z, hz, hzc⟩ := hsurj
  have hloc : localizeLevelEdge ιv hιv p s χ P m hρ hχ hP c =
      edge (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv)
        (ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιv)
          (Y := TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)) (𝟙 _) 2 z) := by
    rw [← hzc]
    exact localizeLevelEdge_edge ιv hιv p s χ P m hρ hχ hP z hz
  refine (congrArg _ hloc).trans ?_
  have hN : IsClosed ((geomKernel (ρ.comp ιv) : Subgroup (OuterPullback (ρ.comp ιv))) :
      Set (OuterPullback (ρ.comp ιv))) :=
    (isCompact_iff_compactSpace.mpr (compactSpace_geomKernel (ρ.comp ιv))).isClosed
  have hχ2 : Continuous ⇑(χ ^ 2) := (continuous_pow 2).comp hχ
  have hTop : IsOpen ((⊤ : Subgroup (Gamma ρ)) : Set (Gamma ρ)) := by
    rw [Subgroup.coe_top]
    exact isOpen_univ
  have := LocalLevelMod.continuousSMul ιv p s (χ ^ 2) ⊤ m hρ hχ2 hTop hιv
  have := LocalLevelMod.continuousSMul ιv p s χ ⊤ m hρ hχ hTop hιv
  have := continuousSMul_quotient_fixedPoints (geomKernel (ρ.comp ιv))
    (LocalLevelMod ιv p s χ ⊤ m)
  have hM'' : IsPPrimaryTorsion p (LocalLevelMod ιv p s (χ ^ 2) ⊤ m) :=
    isPPrimaryTorsion_iff.mpr fun φ ↦ ⟨m, funext fun t ↦ by
      change (p ^ m) • LevelMod.toFun p s (χ ^ 2) ⊤ m φ t = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
  have hx : restriction (OuterPullback (ρ.comp ιv)) (LocalLevelMod ιv p s χ P m)
      (geomKernel (ρ.comp ιv)) 2 y = 0 :=
    res_geomKernel_eq_zero (ρ.comp ιv) hc
      (TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)) 2 y hy
  have hz' := LevelEdgeLim.map_inclHom_eq_zero_of_mem p s χ P hz
  have hy' : restriction (OuterPullback (ρ.comp ιv)) (LocalLevelMod ιv p s χ P m)
      (geomKernel (ρ.comp ιv)) 2 (ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιv)
          (Y := TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)) (𝟙 _) 2 z) = 0 :=
    res_geomKernel_eq_zero (ρ.comp ιv) hc
      (TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)) 2 _
      (map_incl_map_comapHom_id_eq_zero ιv hιv 2 z hz')
  exact Standard.cup_edge_eq_zero_of_cup_eq_zero hN p hcd
    (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv)
    (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv) hM'' (localDotPairing ιv p s χ P m)
    (localTrace ιv hιv p s χ m τ) (localTrace_conjH ιv hιv p s χ m τ hτ) _
    (edgePairing_bil _ _ _ _ _) hx hy' (horth z hz')

section StepAGal

open TauCeti.ContCohomology

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {ρ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (ιv : H →* PartI.GalS K (Kbar K F) (S : Set ℕ)) (hιv : Continuous ιv)

/-- **Step A**: a local class `y` of geometric degree zero, orthogonal to the localizations of
the global classes of geometric degree zero, has edge class orthogonal to the localizations of
all global edge classes, for the pairing of the edge coefficients through the local trace. -/
theorem edgePairing_cup_localizeLevelEdge_eq_zero
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (hp : Odd p) (hpS : p ∈ S)
    (s : AbelianSplitting ρ) (χ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ℤ_[p]ˣ)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (P : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ P)] (hP : IsOpen (P : Set (Gamma ρ))) (m : ℕ)
    [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
    [T2Space (OuterPullback ρ)]
    [CompactSpace (OuterPullback (ρ.comp ιv))]
    [TotallyDisconnectedSpace (OuterPullback (ρ.comp ιv))]
    [T2Space (OuterPullback (ρ.comp ιv))]
    (τ : continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m)) →+
      LevelMod p s χ ⊤ m)
    (hτ : ∀ (g : OuterPullback ρ) z,
      τ (Standard.conjH (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m) 2 g z) = g • τ z)
    (y : continuousCohomology 2 (TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)))
    (hy : ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp ιv)) (𝟙 _) 2 y = 0)
    (horth : ∀ X' : continuousCohomology 2 (levelModRep p s χ P m),
      ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 X' = 0 →
      ((levelDotPairing p s χ P m).res (OuterPullback.comap ρ ιv)).cup 2 2 y
        (ContinuousCohomology.map (OuterPullback.comapHom ρ ιv hιv)
          (Y := TopRep.res (OuterPullback.comap ρ ιv) (levelModRep p s χ P m)) (𝟙 _) 2 X') = 0)
    (c : LevelEdgeH p s χ P hρ hχ hP m) :
    (edgePairing (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv)
      (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv) (localDotPairing ιv p s χ P m)
      (localTrace ιv hιv p s χ m τ) (localTrace_conjH ιv hιv p s χ m τ hτ)).cup 1 1
      (edge (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv) y)
      (localizeLevelEdge ιv hιv p s χ P m hρ hχ hP c) = 0 := by
  exact edgePairing_cup_localize_of_lift ιv hιv p s χ hρ hχ P hP m τ hτ y hy horth c
    (center_geomProP_eq_bot hF hg p) (cohomologicalDimensionLE_geomKernel hF hg p (ρ.comp ιv))
    (levelEdge_surjective (Kbar K F) S p s χ P hF hp hpS hρ hχ hP m c)

end StepAGal

/-- The underlying element of a fixed point. -/
abbrev fpVal (Γ : Type) [Monoid Γ] (M : Type) [AddGroup M] [DistribMulAction Γ M]
    (x : FixedPoints.addSubgroup Γ M) : M :=
  x.1

section EdgeCompare

open TauCeti.ContCohomology

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (ιv : H →* G)
  (hιv : Continuous ιv) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (P : Subgroup (Gamma ρ)) (m : ℕ) [Finite (Gamma ρ ⧸ P)] (hρ : Continuous ρ)
  (hχ : Continuous χ) (hP : IsOpen (P : Set (Gamma ρ)))

/-- The restriction of the edge coefficients in terms of continuous cohomology. -/
theorem localLevelEdgeCoeffsRes_e
    (a : continuousCohomology 1 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s χ P m))) :
    localLevelEdgeCoeffsRes ιv hιv p s χ P m hρ hχ hP ((levelEdgeCoeffs p s χ P m hρ hχ hP).e a) =
      (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).e (geomKernelRes ιv hιv p s χ m P 1 a) := by
  have := LevelMod.continuousSMul p s χ P m hρ hχ hP
  have := LocalLevelMod.continuousSMul ιv p s χ P m hρ hχ hP hιv
  obtain ⟨x, rfl⟩ :=
    (explicitH1AddEquivContinuousCohomology (geomKernel ρ) (LevelMod p s χ P m)).surjective a
  refine (localLevelEdgeCoeffsRes_comm' ιv hιv p s χ P m hρ hχ hP x).trans ?_
  congr 1
  exact (explicitH1AddEquivContinuousCohomology_map _ _ _ _ _ _ _ x).symm

/-- **The restriction of the edge coefficients is an isomorphism** `V ≃ V_v`: `incl(Δ)_v → incl(Δ)`
is an isomorphism (`geomKernelComapEquiv`). -/
def localLevelEdgeCoeffsResEquiv :
    (levelEdgeCoeffs p s χ P m hρ hχ hP).V ≃+ (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).V :=
  haveI := LevelMod.continuousSMul p s χ P m hρ hχ hP
  haveI := LocalLevelMod.continuousSMul ιv p s χ P m hρ hχ hP hιv
  explicitMap1Equiv (geomKernel ρ) (LevelMod p s χ P m) (geomKernel (ρ.comp ιv))
    (LocalLevelMod ιv p s χ P m) (geomKernelComapEquiv ιv hιv)
    (AddEquiv.refl _ : LevelMod p s χ P m ≃+ LocalLevelMod ιv p s χ P m)
    continuous_of_discreteTopology continuous_of_discreteTopology
    fun g φ ↦ toLocalLevelMod_smul ιv hιv p s χ P m g φ

/-- `localLevelEdgeCoeffsResEquiv` is `localLevelEdgeCoeffsRes` as a function. -/
theorem localLevelEdgeCoeffsResEquiv_apply (v : (levelEdgeCoeffs p s χ P m hρ hχ hP).V) :
    localLevelEdgeCoeffsResEquiv ιv hιv p s χ P m hρ hχ hP v =
      localLevelEdgeCoeffsRes ιv hιv p s χ P m hρ hχ hP v :=
  rfl

/-- The pairing of the global edge coefficients through the trace. -/
abbrev globalEdgePairing
    (τ : continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m)) →+
      LevelMod p s χ ⊤ m)
    (hτ : ∀ (g : OuterPullback ρ) z,
      τ (Standard.conjH (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m) 2 g z) = g • τ z) :=
  edgePairing (levelEdgeCoeffs p s χ P m hρ hχ hP) (levelEdgeCoeffs p s χ P m hρ hχ hP)
    (levelDotPairing p s χ P m) (globalTrace p s χ m τ) (globalTrace_conjH p s χ m τ hτ)

/-- The pairing of the local edge coefficients through the local trace. -/
abbrev localEdgePairing
    (τ : continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m)) →+
      LevelMod p s χ ⊤ m)
    (hτ : ∀ (g : OuterPullback ρ) z,
      τ (Standard.conjH (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m) 2 g z) = g • τ z) :=
  edgePairing (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv)
    (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv) (localDotPairing ιv p s χ P m)
    (localTrace ιv hιv p s χ m τ) (localTrace_conjH ιv hιv p s χ m τ hτ)

/-- The local pairing of restricted edge coefficients is the global pairing. -/
theorem localEdgePairing_res
    (τ : continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m)) →+
      LevelMod p s χ ⊤ m)
    (hτ : ∀ (g : OuterPullback ρ) z,
      τ (Standard.conjH (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m) 2 g z) = g • τ z)
    (v w : (levelEdgeCoeffs p s χ P m hρ hχ hP).V) :
    fromLocalLevelMod ιv p s χ ⊤ m (fpVal (geomKernel (ρ.comp ιv)) (LocalLevelMod ιv p s χ ⊤ m)
        ((localEdgePairing ιv hιv p s χ P m hρ hχ hP τ hτ).bil
          (localLevelEdgeCoeffsRes ιv hιv p s χ P m hρ hχ hP v)
          (localLevelEdgeCoeffsRes ιv hιv p s χ P m hρ hχ hP w))) =
      fpVal (geomKernel ρ) (LevelMod p s χ ⊤ m)
        ((globalEdgePairing p s χ P m hρ hχ hP τ hτ).bil v w) := by
  have hv (u : (levelEdgeCoeffs p s χ P m hρ hχ hP).V) :
      (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).e.symm
          (localLevelEdgeCoeffsRes ιv hιv p s χ P m hρ hχ hP u) =
        geomKernelRes ιv hιv p s χ m P 1 ((levelEdgeCoeffs p s χ P m hρ hχ hP).e.symm u) :=
    (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).e.symm_apply_eq.mpr
      ((congrArg (localLevelEdgeCoeffsRes ιv hιv p s χ P m hρ hχ hP)
        ((levelEdgeCoeffs p s χ P m hρ hχ hP).e.apply_symm_apply u)).symm.trans
        (localLevelEdgeCoeffsRes_e ιv hιv p s χ P m hρ hχ hP _))
  exact localTrace_cup_geomKernelRes' ιv hιv p s χ m P τ _ _ _ _ (hv v) (hv w)

end EdgeCompare


section Helpers

/-- Two composable maps on continuous cohomology compose to a third one, when the composite of
the homomorphisms and of the coefficient maps are the given ones. -/
theorem map_map_eq_map {R : Type} [CommRing R] [TopologicalSpace R] {A B C : Type} [Group A]
    [TopologicalSpace A] [IsTopologicalGroup A] [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    {X : TopRep R A} {Y : TopRep R B} {Z : TopRep R C} (φ : B →ₜ* A) (ψ : C →ₜ* B)
    (θ : C →ₜ* A) (f : TopRep.res (φ : B →* A) X ⟶ Y) (g : TopRep.res (ψ : C →* B) Y ⟶ Z)
    (h : TopRep.res (θ : C →* A) X ⟶ Z) (hθ : φ.comp ψ = θ)
    (hfg : ∀ x : X.V, g.hom.toContinuousLinearMap (f.hom.toContinuousLinearMap x) =
      h.hom.toContinuousLinearMap x) (n : ℕ) (x : continuousCohomology n X) :
    ContinuousCohomology.map ψ g n (ContinuousCohomology.map φ f n x) =
      ContinuousCohomology.map θ h n x := by
  rw [← CategoryTheory.comp_apply, ← ContinuousCohomology.map_comp]
  exact ConcreteCategory.congr_hom
    (map_eq_map_of_eq hθ ((TopRep.resFunctor (ψ : C →* B)).map f ≫ g) h hfg n) x

/-- A map on continuous cohomology along the identity with a pointwise identity coefficient map
is the identity. -/
theorem map_eq_self {R : Type} [CommRing R] [TopologicalSpace R] {A : Type} [Group A]
    [TopologicalSpace A] [IsTopologicalGroup A] {X : TopRep R A} (θ : A →ₜ* A)
    (h : TopRep.res (θ : A →* A) X ⟶ X) (hθ : θ = ContinuousMonoidHom.id A)
    (hh : ∀ x : X.V, h.hom.toContinuousLinearMap x = x) (n : ℕ)
    (x : continuousCohomology n X) : ContinuousCohomology.map θ h n x = x :=
  (ConcreteCategory.congr_hom (map_eq_map_of_eq hθ h (𝟙 _) hh n) x).trans
    (ConcreteCategory.congr_hom (ContinuousCohomology.map_id X n) x)

/-- The morphism `res φ M₁ ⟶ res ψ M₂` of a map of discrete modules compatible with `φ` and
`ψ`. -/
def resPair {Γ₁ Γ₂ Λ : Type} [Group Γ₁] [Group Γ₂] [Group Λ] (φ : Λ →* Γ₁) (ψ : Λ →* Γ₂)
    {M₁ M₂ : Type} [AddCommGroup M₁] [TopologicalSpace M₁] [DiscreteTopology M₁]
    [DistribMulAction Γ₁ M₁] [AddCommGroup M₂] [TopologicalSpace M₂] [DiscreteTopology M₂]
    [DistribMulAction Γ₂ M₂] (f : M₁ →+ M₂) (hf : ∀ (h : Λ) (m : M₁), f (φ h • m) = ψ h • f m) :
    TopRep.res φ (ofDiscreteModule ℤ Γ₁ M₁) ⟶ TopRep.res ψ (ofDiscreteModule ℤ Γ₂ M₂) :=
  TopRep.ofHom
    { toContinuousLinearMap := ⟨f.toIntLinearMap, continuous_of_discreteTopology⟩
      isIntertwining' h := by ext m; exact hf h m }

/-- A type with the trivial action of `Γ`. -/
def TrivMod (_Γ : Type) (A : Type) : Type := A

namespace TrivMod

variable (Γ : Type) (A : Type) [AddCommGroup A]

instance : AddCommGroup (TrivMod Γ A) := inferInstanceAs (AddCommGroup A)

instance [Monoid Γ] : DistribMulAction Γ (TrivMod Γ A) where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

instance : TopologicalSpace (TrivMod Γ A) := ⊥

instance : DiscreteTopology (TrivMod Γ A) := ⟨rfl⟩

instance [Monoid Γ] [TopologicalSpace Γ] : ContinuousSMul Γ (TrivMod Γ A) := ⟨continuous_snd⟩

instance [Finite A] : Finite (TrivMod Γ A) := inferInstanceAs (Finite A)

end TrivMod

section ViaQuot

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (ρ : G →* ContinuousOut D)

/-- A `Π ⧸ incl(Δ)`-module as a `G`-module, along `G ≃ Π ⧸ incl(Δ)` (`toQuotientGeomKernel`). -/
@[nolint unusedArguments]
def ViaQuot (_ρ : G →* ContinuousOut D) (V : Type) : Type := V

variable (V : Type) [AddCommGroup V]

instance : AddCommGroup (ViaQuot ρ V) := inferInstanceAs (AddCommGroup V)

instance : TopologicalSpace (ViaQuot ρ V) := ⊥

instance : DiscreteTopology (ViaQuot ρ V) := ⟨rfl⟩

instance [Finite V] : Finite (ViaQuot ρ V) := inferInstanceAs (Finite V)

/-- The identity `V → ViaQuot ρ V`. -/
def ViaQuot.ofV : V →+ ViaQuot ρ V := AddMonoidHom.id V

/-- The identity `ViaQuot ρ V → V`. -/
def ViaQuot.toV : ViaQuot ρ V →+ V := AddMonoidHom.id V

variable [CompactSpace (OuterPullback ρ)] [T2Space G]
  [DistribMulAction (OuterPullback ρ ⧸ geomKernel ρ) V]

instance : DistribMulAction G (ViaQuot ρ V) :=
  DistribMulAction.compHom V (toQuotientGeomKernel ρ : G →* OuterPullback ρ ⧸ geomKernel ρ)

omit [CompactSpace D] [IsTopologicalGroup G] in
/-- `G` acts on `ViaQuot ρ V` through `toQuotientGeomKernel`. -/
theorem ViaQuot.smul_def (g : G) (v : ViaQuot ρ V) :
    g • v = (toQuotientGeomKernel ρ g • (show V from v) : V) :=
  rfl

omit [CompactSpace D] [IsTopologicalGroup G] in
/-- `ViaQuot.toV` is equivariant along `toQuotientGeomKernel`. -/
theorem ViaQuot.toV_smul (g : G) (v : ViaQuot ρ V) :
    ViaQuot.toV ρ V (g • v) = toQuotientGeomKernel ρ g • ViaQuot.toV ρ V v :=
  rfl

omit [CompactSpace D] in
/-- The action of `G` on `ViaQuot ρ V` is continuous when that of `Π ⧸ incl(Δ)` on `V` is. -/
theorem ViaQuot.continuousSMul [TopologicalSpace V] [DiscreteTopology V]
    [ContinuousSMul (OuterPullback ρ ⧸ geomKernel ρ) V] : ContinuousSMul G (ViaQuot ρ V) := by
  have h : ContinuousSMul (OuterPullback ρ ⧸ geomKernel ρ) V := inferInstance
  rw [continuousSMul_iff_stabilizer_isOpen] at h ⊢
  intro v
  exact (h (show V from v)).preimage (toQuotientGeomKernel ρ).continuous

end ViaQuot

end Helpers


section GalPairing

open TauCeti.ContCohomology

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (m : ℕ)

/-- Evaluation `ℤ/p^m[Γ/Γ](χ) → ℤ/p^m` at the unique point. -/
def levelEv : LevelMod p s χ ⊤ m →+ ZMod (p ^ m) where
  toFun φ := LevelMod.toFun p s χ ⊤ m φ 1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The constant functions `ℤ/p^m → ℤ/p^m[Γ/Γ](χ)`. -/
def levelEmb : ZMod (p ^ m) →+ LevelMod p s χ ⊤ m where
  toFun a := LevelMod.mk p s χ ⊤ m fun _ ↦ a
  map_zero' := rfl
  map_add' _ _ := rfl

omit [CompactSpace D] [IsTopologicalGroup G] in
/-- `levelEv` is a left inverse of `levelEmb`. -/
theorem levelEv_levelEmb (a : ZMod (p ^ m)) : levelEv p s χ m (levelEmb p s χ m a) = a := rfl

omit [CompactSpace D] [IsTopologicalGroup G] in
/-- Evaluation at the trivial coset is injective at level `⊤`. -/
theorem levelEv_injective : Function.Injective (levelEv p s χ m) := by
  intro φ ψ h
  change LevelMod.toFun p s χ ⊤ m φ = LevelMod.toFun p s χ ⊤ m ψ
  funext y
  have hy : y = 1 := QuotientGroup.subsingleton_quotient_top.elim _ _
  subst hy
  exact h

omit [CompactSpace D] [IsTopologicalGroup G] in
/-- `Π` acts on the evaluation at the trivial coset through `χ` modulo `p ^ m`. -/
theorem levelEv_smul (x : OuterPullback ρ) (φ : LevelMod p s χ ⊤ m) :
    levelEv p s χ m (x • φ) =
      PadicInt.toZModPow m ((χ (OuterPullback.proj ρ x) : ℤ_[p]ˣ) : ℤ_[p]) * levelEv p s χ m φ := by
  change LevelMod.toFun p s χ ⊤ m (x • φ) 1 = _
  rw [LevelMod.smul_apply]
  exact congrArg _ (congrArg _ (QuotientGroup.subsingleton_quotient_top.elim _ _))

variable (P : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ P)] (hρ : Continuous ρ) (hχ : Continuous χ)
  (hP : IsOpen (P : Set (Gamma ρ)))

/-- `H¹(incl(Δ), ℤ/p^m[Γ/P](1))` is killed by `p^m`. -/
theorem pow_nsmul_levelEdgeCoeffs (v : (levelEdgeCoeffs p s χ P m hρ hχ hP).V) :
    p ^ m • v = 0 := by
  induction v using QuotientAddGroup.induction_on with
  | H c =>
    have hc : p ^ m • c = 0 := Subtype.ext (funext fun n ↦ funext fun x ↦ by
      change p ^ m • ((c : geomKernel ρ → LevelMod p s χ P m) n x) = 0
      rw [nsmul_eq_mul, Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul])
    exact (QuotientAddGroup.mk_nsmul _ c (p ^ m)).symm.trans
      ((congrArg QuotientAddGroup.mk hc).trans (QuotientAddGroup.mk_zero _))

/-- **The `ℤ/p^m`-valued pairing** `(v, w) ↦ τ(v ⌣ w)` on `V = H¹(incl(Δ), ℤ/p^m[Γ/P](1))`. -/
def galPairing
    (τ : continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m)) →+
      LevelMod p s χ ⊤ m)
    (hτ : ∀ (g : OuterPullback ρ) z,
      τ (Standard.conjH (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m) 2 g z) = g • τ z) :
    (levelEdgeCoeffs p s χ P m hρ hχ hP).V →+ (levelEdgeCoeffs p s χ P m hρ hχ hP).V →+
      ZMod (p ^ m) :=
  AddMonoidHom.mk' (fun v ↦ ((levelEv p s χ m).comp
      (FixedPoints.addSubgroup (geomKernel ρ) (LevelMod p s χ ⊤ m)).subtype).comp
      ((globalEdgePairing p s χ P m hρ hχ hP τ hτ).bil v).toAddMonoidHom) fun v v' ↦ by
    ext w
    exact (congrArg (fun F ↦ levelEv p s χ m (fpVal (geomKernel ρ) (LevelMod p s χ ⊤ m)
      ((F : (levelEdgeCoeffs p s χ P m hρ hχ hP).V →ₗ[ℤ]
        FixedPoints.addSubgroup (geomKernel ρ) (LevelMod p s χ ⊤ m)) w)))
      (map_add (globalEdgePairing p s χ P m hρ hχ hP τ hτ).bil v v')).trans
      (map_add (levelEv p s χ m) _ _)

/-- The values of `galPairing`: `levelEv` of the edge pairing. -/
theorem galPairing_apply
    (τ : continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m)) →+
      LevelMod p s χ ⊤ m)
    (hτ : ∀ (g : OuterPullback ρ) z,
      τ (Standard.conjH (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m) 2 g z) = g • τ z)
    (v w : (levelEdgeCoeffs p s χ P m hρ hχ hP).V) :
    galPairing p s χ m P hρ hχ hP τ hτ v w =
      levelEv p s χ m (fpVal (geomKernel ρ) (LevelMod p s χ ⊤ m)
        ((globalEdgePairing p s χ P m hρ hχ hP τ hτ).bil v w)) :=
  rfl

/-- The values of `galPairing` on classes of `H¹(incl(Δ))`: the evaluated trace of their cup
product. -/
theorem galPairing_e
    (τ : continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m)) →+
      LevelMod p s χ ⊤ m)
    (hτ : ∀ (g : OuterPullback ρ) z,
      τ (Standard.conjH (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m) 2 g z) = g • τ z)
    (a b : continuousCohomology 1 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s χ P m))) :
    galPairing p s χ m P hρ hχ hP τ hτ ((levelEdgeCoeffs p s χ P m hρ hχ hP).e a)
        ((levelEdgeCoeffs p s χ P m hρ hχ hP).e b) =
      levelEv p s χ m (τ (((levelDotPairing p s χ P m).res (geomKernel ρ).subtype).cup 1 1 a b)) :=
  congrArg (fun x ↦ levelEv p s χ m (fpVal (geomKernel ρ) (LevelMod p s χ ⊤ m) x))
    (edgePairing_bil (levelEdgeCoeffs p s χ P m hρ hχ hP) (levelEdgeCoeffs p s χ P m hρ hχ hP)
      (levelDotPairing p s χ P m) (globalTrace p s χ m τ) (globalTrace_conjH p s χ m τ hτ) a b)

/-- The pairing is twisted-equivariant: `⟨x v, x w⟩ = χ(x) ⟨v, w⟩`. -/
theorem galPairing_smul
    (τ : continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m)) →+
      LevelMod p s χ ⊤ m)
    (hτ : ∀ (g : OuterPullback ρ) z,
      τ (Standard.conjH (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m) 2 g z) = g • τ z)
    (x : OuterPullback ρ) (v w : (levelEdgeCoeffs p s χ P m hρ hχ hP).V) :
    galPairing p s χ m P hρ hχ hP τ hτ ((x : OuterPullback ρ ⧸ geomKernel ρ) • v)
        ((x : OuterPullback ρ ⧸ geomKernel ρ) • w) =
      PadicInt.toZModPow m ((χ (OuterPullback.proj ρ x) : ℤ_[p]ˣ) : ℤ_[p]) *
        galPairing p s χ m P hρ hχ hP τ hτ v w := by
  have h := (globalEdgePairing p s χ P m hρ hχ hP τ hτ).equivariant
    (x : OuterPullback ρ ⧸ geomKernel ρ) v w
  have h' : fpVal (geomKernel ρ) (LevelMod p s χ ⊤ m)
      ((globalEdgePairing p s χ P m hρ hχ hP τ hτ).bil ((x : OuterPullback ρ ⧸ geomKernel ρ) • v)
        ((x : OuterPullback ρ ⧸ geomKernel ρ) • w)) =
      x • fpVal (geomKernel ρ) (LevelMod p s χ ⊤ m)
        ((globalEdgePairing p s χ P m hρ hχ hP τ hτ).bil v w) :=
    congrArg Subtype.val h
  exact (congrArg (levelEv p s χ m) h').trans (levelEv_smul p s χ m x _)

/-- **Perfectness** of the `ℤ/p^m`-valued pairing, from the perfectness of the trace pairing. -/
theorem galPairing_perfect
    (τ : continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m)) →+
      LevelMod p s χ ⊤ m)
    (hτ : ∀ (g : OuterPullback ρ) z,
      τ (Standard.conjH (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m) 2 g z) = g • τ z)
    (hperf : ∀ f : continuousCohomology 1 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s χ P m))
        →+ LevelMod p s χ ⊤ m,
      ∃! b, ∀ a, τ (((levelDotPairing p s χ P m).res (geomKernel ρ).subtype).cup 1 1 a b) = f a)
    (f : (levelEdgeCoeffs p s χ P m hρ hχ hP).V →+ ZMod (p ^ m)) :
    ∃! w, ∀ v, galPairing p s χ m P hρ hχ hP τ hτ v w = f v := by
  obtain ⟨b, hb, hbu⟩ := hperf ((levelEmb p s χ m).comp
    (f.comp (levelEdgeCoeffs p s χ P m hρ hχ hP).e.toAddMonoidHom))
  refine ⟨(levelEdgeCoeffs p s χ P m hρ hχ hP).e b, fun v ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := (levelEdgeCoeffs p s χ P m hρ hχ hP).e.surjective v
    exact (galPairing_e p s χ m P hρ hχ hP τ hτ a b).trans (congrArg (levelEv p s χ m) (hb a))
  · obtain ⟨w, rfl⟩ := (levelEdgeCoeffs p s χ P m hρ hχ hP).e.surjective w
    refine congrArg _ (hbu w fun a ↦ levelEv_injective p s χ m ?_)
    exact (galPairing_e p s χ m P hρ hχ hP τ hτ a w).symm.trans
      (hw ((levelEdgeCoeffs p s χ P m hρ hχ hP).e a))

end GalPairing

end SectionConjecture
