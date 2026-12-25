import SectionConjecture.PartI.LevelEdgePairing
import SectionConjecture.PartI.GeometricCohomology
import SectionConjecture.PartI.GeomKernelFinite
import SectionConjecture.PartI.OuterGalS
import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.Character
import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.Duality.Twisted
import TauCeti.Topology.Algebra.Group.Profinite.ProP.ZModTwist
import TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Duality.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Comparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.InnerConjugation

/-!
# Duality for the geometric subgroup at a finite level

The ingredients of `exists_geomTrace_levelDot_perfect` (draft §5, splitglobal.tex l.140–154 and
l.333–346): Poincaré duality of `incl(Δ)` at level `p^m`, through the coset dot product.

* `geomKernelEquiv`: `incl(Δ) ≅ Δ` for a compact centre-free `Δ`; for `Δ = GeomProP K F p` of genus
  `≥ 2`, `incl(Δ)` is an infinite Demushkin group (`isDemushkin_geomKernel`,
  `infinite_geomKernel`) whose canonical character is trivial (`demushkinCharacter_geomKernel`,
  from TauCeti's `range_demushkinCharacter_eq_bot_of_equiv_demushkinWordNeTwo`).
* `existsUnique_cup_eq_of_bijective`: if Tate's duality map `α₁` of `M` is bijective, `M` is
  self-dual through a pairing `dot`, and `τ` is a bijection out of `H²`, then `(a, b) ↦ τ (a ⌣ b)`
  is perfect. TauCeti's `IsDemushkin.dualityMap1_zModTwist_bijective` gives the bijectivity of
  `α₁`.
* `levelDotDual_bijective`: the coset dot product identifies `ℤ/p^m[Γ/P]` with its dual
  `Hom(ℤ/p^m[Γ/P], ℤ/p^m)` as `incl(Δ)`-modules.
* `levelTrace`: the trace `H²(incl(Δ), ℤ/p^m(χ²)) → ℤ/p^m(χ)` from `H²(Δ, ℤ/p^m) ≅ ℤ/p^m`; it is
  bijective (`levelTrace_bijective`) and equivariant for the conjugation action of `Π`
  (`levelTrace_conjH`), because `Π` acts on `H²(Δ, ℤ/p^m)` through `χ⁻¹`
  (`exists_H2_equiv_zmod_act`: `exists_H2_equiv_zmod`, and inner automorphisms act trivially by
  `TauCeti.ContinuousCohomology.map_eq_id_of_inner`).

-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti TauCeti.ContCohomology Standard

open scoped Semidirect

section GeomKernelEquiv

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (ρ : G →* ContinuousOut D)
  [T2Space (OuterPullback ρ)]

/-- `incl : Δ → incl(Δ)` as a continuous homomorphism into the subgroup. -/
def inclGeomKernel : D →ₜ* geomKernel ρ where
  toFun d := ⟨OuterPullback.incl ρ d, d, rfl⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  continuous_toFun := (OuterPullback.continuous_incl ρ).subtype_mk _

omit [CompactSpace D] [IsTopologicalGroup G] [T2Space (OuterPullback ρ)] in
/-- `inclGeomKernel` is `incl` with values in `incl(Δ)`. -/
theorem inclGeomKernel_apply (d : D) :
    (inclGeomKernel ρ d : OuterPullback ρ) = OuterPullback.incl ρ d :=
  rfl

/-- **`incl(Δ) ≅ Δ`** for a compact centre-free `Δ`. -/
def geomKernelEquiv (hc : Subgroup.center D = ⊥) : geomKernel ρ ≃ₜ* D where
  toFun := inclRangeInv ρ hc
  invFun := inclGeomKernel ρ
  left_inv x := by
    apply Subtype.ext
    exact MonoidHom.apply_ofInjective_symm (OuterPullback.incl_injective ρ hc) x
  right_inv d := OuterPullback.incl_injective ρ hc
    (MonoidHom.apply_ofInjective_symm (OuterPullback.incl_injective ρ hc) (inclGeomKernel ρ d))
  map_mul' := map_mul (inclRangeInv ρ hc)
  continuous_toFun := (inclRangeInv ρ hc).continuous
  continuous_invFun := (inclGeomKernel ρ).continuous

omit [IsTopologicalGroup G] in
/-- `incl(Δ) → Δ → incl(Δ)` is the identity. -/
theorem inclGeomKernel_comp_inclRangeInv (hc : Subgroup.center D = ⊥) :
    (inclGeomKernel ρ).comp (inclRangeInv ρ hc) = ContinuousMonoidHom.id _ :=
  ContinuousMonoidHom.ext fun x ↦ Subtype.ext
    (MonoidHom.apply_ofInjective_symm (OuterPullback.incl_injective ρ hc) x)

omit [IsTopologicalGroup G] in
/-- `Δ → incl(Δ) → Δ` is the identity. -/
theorem inclRangeInv_comp_inclGeomKernel (hc : Subgroup.center D = ⊥) :
    (inclRangeInv ρ hc).comp (inclGeomKernel ρ) = ContinuousMonoidHom.id _ :=
  ContinuousMonoidHom.ext fun d ↦ OuterPullback.incl_injective ρ hc
    (MonoidHom.apply_ofInjective_symm (OuterPullback.incl_injective ρ hc) (inclGeomKernel ρ d))

omit [IsTopologicalGroup G] in
/-- `incl(Δ)` is totally disconnected if `Δ` is: it is homeomorphic to `Δ`. -/
theorem totallyDisconnectedSpace_geomKernel_of_center_eq_bot [TotallyDisconnectedSpace D]
    (hc : Subgroup.center D = ⊥) : TotallyDisconnectedSpace (geomKernel ρ) :=
  (geomKernelEquiv ρ hc).toHomeomorph.symm.totallyDisconnectedSpace

end GeomKernelEquiv

section Demushkin

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {ρ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
  [T2Space (OuterPullback ρ)]

omit [NumberField K] in
/-- `incl(Δ)` is isomorphic to the one-relator pro-`p` group of genus `g`. -/
theorem nonempty_geomKernel_equiv_surfaceProP (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) : Nonempty (geomKernel ρ ≃ₜ* SurfaceProP p (genus K F)) := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap K F).injective).2 inferInstance
  obtain ⟨e⟩ := nonempty_continuousMulEquiv_geomProP hF p
  exact ⟨(geomKernelEquiv ρ (center_geomProP_eq_bot hF hg p)).trans e⟩

omit [NumberField K] in
/-- **`incl(Δ)` is a Demushkin group.** -/
theorem isDemushkin_geomKernel (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) :
    IsDemushkin p (geomKernel ρ) := by
  obtain ⟨e⟩ := nonempty_geomKernel_equiv_surfaceProP S p (ρ := ρ) hF hg
  exact (isDemushkin_presentedProP_demushkinWordNeTwo (even_two_mul _) (by omega)
    (dvd_zero p)).of_equiv p e.symm

omit [NumberField K] in
/-- `incl(Δ)` is infinite. -/
theorem infinite_geomKernel (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) :
    Infinite (geomKernel ρ) := by
  obtain ⟨e⟩ := nonempty_geomKernel_equiv_surfaceProP S p (ρ := ρ) hF hg
  have := infinite_surfaceProP (p := p) (by omega : 1 ≤ genus K F)
  exact Infinite.of_injective _ e.symm.injective

omit [NumberField K] in
/-- **The canonical character of `incl(Δ)` is trivial**: its relator is the `q = 0` word. -/
theorem demushkinCharacter_geomKernel [CompactSpace (geomKernel ρ)]
    [TotallyDisconnectedSpace (geomKernel ρ)] (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (x : geomKernel ρ) :
    demushkinCharacter (isDemushkin_geomKernel S p hF hg) x = 1 := by
  obtain ⟨e⟩ := nonempty_geomKernel_equiv_surfaceProP S p (ρ := ρ) hF hg
  have h := range_demushkinCharacter_eq_bot_of_equiv_demushkinWordNeTwo
    (isDemushkin_geomKernel S p (ρ := ρ) hF hg) (even_two_mul _) (by omega) rfl e
  exact (Subgroup.eq_bot_iff_forall _).mp h _ ⟨x, rfl⟩

end Demushkin

section AbstractDuality

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {M N₂ Nₜ N₁ : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M] [Finite M]
  [AddCommGroup N₂] [TopologicalSpace N₂] [DiscreteTopology N₂] [DistribMulAction G N₂]
  [ContinuousSMul G N₂]
  [AddCommGroup Nₜ] [TopologicalSpace Nₜ] [DiscreteTopology Nₜ] [DistribMulAction G Nₜ]
  [ContinuousSMul G Nₜ] [AddCommGroup N₁]
  (dot : M →+ M →+ N₂) (hdot : ∀ (g : G) x y, dot (g • x) (g • y) = g • dot x y)
  (ev : N₂ ≃+ Nₜ) (hev : ∀ (g : G) z, ev (g • z) = g • ev z)
  (Φ : M ≃+ InternalHom G M Nₜ) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
  (hΦdot : ∀ x y, (Φ x).toAddMonoidHom y = ev (dot x y))

omit [LocallyCompactSpace G] in
include hΦdot in
/-- Tate's duality map, through a self-duality `Φ` given by `dot`, is minus the explicit cup
product along `dot`, read in `Nₜ`. -/
theorem dualityMap1_explicitCoeff1Equiv (x y : H1 G M) :
    dualityMap1 G M Nₜ y (explicitCoeff1Equiv G M Φ continuous_of_discreteTopology
        continuous_of_discreteTopology hΦ x) =
      -explicitCoeff2Equiv G N₂ ev continuous_of_discreteTopology
        continuous_of_discreteTopology hev
        (explicitCup11 G M M N₂ dot continuous_of_discreteTopology hdot x y) := by
  rw [dualityMap1_eq_neg_explicitDualityPairing11]
  congr 1
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    induction y using QuotientAddGroup.induction_on with
    | H b =>
      rw [explicitCoeff1Equiv_mk, explicitDualityPairing11_mk, explicitCup11_mk,
        explicitCoeff2Equiv_apply]
      erw [explicitCoeff2_mk]
      congr 1
      apply Subtype.ext
      funext q
      exact hΦdot _ _

include hΦdot hΦ hev in
/-- **Perfectness from Tate's duality.** If Tate's duality map `α₁` of `M` with values in `Nₜ`
is bijective, `M` is self-dual through `dot` and `ev : N₂ ≃ Nₜ`, and `τ` is a bijection, then the
pairing `(a, b) ↦ τ (a ⌣ b)` of `H¹(G, M)` along `dot` is perfect: every homomorphism
`H¹(G, M) → N₁` is `τ (· ⌣ b)` for a unique `b`. -/
theorem existsUnique_cup_eq_of_bijective (hD : Function.Bijective (dualityMap1 G M Nₜ))
    (τ : continuousCohomology 2 (ofDiscreteModule ℤ G N₂) →+ N₁) (hτ : Function.Bijective τ)
    (f : continuousCohomology 1 (ofDiscreteModule ℤ G M) →+ N₁) :
    ∃! b, ∀ a, τ ((ofDiscreteModulePairing dot hdot).cup 1 1 a b) = f a := by
  let A₁ := explicitH1AddEquivContinuousCohomology G M
  let A₂ := explicitH2AddEquivContinuousCohomology G N₂
  let C₁ := explicitCoeff1Equiv G M Φ continuous_of_discreteTopology
    continuous_of_discreteTopology hΦ
  let C₂ := explicitCoeff2Equiv G N₂ ev continuous_of_discreteTopology
    continuous_of_discreteTopology hev
  let T : H2 G Nₜ ≃+ N₁ := C₂.symm.trans (A₂.trans (AddEquiv.ofBijective τ hτ))
  have key (x y : H1 G M) :
      τ ((ofDiscreteModulePairing dot hdot).cup 1 1 (A₁ x) (A₁ y)) =
        -T (dualityMap1 G M Nₜ y (C₁ x)) := by
    have h := dualityMap1_explicitCoeff1Equiv dot hdot ev hev Φ hΦ hΦdot x y
    change _ = -τ (A₂ (C₂.symm (dualityMap1 G M Nₜ y (C₁ x))))
    rw [show dualityMap1 G M Nₜ y (C₁ x) = _ from h, map_neg, C₂.symm_apply_apply, map_neg,
      map_neg, neg_neg]
    exact congrArg τ (explicitAddEquiv_cup11 G M M N₂ dot hdot x y)
  let F : H1 G (InternalHom G M Nₜ) →+ H2 G Nₜ :=
    -(T.symm.toAddMonoidHom.comp (f.comp (A₁.toAddMonoidHom.comp C₁.symm.toAddMonoidHom)))
  obtain ⟨y, hy⟩ := hD.2 F
  have hF (x : H1 G M) : dualityMap1 G M Nₜ y (C₁ x) = -T.symm (f (A₁ x)) := by
    rw [hy]
    change -(T.symm (f (A₁ (C₁.symm (C₁ x))))) = _
    rw [C₁.symm_apply_apply]
  refine ⟨A₁ y, fun a ↦ ?_, fun b hb ↦ ?_⟩
  · rw [← A₁.apply_symm_apply a, key, hF, map_neg, T.apply_symm_apply, neg_neg]
  · rw [← A₁.apply_symm_apply b]
    congr 1
    apply hD.1
    refine AddMonoidHom.ext fun c ↦ ?_
    rw [← C₁.apply_symm_apply c]
    have h₁ := hb (A₁ (C₁.symm c))
    rw [← A₁.apply_symm_apply b, key] at h₁
    rw [hF, ← h₁, map_neg, T.symm_apply_apply, neg_neg]

end AbstractDuality

section LevelSelfDual

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  [T2Space (OuterPullback ρ)]
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (P : Subgroup (Gamma ρ))
  [Finite (Gamma ρ ⧸ P)] (m : ℕ) (χ' : geomKernel ρ →ₜ* ℤ_[p]ˣ)

omit [CompactSpace D] [IsTopologicalGroup G] [T2Space (OuterPullback ρ)] in
/-- `incl(Δ)` acts trivially on `ℤ/p^m[Γ/Γ](χ)`. -/
theorem geomKernel_smul_levelMod_top (x : geomKernel ρ) (φ : LevelMod p s χ ⊤ m) :
    x • φ = φ := by
  apply levelEv_injective p s χ m
  change levelEv p s χ m ((x : OuterPullback ρ) • φ) = _
  obtain ⟨d, hd⟩ := x.2
  rw [levelEv_smul, ← hd, OuterPullback.proj_incl, map_one, Units.val_one, map_one, one_mul]

variable {χ'} in
omit [CompactSpace D] [IsTopologicalGroup G] [T2Space (OuterPullback ρ)] in
/-- `incl(Δ)` acts trivially on `I(χ')/p^m` when `χ'` is trivial. -/
theorem zmodTwist_smul_of_eq_one (hχ' : ∀ x, χ' x = 1) (x : geomKernel ρ)
    (z : ZModTwist χ' m) : x • z = z := by
  ext
  rw [ZModTwist.val_smul, charScalar_apply, hχ', Units.val_one, map_one, one_mul]

/-- The identification `ℤ/p^m(χ²) → I(χ')/p^m`, evaluation at the trivial coset. -/
def levelTwistEquiv : LevelMod p s (χ ^ 2) ⊤ m ≃+ ZModTwist χ' m :=
  (AddEquiv.ofBijective (levelEv p s (χ ^ 2) m)
    ⟨levelEv_injective p s (χ ^ 2) m, fun a ↦ ⟨levelEmb p s (χ ^ 2) m a, rfl⟩⟩).trans
    (ZModTwist.equiv χ' m).symm

variable {χ'} in
omit [CompactSpace D] [IsTopologicalGroup G] [T2Space (OuterPullback ρ)] in
/-- `levelTwistEquiv` is `incl(Δ)`-equivariant when `χ'` is trivial: both sides carry the
trivial action. -/
theorem levelTwistEquiv_smul (hχ' : ∀ x, χ' x = 1) (x : geomKernel ρ)
    (z : LevelMod p s (χ ^ 2) ⊤ m) :
    levelTwistEquiv p s χ m χ' (x • z) = x • levelTwistEquiv p s χ m χ' z := by
  rw [geomKernel_smul_levelMod_top, zmodTwist_smul_of_eq_one p m hχ']

/-- **The coset dot product as a self-duality** `ℤ/p^m[Γ/P] → Hom(ℤ/p^m[Γ/P], I(χ')/p^m)`. -/
def levelDotDual :
    LevelMod p s χ P m →+ InternalHom (geomKernel ρ) (LevelMod p s χ P m) (ZModTwist χ' m) where
  toFun ψ := InternalHom.of _ ((levelTwistEquiv p s χ m χ').toAddMonoidHom.comp
    (levelDot p s χ P m ψ))
  map_zero' := by
    ext y
    simp
  map_add' ψ ψ' := by
    ext y
    simp

omit [CompactSpace D] [IsTopologicalGroup G] [T2Space (OuterPullback ρ)] in
/-- `levelDotDual ψ` sends `y` to the dot product of `ψ` and `y`, read in `I(χ')/p^m`. -/
theorem levelDotDual_apply (ψ y : LevelMod p s χ P m) :
    (levelDotDual p s χ P m χ' ψ).toAddMonoidHom y =
      levelTwistEquiv p s χ m χ' (levelDot p s χ P m ψ y) :=
  rfl

variable {χ'} in
omit [CompactSpace D] [IsTopologicalGroup G] [T2Space (OuterPullback ρ)] in
/-- `levelDotDual` is `incl(Δ)`-equivariant when `χ'` is trivial (`levelDot_smul`). -/
theorem levelDotDual_smul (hχ' : ∀ x, χ' x = 1) (x : geomKernel ρ) (ψ : LevelMod p s χ P m) :
    levelDotDual p s χ P m χ' (x • ψ) = x • levelDotDual p s χ P m χ' ψ := by
  refine InternalHom.ext (AddMonoidHom.ext fun y ↦ ?_)
  rw [InternalHom.toAddMonoidHom_smul, homAction_apply, levelDotDual_apply,
    levelDotDual_apply, zmodTwist_smul_of_eq_one p m hχ']
  congr 1
  have h := levelDot_smul p s χ P m (x : OuterPullback ρ) ψ (x⁻¹ • y)
  change levelDot p s χ P m ((x : OuterPullback ρ) • ψ) ((x : OuterPullback ρ) • (x⁻¹ • y)) =
    (x : OuterPullback ρ) • _ at h
  rw [show (x : OuterPullback ρ) • (x⁻¹ • y) = y from smul_inv_smul x y] at h
  rw [show x • ψ = (x : OuterPullback ρ) • ψ from rfl, h]
  exact geomKernel_smul_levelMod_top p s (χ ^ 2) m x _

omit [CompactSpace D] [IsTopologicalGroup G] [T2Space (OuterPullback ρ)] in
/-- The coset dot product at the trivial coset is `∑ₜ ψ(t) y(t)`. -/
theorem levelEv_levelDot (ψ y : LevelMod p s χ P m) :
    letI := Fintype.ofFinite (Gamma ρ ⧸ P)
    levelEv p s (χ ^ 2) m (levelDot p s χ P m ψ y) =
      ∑ t, LevelMod.toFun p s χ P m ψ t * LevelMod.toFun p s χ P m y t :=
  rfl

open Classical in
/-- The indicator function of a coset. -/
def levelDelta (t : Gamma ρ ⧸ P) : LevelMod p s χ P m :=
  LevelMod.mk p s χ P m (Pi.single t 1)

omit [CompactSpace D] [IsTopologicalGroup G] [T2Space (OuterPullback ρ)] in
/-- The dot product with the indicator of a coset `t` is the value at `t`. -/
theorem levelEv_levelDot_levelDelta (ψ : LevelMod p s χ P m) (t : Gamma ρ ⧸ P) :
    levelEv p s (χ ^ 2) m (levelDot p s χ P m ψ (levelDelta p s χ P m t)) =
      LevelMod.toFun p s χ P m ψ t := by
  classical
  let := Fintype.ofFinite (Gamma ρ ⧸ P)
  rw [levelEv_levelDot]
  change ∑ u, ψ u * Pi.single (M := fun _ ↦ ZMod (p ^ m)) t 1 u = ψ t
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero]
  convert Finset.sum_ite_eq' Finset.univ t ψ using 1
  simp

omit [CompactSpace D] [IsTopologicalGroup G] [T2Space (OuterPullback ρ)] in
/-- Every function `Γ/P → ℤ/p^m` is the sum of its values times indicators of cosets. -/
theorem eq_sum_nsmul_levelDelta (y : LevelMod p s χ P m) :
    letI := Fintype.ofFinite (Gamma ρ ⧸ P)
    y = ∑ t, (LevelMod.toFun p s χ P m y t).val • levelDelta p s χ P m t := by
  classical
  let := Fintype.ofFinite (Gamma ρ ⧸ P)
  change (y : Gamma ρ ⧸ P → ZMod (p ^ m)) =
    ∑ t, (y t).val • (Pi.single t 1 : Gamma ρ ⧸ P → ZMod (p ^ m))
  conv_lhs => rw [← Finset.univ_sum_single y]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Pi.single_smul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
omit [CompactSpace D] [IsTopologicalGroup G] [T2Space (OuterPullback ρ)] in
omit [IsTopologicalGroup G] in
/-- **The coset dot product is perfect**: `levelDotDual` is a bijection. -/
theorem levelDotDual_bijective : Function.Bijective (levelDotDual p s χ P m χ') := by
  classical
  let := Fintype.ofFinite (Gamma ρ ⧸ P)
  refine ⟨(injective_iff_map_eq_zero _).2 fun ψ h ↦ funext fun t ↦ ?_, fun φ ↦ ?_⟩
  · have h₁ := congrArg (fun φ ↦ (ZModTwist.equiv χ' m)
      (φ.toAddMonoidHom (levelDelta p s χ P m t))) h
    change levelEv p s (χ ^ 2) m (levelDot p s χ P m ψ (levelDelta p s χ P m t)) = 0 at h₁
    rw [levelEv_levelDot_levelDelta] at h₁
    exact h₁
  · refine ⟨LevelMod.mk p s χ P m fun t ↦
      (ZModTwist.equiv χ' m) (φ.toAddMonoidHom (levelDelta p s χ P m t)), ?_⟩
    refine InternalHom.ext (AddMonoidHom.ext fun y ↦ (ZModTwist.equiv χ' m).injective ?_)
    change levelEv p s (χ ^ 2) m (levelDot p s χ P m _ y) = _
    rw [levelEv_levelDot]
    conv_rhs => rw [eq_sum_nsmul_levelDelta p s χ P m y]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_nsmul, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
    rfl

end LevelSelfDual

/-- Maps on continuous cohomology along a pair of mutually inverse compatible pairs compose to
the identity. -/
theorem map_map_eq_self_of_comp_eq_id {R : Type} [CommRing R] [TopologicalSpace R] {A B : Type}
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] {X : TopRep R A} {Y : TopRep R B} (φ : B →ₜ* A) (ψ : A →ₜ* B)
    (f : TopRep.res (φ : B →* A) X ⟶ Y) (g : TopRep.res (ψ : A →* B) Y ⟶ X)
    (hθ : φ.comp ψ = ContinuousMonoidHom.id A)
    (hfg : ∀ x : X.V, g.hom.toContinuousLinearMap (f.hom.toContinuousLinearMap x) = x) (n : ℕ)
    (x : continuousCohomology n X) :
    ContinuousCohomology.map ψ g n (ContinuousCohomology.map φ f n x) = x := by
  rw [← CategoryTheory.comp_apply, ← ContinuousCohomology.map_comp]
  exact map_eq_self (φ.comp ψ) ((TopRep.resFunctor (ψ : A →* B)).map f ≫ g) hθ hfg n x

section Trace

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  [T2Space (OuterPullback ρ)]
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (m : ℕ)

omit [CompactSpace D] [IsTopologicalGroup G] [T2Space (OuterPullback ρ)] in
/-- `levelEmb` is a right inverse of `levelEv`: at level `⊤` the functions are constant. -/
theorem levelEmb_levelEv (φ : LevelMod p s χ ⊤ m) :
    levelEmb p s χ m (levelEv p s χ m φ) = φ :=
  levelEv_injective p s χ m rfl

/-- Evaluation at the trivial coset, `ℤ/p^m[Γ/Γ](χ) → ℤ/p^m`, as a coefficient map along any
`θ : Δ → incl(Δ)`, to `ℤ/p^m` with the trivial action of `Δ`. -/
def levelEvAlong (θ : D →ₜ* geomKernel ρ) :
    TopRep.res (θ : D →* geomKernel ρ) (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s χ ⊤ m)) ⟶
      trivialRep ℤ (ZMod (p ^ m)) D :=
  TopRep.ofHom
    { toContinuousLinearMap := ⟨(levelEv p s χ m).toIntLinearMap, continuous_of_discreteTopology⟩
      isIntertwining' d := by
        ext φ
        exact congrArg (levelEv p s χ m) (geomKernel_smul_levelMod_top p s χ m _ φ) }

/-- The constant functions `ℤ/p^m → ℤ/p^m[Γ/Γ](χ)` as a coefficient map along
`incl(Δ) ≅ Δ`. -/
def levelEmbTriv (hc : Subgroup.center D = ⊥) :
    TopRep.res (inclRangeInv ρ hc : geomKernel ρ →* D) (trivialRep ℤ (ZMod (p ^ m)) D) ⟶
      ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s χ ⊤ m) :=
  TopRep.ofHom
    { toContinuousLinearMap := ⟨(levelEmb p s χ m).toIntLinearMap, continuous_of_discreteTopology⟩
      isIntertwining' x := by
        ext a
        exact (geomKernel_smul_levelMod_top p s χ m x _).symm }

/-- `H²(incl(Δ), ℤ/p^m[Γ/Γ](χ)) → H²(Δ, ℤ/p^m)` along `Δ → incl(Δ)` and evaluation at the
trivial coset. -/
def levelTraceMap :
    continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s χ ⊤ m)) ⟶
      continuousCohomology 2 (trivialRep ℤ (ZMod (p ^ m)) D) :=
  ContinuousCohomology.map (inclGeomKernel ρ) (levelEvAlong p s χ m (inclGeomKernel ρ)) 2

/-- `levelTraceMap` is bijective for a centre-free `Δ`: its inverse is the map along
`incl(Δ) ≅ Δ` and the constant functions. -/
theorem levelTraceMap_bijective (hc : Subgroup.center D = ⊥) :
    Function.Bijective (levelTraceMap p s χ m) := by
  refine ⟨Function.LeftInverse.injective (g := ContinuousCohomology.map (inclRangeInv ρ hc)
    (levelEmbTriv p s χ m hc) 2) fun z ↦ ?_,
    Function.RightInverse.surjective (g := ContinuousCohomology.map (inclRangeInv ρ hc)
    (levelEmbTriv p s χ m hc) 2) fun c ↦ ?_⟩
  · exact map_map_eq_self_of_comp_eq_id _ _ _ _ (inclGeomKernel_comp_inclRangeInv ρ hc)
      (fun φ ↦ levelEmb_levelEv p s χ m φ) 2 z
  · exact map_map_eq_self_of_comp_eq_id _ _ _ _ (inclRangeInv_comp_inclGeomKernel ρ hc)
      (fun a ↦ rfl) 2 c

/-- **The trace** `H²(incl(Δ), ℤ/p^m(χ²)) → ℤ/p^m(χ)`, from an isomorphism
`e : H²(Δ, ℤ/p^m) ≅ ℤ/p^m`. -/
def levelTrace (e : continuousCohomology 2 (trivialRep ℤ (ZMod (p ^ m)) D) ≃ₗ[ℤ] ZMod (p ^ m)) :
    continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m)) →+
      LevelMod p s χ ⊤ m where
  toFun z := levelEmb p s χ m (e (levelTraceMap p s (χ ^ 2) m z))
  map_zero' := by rw [map_zero, map_zero, map_zero]
  map_add' z z' := by rw [map_add, map_add, map_add]

/-- **The trace is bijective** for a centre-free `Δ`. -/
theorem levelTrace_bijective (hc : Subgroup.center D = ⊥)
    (e : continuousCohomology 2 (trivialRep ℤ (ZMod (p ^ m)) D) ≃ₗ[ℤ] ZMod (p ^ m)) :
    Function.Bijective (levelTrace p s χ m e) := by
  have hemb : Function.Bijective (levelEmb p s χ m) :=
    ⟨Function.LeftInverse.injective (g := levelEv p s χ m) fun a ↦ rfl,
      Function.RightInverse.surjective (g := levelEv p s χ m) (levelEmb_levelEv p s χ m)⟩
  exact hemb.comp (e.bijective.comp (levelTraceMap_bijective p s (χ ^ 2) m hc))

omit [CompactSpace D] [T2Space (OuterPullback ρ)] in
/-- Inverse conjugation by `g` on `incl(Δ)` restricts to `(act g)⁻¹` on `Δ`. -/
theorem inverseConjugationHom_comp_inclGeomKernel (g : OuterPullback ρ) :
    ((geomKernel ρ).inverseConjugationHom g).comp (inclGeomKernel ρ) =
      (inclGeomKernel ρ).comp
        (ContinuousMonoidHom.toContinuousMonoidHom (OuterPullback.act ρ g)⁻¹) := by
  refine ContinuousMonoidHom.ext fun d ↦ Subtype.ext ?_
  change ((geomKernel ρ).inverseConjugationHom g (inclGeomKernel ρ d) : OuterPullback ρ) =
    OuterPullback.incl ρ ((OuterPullback.act ρ g)⁻¹ d)
  rw [Subgroup.inverseConjugationHom_apply]
  change g⁻¹ * OuterPullback.incl ρ d * g = _
  have h := OuterPullback.mul_incl_mul_inv ρ g⁻¹ d
  rw [inv_inv, map_inv] at h
  exact h

omit [CompactSpace D] [T2Space (OuterPullback ρ)] in
/-- On `H²(incl(Δ), ℤ/p^m[Γ/Γ](χ))`, conjugation by `g` becomes the action of `act g` on
`H²(Δ, ℤ/p^m)` times `χ(g)`. -/
theorem levelTraceMap_conjH (g : OuterPullback ρ)
    (z : continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s χ ⊤ m))) :
    levelTraceMap p s χ m (Standard.conjH (geomKernel ρ) (LevelMod p s χ ⊤ m) 2 g z) =
      (((PadicInt.toZModPow m ((χ (OuterPullback.proj ρ g) : ℤ_[p]ˣ) : ℤ_[p])).val : ℕ) : ℤ) •
        autCohomAction ℤ (ZMod (p ^ m)) (OuterPullback.act ρ g) 2 (levelTraceMap p s χ m z) := by
  set k : ℤ := (((PadicInt.toZModPow m ((χ (OuterPullback.proj ρ g) : ℤ_[p]ˣ) : ℤ_[p])).val :
    ℕ) : ℤ) with hk
  let θ : D →ₜ* geomKernel ρ := (inclGeomKernel ρ).comp
    (ContinuousMonoidHom.toContinuousMonoidHom (OuterPullback.act ρ g)⁻¹)
  have h₁ : levelTraceMap p s χ m (Standard.conjH (geomKernel ρ) (LevelMod p s χ ⊤ m) 2 g z) =
      ContinuousCohomology.map θ (k • levelEvAlong p s χ m θ) 2 z := by
    refine map_map_eq_map _ _ θ _ _ _ (inverseConjugationHom_comp_inclGeomKernel g)
      (fun (φ : LevelMod p s χ ⊤ m) ↦ ?_) 2 z
    change levelEv p s χ m (g • φ) = k • levelEv p s χ m φ
    rw [levelEv_smul, hk, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  have h₂ : autCohomAction ℤ (ZMod (p ^ m)) (OuterPullback.act ρ g) 2 (levelTraceMap p s χ m z) =
      ContinuousCohomology.map θ (levelEvAlong p s χ m θ) 2 z :=
    map_map_eq_map _ _ θ _ _ _ rfl (fun φ ↦ rfl) 2 z
  rw [h₁, h₂, TauCeti.ContinuousCohomology.map_smul]
  exact int_smul_eq_zsmul _ _ _

omit [CompactSpace D] [T2Space (OuterPullback ρ)] in
/-- **The trace is equivariant**: if `act g` acts on `H²(Δ, ℤ/p^m) ≅ ℤ/p^m` through `χ(g)⁻¹`,
then the trace intertwines conjugation by `g` on `H²(incl(Δ), ℤ/p^m(χ²))` with the action of
`g` on `ℤ/p^m(χ)`. -/
theorem levelTrace_conjH
    (e : continuousCohomology 2 (trivialRep ℤ (ZMod (p ^ m)) D) ≃ₗ[ℤ] ZMod (p ^ m))
    (he : ∀ (g : OuterPullback ρ) c,
      e (autCohomAction ℤ (ZMod (p ^ m)) (OuterPullback.act ρ g) 2 c) =
      PadicInt.toZModPow m (((χ (OuterPullback.proj ρ g))⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * e c)
    (g : OuterPullback ρ)
    (z : continuousCohomology 2 (ofDiscreteModule ℤ (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m))) :
    levelTrace p s χ m e (Standard.conjH (geomKernel ρ) (LevelMod p s (χ ^ 2) ⊤ m) 2 g z) =
      g • levelTrace p s χ m e z := by
  apply levelEv_injective p s χ m
  rw [levelEv_smul]
  change e (levelTraceMap p s (χ ^ 2) m _) =
    _ * e (levelTraceMap p s (χ ^ 2) m z)
  rw [levelTraceMap_conjH, map_zsmul, he, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
    ← mul_assoc, ← map_mul, ← Units.val_mul, MonoidHom.pow_apply, pow_two, mul_inv_cancel_right]

end Trace

section AutAction

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (p m : ℕ)

/-- The identity of `ℤ/p^m` as a coefficient map along an automorphism `α⁻¹` of `Δ`. -/
def autCoeff (α : ContinuousAut D) :
    TopRep.res (ContinuousMonoidHom.toContinuousMonoidHom α⁻¹ : D →* D)
      (trivialRep ℤ (ZMod (p ^ m)) D) ⟶ trivialRep ℤ (ZMod (p ^ m)) D :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.id ℤ (ZMod (p ^ m))
      isIntertwining' := fun _ ↦ rfl }

/-- `autCohomAction` as a map along `α⁻¹` with the coefficient map `autCoeff`. -/
theorem autCohomAction_eq_map (α : ContinuousAut D) (n : ℕ) :
    autCohomAction ℤ (ZMod (p ^ m)) α n =
      ContinuousCohomology.map (ContinuousMonoidHom.toContinuousMonoidHom α⁻¹) (autCoeff p m α) n :=
  rfl

/-- The action of automorphisms on `Hⁿ(Δ, ℤ/p^m)` is multiplicative. -/
theorem autCohomAction_mul (α β : ContinuousAut D) (n : ℕ)
    (c : continuousCohomology n (trivialRep ℤ (ZMod (p ^ m)) D)) :
    autCohomAction ℤ (ZMod (p ^ m)) (α * β) n c =
      autCohomAction ℤ (ZMod (p ^ m)) α n (autCohomAction ℤ (ZMod (p ^ m)) β n c) := by
  rw [autCohomAction_eq_map, autCohomAction_eq_map, autCohomAction_eq_map]
  refine (map_map_eq_map (ContinuousMonoidHom.toContinuousMonoidHom β⁻¹)
    (ContinuousMonoidHom.toContinuousMonoidHom α⁻¹)
    (ContinuousMonoidHom.toContinuousMonoidHom (α * β)⁻¹) (autCoeff p m β) (autCoeff p m α)
    (autCoeff p m (α * β)) ?_ (fun _ ↦ rfl) n c).symm
  refine ContinuousMonoidHom.ext fun x ↦ ?_
  rw [mul_inv_rev]
  rfl

/-- **Inner automorphisms act trivially on `Hⁿ(Δ, ℤ/p^m)`**
(`TauCeti.ContinuousCohomology.map_eq_id_of_inner`). -/
theorem autCohomAction_conj [LocallyCompactSpace D] (d : D) (n : ℕ)
    (c : continuousCohomology n (trivialRep ℤ (ZMod (p ^ m)) D)) :
    autCohomAction ℤ (ZMod (p ^ m)) (ContinuousAut.conj d) n c = c := by
  have h := TauCeti.ContinuousCohomology.map_eq_id_of_inner (X := trivialRep ℤ (ZMod (p ^ m)) D)
    d (ContinuousMonoidHom.toContinuousMonoidHom (ContinuousAut.conj d)⁻¹)
    (fun x ↦ ContinuousAut.conj_inv_apply d x)
    (TopRep.ofHom
      { toContinuousLinearMap := ContinuousLinearMap.id ℤ (ZMod (p ^ m))
        isIntertwining' := fun _ ↦ rfl }) (fun _ ↦ rfl)
    (isSmoothDiscrete_trivial ℤ (ZMod (p ^ m))) n
  exact ConcreteCategory.congr_hom h c

end AutAction

section GeomAction

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {ρ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}

omit [NumberField K] in
/-- **`Π` acts on `H²(Δ, ℤ/p^m) ≅ ℤ/p^m` through `χ⁻¹`**: `exists_H2_equiv_zmod`, as `act g`
differs from `conjAut y` by an inner automorphism when `y ∈ π₁(X)` maps to the image of `g` in
`G_{K,S}` (`hπ`), and `χ` is the cyclotomic character there (`hcyc`). -/
theorem exists_H2_equiv_zmod_act (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F)
    (χ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ℤ_[p]ˣ)
    (hπ : ρ.comp ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom.comp
      (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom g) =
      cyclotomicCharacter (Kbar K F) p g.toRingEquiv) (m : ℕ) :
    ∃ e : continuousCohomology 2 (trivialRep ℤ (ZMod (p ^ m)) (GeomProP K F p)) ≃ₗ[ℤ]
        ZMod (p ^ m),
      ∀ (g : OuterPullback ρ) c,
        e (autCohomAction ℤ (ZMod (p ^ m)) (OuterPullback.act ρ g) 2 c) =
          PadicInt.toZModPow m (((χ (OuterPullback.proj ρ g))⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * e c := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap K F).injective).2 inferInstance
  obtain ⟨e, he⟩ := exists_H2_equiv_zmod p hF hg m
  refine ⟨e, fun g c ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk'_surjective _ (OuterPullback.proj ρ g)
  obtain ⟨y, rfl⟩ := surjective_pi1Res hF σ
  have hy : (Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)) (pi1Res K F y) =
      OuterPullback.proj ρ g := hσ
  have hmk : ContinuousOut.mk (OuterPullback.act ρ g) = ContinuousOut.mk (conjAut K F p y) := by
    rw [OuterPullback.mk_act, ← hy]
    exact DFunLike.congr_fun hπ y
  obtain ⟨d, hd⟩ := QuotientGroup.eq.mp hmk.symm
  have hact : OuterPullback.act ρ g = conjAut K F p y * ContinuousAut.conj d := by
    rw [hd, mul_inv_cancel_left]
  rw [hact, autCohomAction_mul, autCohomAction_conj, he, ← hy]
  change _ = PadicInt.toZModPow m (((χ ((Standard.galSMk (K := K) (Kb := Kbar K F)
    (S : Set ℕ)).toMonoidHom (pi1Res K F y)))⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * e c
  rw [hcyc]

end GeomAction

end SectionConjecture
