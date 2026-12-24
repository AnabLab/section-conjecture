import SectionConjecture.PartI.RetainedClasses
import SectionConjecture.PartI.MetroComparison
import SectionConjecture.Foundations.AbVarProduct
import SectionConjecture.Foundations.AbelJacobiBaseChange

/-!
# K1 on `J_n`: the retained translation is the retained endomorphism

Part (c) of K1 (#711), draft §5, splitglobal.tex l.143–150 and l.454–466. Part (b)
(`RetainedClasses.lean`) shows that translation by `retainedNum` multiplies the classes `c_{n,x}`
by `|T_n|`. This file transfers the translation to `J_n` through the comparison of #832:
"the deck action on the cover corresponds to translation on `T/p^n`, up to inversion" (l.150).
So, under `V_{n,m} ≅ J_n[p^m]`, the retained translation is the point map of `E_n = i_n ∘ a_n`.

* `AbelianVariety.endPointHom A E`: the map on `A(K̄)` of an endomorphism `E` of `A_{K̄}`, and
  `endPointHom_baseChange`: for `E = g_{K̄}` it is the point map of `g`.
* `GroupRing.mapEquiv_retainedNum`: transport of `retainedNum` along an isomorphism of groups
  (the version of `mapAut_retainedNum` between two groups).
* `levelDeckHom`, `levelDeckV`: `ℤ[T_n]` acting by translation on `ℤ/p^m[T_n](1)`, a map of
  `incl(Δ)`-modules, and on `V_{n,m} = H¹(incl(Δ), ℤ/p^m[T_n](1))`.
* `CoverTower.mem_levelSubgroups_map_iff`: `G_K` permutes `levelSubgroups ℋ n` when `ℋ` is
  `G_K`-stable.
* `DeckComparison`: a `LevelComparison` together with `θ_T : T ≅ T_pJ_X` and its reductions
  `θ_n : T/p^n ≅ J_X[p^n]`, compatible with `G_K`, and the compatibility `deck` of translation with
  the deck action `τ_n(θ_n t)^ε`, `ε = ±1`. `DeckComparison.nonempty` (`sorry`): it exists.
* `DeckComparison.levelSet`: the subgroups of `T/p^n` corresponding to `levelSubgroups ℋ n`;
  `levelSet_stable`: `tateImage ρ` permutes them when `ℋ` is `G_K`-stable.
* `DeckComparison.e_retainedEdgeCoeffs`: **K1 on `J_n`**. Under `e n m`, the retained translation
  on `V_{n,m}` is the point map of `a_n ≫ i_n`.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
  Foundations.HochschildSerre

open scoped Semidirect

/-! ### Point maps of endomorphisms over `K̄` -/

namespace AbelianVariety

variable {K : Type} [Field K]

local notation "K̄" => AlgebraicClosure K

/-- **The map on `A(K̄)` of an endomorphism of `A_{K̄}`**: the point map of `E` on `A_{K̄}(K̄)`,
transported along `A_{K̄}(K̄) ≃ A(K̄)` (`AV.baseChangePointEquiv`). -/
def endPointHom (A : AbelianVariety K) (E : A.baseChange K̄ ⟶ A.baseChange K̄) :
    (ofTC A).Point K̄ →+ (ofTC A).Point K̄ :=
  let e : ((ofTC A).baseChange K̄).Point K̄ ≃+ (ofTC A).Point K̄ :=
    AV.baseChangePointEquiv (ofTC A) K̄
  let P : ((ofTC A).baseChange K̄).Point K̄ →+ ((ofTC A).baseChange K̄).Point K̄ := pointHom E K̄
  e.toAddMonoidHom.comp (P.comp e.symm.toAddMonoidHom)

/-- `A_{K̄}(K̄) ≃ A(K̄)` carries the point map of `g_{K̄}` to that of `g`. -/
theorem baseChangePointEquiv_pointHom (A : AbelianVariety K) (g : A ⟶ A)
    (x : ((ofTC A).baseChange K̄).Point K̄) :
    AV.baseChangePointEquiv (k := K̄) (ofTC A) K̄ (pointHom (Hom.baseChange g K̄) K̄ x) =
      pointHom g K̄ (AV.baseChangePointEquiv (k := K̄) (ofTC A) K̄ x) := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  refine (AV.baseChangePointEquiv_left (k := K̄) (ofTC A) K̄ _).trans ?_
  change ((Additive.toMul x).left ≫ (Hom.toOverHom (Hom.baseChange g K̄)).left) ≫ _ =
    (Additive.toMul (AV.baseChangePointEquiv (k := K̄) (ofTC A) K̄ x)).left ≫
      (Hom.toOverHom g).left
  rw [AV.baseChangePointEquiv_left (k := K̄) (ofTC A) K̄ x]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  exact toOverHom_baseChange_fst (L := K̄) g

/-- For the base change of a homomorphism `g : A → A`, `endPointHom` is the point map of `g`. -/
theorem endPointHom_baseChange (A : AbelianVariety K) (g : A ⟶ A) :
    endPointHom A (Hom.baseChange g K̄) = pointHom g K̄ := by
  ext P
  obtain ⟨x, rfl⟩ := (AV.baseChangePointEquiv (k := K̄) (ofTC A) K̄).surjective P
  change AV.baseChangePointEquiv (k := K̄) (ofTC A) K̄ (pointHom (Hom.baseChange g K̄) K̄
    ((AV.baseChangePointEquiv (k := K̄) (ofTC A) K̄).symm
      (AV.baseChangePointEquiv (k := K̄) (ofTC A) K̄ x))) = _
  rw [AddEquiv.symm_apply_apply, baseChangePointEquiv_pointHom]

end AbelianVariety

/-! ### Transport of `retainedNum` along an isomorphism -/

namespace GroupRing

variable {G G' : Type*} [CommGroup G] [CommGroup G'] [Fintype G] [Fintype G']

/-- The ring isomorphism `ℤ[G] → ℤ[G']` induced by an isomorphism `φ : G ≃* G'`. -/
abbrev mapEquiv (φ : G ≃* G') : MonoidAlgebra ℤ G →+* MonoidAlgebra ℤ G' :=
  MonoidAlgebra.mapDomainRingHom ℤ (φ : G →* G')

theorem mapEquiv_subgroupSum (φ : G ≃* G') (W : Subgroup G) :
    mapEquiv φ (subgroupSum W) = subgroupSum (W.map (φ : G →* G')) := by
  classical
  simp only [subgroupSum, map_sum, mapEquiv, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single]
  refine Finset.sum_nbij' φ φ.symm ?_ ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact (Subgroup.mem_map_equiv (f := φ)).mpr (by simpa using hg)
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    exact (Subgroup.mem_map_equiv (f := φ)).mp hh
  · intro g _
    simp
  · intro h _
    simp
  · intro g _
    rfl

theorem mapEquiv_averagingNum (φ : G ≃* G') (W : Subgroup G) :
    mapEquiv φ (averagingNum W) = averagingNum (W.map (φ : G →* G')) := by
  rw [averagingNum, averagingNum, map_zsmul, mapEquiv_subgroupSum, Subgroup.index_map_equiv]

omit [Fintype G] [Fintype G'] in
theorem map_plusSubgroup_equiv (φ : G ≃* G') (p n : ℕ) (W : Subgroup G) :
    (plusSubgroup p n W).map (φ : G →* G') = plusSubgroup p n (W.map (φ : G →* G')) := by
  rw [plusSubgroup, plusSubgroup, Subgroup.map_sup]
  congr 1
  ext h
  simp only [Subgroup.mem_map, MonoidHom.mem_range, powMonoidHom_apply]
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨φ g, by simp⟩
  · rintro ⟨g, rfl⟩
    exact ⟨_, ⟨φ.symm g, rfl⟩, by simp⟩

theorem mapEquiv_newKernelNum (φ : G ≃* G') (p n : ℕ) (W : Subgroup G) :
    mapEquiv φ (newKernelNum p n W) = newKernelNum p n (W.map (φ : G →* G')) := by
  rw [newKernelNum, newKernelNum, map_sub, mapEquiv_averagingNum, mapEquiv_averagingNum,
    map_plusSubgroup_equiv]

theorem map_mem_retainedKernels_equiv {p n : ℕ} {𝒮 : Set (Subgroup G)} {𝒮' : Set (Subgroup G')}
    (φ : G ≃* G') (h : ∀ S ∈ 𝒮', S.map (φ.symm : G' →* G) ∈ 𝒮) {W : Subgroup G}
    (hW : W ∈ retainedKernels p n 𝒮) : W.map (φ : G →* G') ∈ retainedKernels p n 𝒮' := by
  obtain ⟨hcyc, hcard, hS⟩ := mem_retainedKernels.mp hW
  have e : G ⧸ W ≃* G' ⧸ W.map (φ : G →* G') := QuotientGroup.congr W _ φ rfl
  have := hcyc
  refine mem_retainedKernels.mpr ⟨isCyclic_of_surjective e e.surjective,
    (Nat.card_congr e.toEquiv).symm.trans hcard, fun S hS' hle ↦ hS _ (h S hS') ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
  obtain ⟨w, hw, hwy⟩ := Subgroup.mem_map.mp (hle hy)
  have : w = φ.symm y := by rw [← hwy]; simp
  exact this ▸ hw

/-- **Transport of `retainedNum`** along an isomorphism `φ : G ≃* G'` that carries `𝒮` to `𝒮'`;
`mapAut_retainedNum` is the case `G' = G`, `𝒮' = 𝒮`. -/
theorem mapEquiv_retainedNum {p n : ℕ} {𝒮 : Set (Subgroup G)} {𝒮' : Set (Subgroup G')}
    (φ : G ≃* G') (h : ∀ S, S ∈ 𝒮 ↔ S.map (φ : G →* G') ∈ 𝒮') :
    mapEquiv φ (retainedNum p n 𝒮) = retainedNum p n 𝒮' := by
  have h₁ : ∀ S ∈ 𝒮', S.map (φ.symm : G' →* G) ∈ 𝒮 := fun S hS ↦ by
    rw [h, Subgroup.map_map]
    simpa using hS
  have h₂ : ∀ S ∈ 𝒮, S.map (φ.symm.symm : G →* G') ∈ 𝒮' := fun S hS ↦ by
    simpa using (h S).mp hS
  rw [retainedNum, retainedNum, map_sum]
  refine Finset.sum_nbij' (fun W ↦ W.map (φ : G →* G')) (fun W ↦ W.map (φ.symm : G' →* G))
    (fun W hW ↦ map_mem_retainedKernels_equiv φ h₁ hW) (fun W hW ↦ ?_) (fun W _ ↦ ?_)
    (fun W _ ↦ ?_) (fun W _ ↦ mapEquiv_newKernelNum φ p n W)
  · simpa using map_mem_retainedKernels_equiv φ.symm h₂ hW
  · simp [Subgroup.map_map]
  · simp [Subgroup.map_map]

omit [Fintype G] [Fintype G'] in
/-- `lift` along a composite is `lift` after `mapDomain`. -/
theorem lift_comp_eq_lift_mapDomain {A : Type*} [Ring A] (f : G' →* A) (ψ : G →* G')
    (x : MonoidAlgebra ℤ G) :
    MonoidAlgebra.lift ℤ A G (f.comp ψ) x =
      MonoidAlgebra.lift ℤ A G' f (MonoidAlgebra.mapDomainRingHom ℤ ψ x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g b => simp [MonoidAlgebra.lift_single, MonoidAlgebra.mapDomain_single]

variable (G) in
/-- `t ↦ t^ε` for `ε = ±1`, an automorphism of a commutative group. -/
def zpowUnitEquiv (ε : ℤˣ) : G ≃* G where
  toFun t := t ^ (ε : ℤ)
  invFun t := t ^ (ε : ℤ)
  left_inv t := by simp only [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    zpow_one]
  right_inv t := by simp only [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    zpow_one]
  map_mul' a b := mul_zpow a b _

omit [Fintype G] in
/-- `t ↦ t^{±1}` maps every subgroup onto itself. -/
theorem map_zpowUnitEquiv (ε : ℤˣ) (U : Subgroup G) :
    U.map (zpowUnitEquiv G ε : G →* G) = U := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact zpow_mem hy _
  · intro hx
    exact ⟨x ^ (ε : ℤ), zpow_mem hx _, (zpowUnitEquiv G ε).right_inv x⟩

end GroupRing

/-! ### Translation as a map of `incl(Δ)`-modules -/

section Deck

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (n m : ℕ)
  [Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]

omit [IsTopologicalGroup G] in
/-- An element of `incl(Δ)` maps to `T` in `Γ`: its component in `tateImage ρ` is trivial. -/
theorem toGammaHom_right_of_mem {x : OuterPullback ρ} (hx : x ∈ geomKernel ρ) :
    (AbelianSplitting.toGammaHom ρ s x).right = 1 := by
  obtain ⟨d, rfl⟩ := hx
  have h : (s.toHom (OuterPullback.incl ρ d)).right = 1 := by
    rw [← SemidirectProduct.rightHom_eq_right, ← MonoidHom.comp_apply, s.rightHom_comp,
      OuterPullback.proj_incl]
  change ((outerAb D).comp ρ).rangeRestrict (s.toHom (OuterPullback.incl ρ d)).right = 1
  rw [h, map_one]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
@[simp]
theorem levelAut_one (q : ℕ) : levelAut ρ q 1 = MulEquiv.refl _ := by
  ext t
  induction t using QuotientGroup.induction_on with
  | H t => simp [levelAut_mk]

/-- **`ℤ[T_n]` acting by translation on `ℤ/p^m[T_n](1)`**, a map of `incl(Δ)`-modules (`incl(Δ)`
maps to the translations `T ≤ Γ`, which commute with each other). -/
def levelDeckHom (x : MonoidAlgebra ℤ (TLevel D (p ^ n))) :
    LevelMod p s χ (gammaLevel ρ (p ^ n)) m →+[geomKernel ρ]
      LevelMod p s χ (gammaLevel ρ (p ^ n)) m where
  toFun φ := LevelMod.mk p s χ _ m (levelRingAct ρ (ZMod (p ^ m)) (ZMod (p ^ m)) (p ^ n) x
    (LevelMod.toFun p s χ _ m φ))
  map_zero' := map_zero _
  map_add' := map_add _
  map_smul' γ φ := by
    have hγ := toGammaHom_right_of_mem s γ.2
    have hx : LevelMod.toFun p s χ _ m ((γ : OuterPullback ρ) • φ) =
        PadicInt.toZModPow m ((χ (OuterPullback.proj ρ γ) : ℤ_[p]ˣ) : ℤ_[p]) •
          fun y ↦ LevelMod.toFun p s χ _ m φ ((AbelianSplitting.toGammaHom ρ s γ)⁻¹ • y) :=
      rfl
    have hid : GroupRing.mapAut (MulEquiv.refl (TLevel D (p ^ n))) x = x := by
      simp [GroupRing.mapAut]
    change LevelMod.mk p s χ _ m (levelRingAct ρ (ZMod (p ^ m)) (ZMod (p ^ m)) (p ^ n) x
        (LevelMod.toFun p s χ _ m ((γ : OuterPullback ρ) • φ))) = (γ : OuterPullback ρ) • _
    rw [hx, map_smul, levelRingAct_comp_smul, hγ, inv_one, levelAut_one, hid]
    rfl

/-- **`ℤ[T_n]` acting by translation on `V_{n,m} = H¹(incl(Δ), ℤ/p^m[T_n](1))`**. -/
def levelDeckV [CompactSpace D] (hρ : Continuous ρ) (hχ : Continuous χ)
    (hq : IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (x : MonoidAlgebra ℤ (TLevel D (p ^ n))) :
    (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq).V →+
      (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq).V :=
  haveI := LevelMod.continuousSMul p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq
  ContCohomology.explicitCoeff1 (geomKernel ρ) (LevelMod p s χ (gammaLevel ρ (p ^ n)) m)
    (levelDeckHom p s χ n m x) continuous_of_discreteTopology

end Deck

/-! ### The comparison with the deck action -/

variable {K F : Type} [Field K] [Field F] [Algebra K F]

local notation "K̄" => AlgebraicClosure K

section Comparison

variable [CharZero K] [CharZero F] {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime]
  (𝒞 : CoverTower f p)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]
  (hρ : Continuous ρ) (hχ : Continuous χ)
  (hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ)))

/-! ### `G_K` permutes the images of `ℋ` in `T_n` -/

namespace CoverTower

/-- The action of `σ ∈ G_K` on `T_n = J_X[p^n]`. -/
def galLevel (σ : Gal(K̄/K)) (n : ℕ) : 𝒞.Deck n →* 𝒞.Deck n :=
  (TateModule.levelMap ((ofTC 𝒞.𝒥X.J).map σ.toAlgHom) n).toMultiplicative

omit [CharZero K] [CharZero F] in
theorem galLevel_inv_comp (σ : Gal(K̄/K)) (n : ℕ) :
    (𝒞.galLevel σ⁻¹ n).comp (𝒞.galLevel σ n) = MonoidHom.id _ := by
  refine MonoidHom.ext fun x ↦ Multiplicative.toAdd.injective (Subtype.ext ?_)
  have h := DFunLike.congr_fun (map_mul (LogBound.Kummer.absolute (F := K) (K := K̄)
    (ofTC 𝒞.𝒥X.J)) σ⁻¹ σ)
    ((Multiplicative.toAdd x : TateModuleLevel p ((ofTC 𝒞.𝒥X.J).Point K̄) n) :
      (ofTC 𝒞.𝒥X.J).Point K̄)
  rw [inv_mul_cancel, map_one] at h
  exact h.symm

omit [CharZero K] [CharZero F] in
/-- The image in `T_n` of `σ(H)` is `σ` applied to the image of `H`. -/
theorem map_galLevel_toSubgroup (σ : Gal(K̄/K)) (H : Submodule ℤ_[p] 𝒞.T) (n : ℕ) :
    (AddSubgroup.toSubgroup (H.toAddSubgroup.map (TateModule.proj n))).map (𝒞.galLevel σ n) =
      AddSubgroup.toSubgroup ((H.map (Standard.integralTateRep (ofTC 𝒞.𝒥X.J) p σ)).toAddSubgroup.map
        (TateModule.proj n)) := by
  ext x
  simp only [Subgroup.mem_map, Multiplicative.mem_toSubgroup, AddSubgroup.mem_map,
    Submodule.mem_toAddSubgroup, Submodule.mem_map]
  constructor
  · rintro ⟨u, ⟨h, hh, hu⟩, rfl⟩
    obtain rfl : u = Multiplicative.ofAdd (TateModule.proj n h) :=
      congrArg Multiplicative.ofAdd hu.symm
    exact ⟨Standard.integralTateRep (ofTC 𝒞.𝒥X.J) p σ h, ⟨h, hh, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, hx⟩
    refine ⟨Multiplicative.ofAdd (TateModule.proj n h), ⟨h, hh, rfl⟩, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [← hx]
    rfl

omit [CharZero K] [CharZero F] in
/-- **`G_K` permutes the images of `T` and of the members of `ℋ` in `T_n`** when `ℋ` is
`G_K`-stable. -/
theorem mem_levelSubgroups_map_iff {ℋ : Set (Submodule ℤ_[p] 𝒞.T)}
    (hℋG : ∀ g, ∀ H ∈ ℋ, H.map (Standard.integralTateRep (ofTC 𝒞.𝒥X.J) p g) ∈ ℋ)
    (σ : Gal(K̄/K)) (n : ℕ) (U : Subgroup (𝒞.Deck n)) :
    U ∈ 𝒞.levelSubgroups ℋ n ↔ U.map (𝒞.galLevel σ n) ∈ 𝒞.levelSubgroups ℋ n := by
  have fwd : ∀ (σ : Gal(K̄/K)) (U : Subgroup (𝒞.Deck n)), U ∈ 𝒞.levelSubgroups ℋ n →
      U.map (𝒞.galLevel σ n) ∈ 𝒞.levelSubgroups ℋ n := by
    rintro σ _ ⟨H, hH, rfl⟩
    refine ⟨H.map (Standard.integralTateRep (ofTC 𝒞.𝒥X.J) p σ), ?_,
      (𝒞.map_galLevel_toSubgroup σ H n).symm⟩
    rcases hH with rfl | hH
    · left
      rw [Submodule.map_top, LinearMap.range_eq_top]
      intro x
      refine ⟨Standard.integralTateRep (ofTC 𝒞.𝒥X.J) p σ⁻¹ x, ?_⟩
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    · exact Or.inr (hℋG σ H hH)
  refine ⟨fwd σ U, fun h ↦ ?_⟩
  have := fwd σ⁻¹ _ h
  rwa [Subgroup.map_map, galLevel_inv_comp, Subgroup.map_id] at this

end CoverTower

/-- **The comparison with the deck action** (draft §5, splitglobal.tex l.143–150): a
`LevelComparison` with
* `θT : T = Δ^ab ≅ T_pJ_X`, and its reductions `θ n` (`θ_mk`);
* `θ n : T/p^n ≅ J_X[p^n] = T_n`, the identification of the translations of `Γ/gammaLevel ρ (p^n)`
  with the deck group of `C_n/X` (`CoverTower.τ`), compatible with `π₁(X)`, which acts on `T/p^n`
  through `r` and on `J_X[p^n]` through `G_K` and `ι`;
* `deck`: under `e n m`, translation by `x ∈ ℤ[T/p^n]` on `V_{n,m}` is the point map of the deck
  action of `θ_n(x)^ε` on `J_n`, for a sign `ε = ±1` ("up to inversion", l.150).

`deck` is stated for every `x ∈ ℤ[T/p^n]`, the `ℤ`-linear extension of the statement for single
translations (`DeckComparison.deck_single`). `θ` is a field, rather than defined from `θT`, so
that the statements at level `n` do not depend on the proof that `θT` induces an isomorphism
modulo `p^n`. `θT` is needed to choose translations that lie in the given subgroups at every
level at once (the elements `a_H` of `eq:diffprod`, splitglobal.tex l.428–432). -/
structure DeckComparison (r : Pi1 K F →* OuterPullback ρ) (ι : Kbar K F ≃ₐ[K] K̄) extends
    LevelComparison 𝒞 s χ hρ hχ hq r ι where
  /-- The identification `T = Δ^ab ≅ T_pJ_X`. -/
  θT : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+ 𝒞.T
  /-- The identification `T/p^n ≅ J_X[p^n]`. -/
  θ : ∀ n : ℕ, TLevel (GeomProP K F p) (p ^ n) ≃* 𝒞.Deck n
  /-- `θ n` is the reduction of `θT` modulo `p^n`. -/
  θ_mk : ∀ (n : ℕ) (t : TopologicalAbelianization (GeomProP K F p)),
    θ n (t : TLevel (GeomProP K F p) (p ^ n)) =
      Multiplicative.ofAdd (TateModule.proj n (θT (Additive.ofMul t)))
  /-- `θ n` is equivariant for `π₁(X)`. -/
  θ_galois : ∀ (n : ℕ) (y : Pi1 K F) (t : TLevel (GeomProP K F p) (p ^ n)),
    θ n (levelAut ρ (p ^ n) (AbelianSplitting.toGammaHom ρ s (r y)).right t) =
      Multiplicative.ofAdd (TateModule.levelMap ((ofTC 𝒞.𝒥X.J).map
        (ι.autCongr (pi1Res K F y)).toAlgHom) n (Multiplicative.toAdd (θ n t)))
  /-- The sign. -/
  ε : ℤˣ
  /-- Translation by `x ∈ ℤ[T/p^n]` is the deck action of `θ_n(x)^ε`. -/
  deck : ∀ (n m : ℕ) (x : MonoidAlgebra ℤ (TLevel (GeomProP K F p) (p ^ n)))
      (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V),
    e n m (levelDeckV p s χ n m hρ hχ (hq n) x v) =
      TateModule.levelMap (AbelianVariety.endPointHom (𝒞.𝒥 n).J (End.toHom (MonoidAlgebra.lift ℤ
        (AbelianVariety.End ((𝒞.𝒥 n).J.baseChange K̄)) (TLevel (GeomProP K F p) (p ^ n))
        (((𝒞.𝒥 n).autAction K̄ (𝒞.c₀ n)).comp ((𝒞.τ n).comp
          ((zpowGroupHom (ε : ℤ)).comp (θ n).toMonoidHom))) x))) m (e n m v)

/-- **The comparison with the deck action exists** (draft §5, splitglobal.tex l.143–150), in the
setting of `LevelComparison.nonempty`.

Proof sketch. `Δ^{ab} ⊗ ℤ_p ≅ T_pJ_X` as `G_K`-modules (S. Lang, *Abelian varieties*,
Interscience, 1959, Chapter VI, Theorem 3; J.-P. Serre, *Algebraic groups and class fields*,
Springer, 1988, Chapter VI, Proposition 9), which gives `θT`. Modulo `p^n` this identifies the
deck group `Δ/Δ_n = T/p^n` of `C_{n,K̄}/X_{K̄}` with `J_X[p^n]`, which gives `θ`. Under
Shapiro's lemma `V_{n,m} ≅ H¹(Δ ∩ H_n, μ_{p^m})`, translation by `t` is conjugation by a lift of
`t` in `Δ`, which on `H¹(π₁(C_{n,K̄}), μ_{p^m}) = J_n[p^m]` (Kummer theory, J. S. Milne, *Étale
cohomology*, Princeton, 1980, III.4.11) is the action of the deck transformation `τ_n(θ t)` or its
inverse, depending on the conventions. Both sides of `deck` are additive in `x`. -/
theorem DeckComparison.nonempty (hF : IsCurveFunctionField K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (π : GK K F →* G) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hs : ∀ g, s.toHom (toDescended ρ (π.comp (pi1Res K F)) hπ (f g)) =
      SemidirectProduct.inr (π g))
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (ι : Kbar K F ≃ₐ[K] K̄) :
    Nonempty (DeckComparison 𝒞 s χ hρ hχ hq (toDescended ρ (π.comp (pi1Res K F)) hπ) ι) := by
  sorry

namespace DeckComparison

variable {𝒞 s χ hρ hχ hq} {r : Pi1 K F →* OuterPullback ρ} {ι : Kbar K F ≃ₐ[K] AlgebraicClosure K}
  (𝒟 : DeckComparison 𝒞 s χ hρ hχ hq r ι)

/-- `deck` for a single translation `t`: it is the deck transformation `τ_n(θ_n t)^ε`. -/
theorem deck_single (n m : ℕ) (t : TLevel (GeomProP K F p) (p ^ n))
    (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V) :
    𝒟.e n m (levelDeckV p s χ n m hρ hχ (hq n) (MonoidAlgebra.single t 1) v) =
      TateModule.levelMap (AbelianVariety.endPointHom (𝒞.𝒥 n).J (End.toHom
        ((𝒞.𝒥 n).autAction K̄ (𝒞.c₀ n) (𝒞.τ n (𝒟.θ n t ^ (𝒟.ε : ℤ)))))) m (𝒟.e n m v) := by
  refine (𝒟.deck n m _ v).trans ?_
  rw [MonoidAlgebra.lift_single, one_smul]
  rfl

/-- **The subgroups of `T/p^n` retained by `ℋ`**: those that `θ n` maps to the images in `T_n` of
`T` and of the members of `ℋ` (`CoverTower.levelSubgroups`). -/
def levelSet (ℋ : Set (Submodule ℤ_[p] 𝒞.T)) (n : ℕ) :
    Set (Subgroup (TLevel (GeomProP K F p) (p ^ n))) :=
  {S | S.map (𝒟.θ n).toMonoidHom ∈ 𝒞.levelSubgroups ℋ n}

/-- **`tateImage ρ` permutes the retained subgroups** when `ℋ` is `G_K`-stable and every element
of `G` comes from `π₁(X)` through `r`. -/
theorem levelSet_stable (hr : Function.Surjective fun y ↦ OuterPullback.proj ρ (r y))
    (ℋ : Set (Submodule ℤ_[p] 𝒞.T))
    (hℋG : ∀ g, ∀ H ∈ ℋ, H.map (Standard.integralTateRep (ofTC 𝒞.𝒥X.J) p g) ∈ ℋ) (n : ℕ) :
    ∀ (g : tateImage ρ) (S : Subgroup (TLevel (GeomProP K F p) (p ^ n))),
      S ∈ 𝒟.levelSet ℋ n ↔ S.map (levelAut ρ (p ^ n) g : _ →* _) ∈ 𝒟.levelSet ℋ n := by
  intro g S
  obtain ⟨g', hg'⟩ := ((outerAb (GeomProP K F p)).comp ρ).rangeRestrict_surjective g
  obtain ⟨y, hy⟩ := hr g'
  have hg : (AbelianSplitting.toGammaHom ρ s (r y)).right = g := by
    have hR : (s.toHom (r y)).right = OuterPullback.proj ρ (r y) :=
      DFunLike.congr_fun s.rightHom_comp (r y)
    change ((outerAb (GeomProP K F p)).comp ρ).rangeRestrict (s.toHom (r y)).right = g
    rw [hR]
    exact (congrArg _ hy).trans hg'
  subst hg
  have hθ : (𝒟.θ n).toMonoidHom.comp
      (levelAut ρ (p ^ n) (AbelianSplitting.toGammaHom ρ s (r y)).right : _ →* _) =
      (𝒞.galLevel (ι.autCongr (pi1Res K F y)) n).comp (𝒟.θ n).toMonoidHom := by
    exact MonoidHom.ext fun t ↦ 𝒟.θ_galois n y t
  change S.map (𝒟.θ n).toMonoidHom ∈ 𝒞.levelSubgroups ℋ n ↔
    (S.map (levelAut ρ (p ^ n) _ : _ →* _)).map (𝒟.θ n).toMonoidHom ∈ 𝒞.levelSubgroups ℋ n
  rw [Subgroup.map_map, hθ, ← Subgroup.map_map]
  exact 𝒞.mem_levelSubgroups_map_iff hℋG _ n _

/-- **K1 on `J_n`** (draft §5, splitglobal.tex l.143–150 and l.454–466). Let `ℋ` be `G_K`-stable
and `F_n` the image of the retained endomorphism `E_n`, with `a_n : J_n → F_n`, `i_n : F_n → J_n`
and `(i_n ∘ a_n)_{K̄} = E_n`, as in Theorem 5.1. Under `e n m : V_{n,m} ≅ J_n[p^m]`, the
retained translation `retainedEdgeCoeffs` on `V_{n,m}` is the point map of `a_n ≫ i_n`. -/
theorem e_retainedEdgeCoeffs (hr : Function.Surjective fun y ↦ OuterPullback.proj ρ (r y))
    (ℋ : Set (Submodule ℤ_[p] 𝒞.T))
    (hℋG : ∀ g, ∀ H ∈ ℋ, H.map (Standard.integralTateRep (ofTC 𝒞.𝒥X.J) p g) ∈ ℋ)
    (Fn : ℕ → AbelianVariety K) (a : ∀ n, (𝒞.𝒥 n).J ⟶ Fn n) (i : ∀ n, Fn n ⟶ (𝒞.𝒥 n).J)
    (hai : ∀ n, Hom.baseChange (a n ≫ i n) K̄ = End.toHom (𝒞.retainedEnd ℋ n)) (n m : ℕ)
    (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V) :
    𝒟.e n m ((retainedEdgeCoeffs p s χ n (𝒟.levelSet ℋ n) (𝒟.levelSet_stable hr ℋ hℋG n) m hρ hχ
        (hq n)).u v) =
      TateModule.levelMap (AbelianVariety.pointHom (a n ≫ i n) K̄) m (𝒟.e n m v) := by
  have := finite_tLevel (ρ := ρ) (p ^ n)
  let := Fintype.ofFinite (TLevel (GeomProP K F p) (p ^ n))
  have := 𝒞.finite_deck n
  let := Fintype.ofFinite (𝒞.Deck n)
  set ψ := (𝒟.θ n).trans (GroupRing.zpowUnitEquiv (𝒞.Deck n) 𝒟.ε)
  have hψ : (ψ : TLevel (GeomProP K F p) (p ^ n) →* 𝒞.Deck n) =
      (GroupRing.zpowUnitEquiv (𝒞.Deck n) 𝒟.ε : 𝒞.Deck n →* 𝒞.Deck n).comp
        (𝒟.θ n).toMonoidHom := rfl
  have key : GroupRing.mapEquiv ψ (GroupRing.retainedNum p n (𝒟.levelSet ℋ n)) =
      GroupRing.retainedNum p n (𝒞.levelSubgroups ℋ n) := by
    refine GroupRing.mapEquiv_retainedNum ψ fun S ↦ ?_
    change S.map (𝒟.θ n).toMonoidHom ∈ 𝒞.levelSubgroups ℋ n ↔
      S.map (ψ : TLevel (GeomProP K F p) (p ^ n) →* 𝒞.Deck n) ∈ 𝒞.levelSubgroups ℋ n
    rw [hψ, ← Subgroup.map_map, GroupRing.map_zpowUnitEquiv]
  have hu : (retainedEdgeCoeffs p s χ n (𝒟.levelSet ℋ n) (𝒟.levelSet_stable hr ℋ hℋG n) m hρ hχ
      (hq n)).u = levelDeckV p s χ n m hρ hχ (hq n)
        (GroupRing.retainedNum p n (𝒟.levelSet ℋ n)) := rfl
  rw [hu, 𝒟.deck, ← AbelianVariety.endPointHom_baseChange, hai, CoverTower.retainedEnd, ← key,
    ← GroupRing.lift_comp_eq_lift_mapDomain]
  rfl

end DeckComparison


end Comparison

end SectionConjecture

end
