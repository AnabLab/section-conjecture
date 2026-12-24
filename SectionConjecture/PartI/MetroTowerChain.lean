import SectionConjecture.PartI.MetroClassesTateNaturality
import SectionConjecture.Standard.KummerNaturality
import SectionConjecture.PartI.DefectCounting

/-!
# Theorem 5.1: the local chain of the level estimate

Ingredients of the proof of Theorem 5.1 (`metrotower`, draft §5, `manuscript/splitglobal.tex`
l.559–595), in `PartI/MetroTowerProof.lean`:

* small facts on `ℤ_p`-modules and on reduction spans;
* `AbelianVariety.pointHom` as a monoid homomorphism from `(A ⟶ B, ∘)`;
* `LocalLevelComparison.isTateClassZ_pushPull` and `LocalLevelComparison.lam_kummer_pushPullEnd`:
  the endomorphism `|W| − i_n a_n` of `J'_n` matches the projector `N_W` on the group side, on
  classes of local systems and on Kummer classes;
* `lam_kummer_splitnorm`: from `splitnorm`'s decomposition `m (a_n Q − t − p^{s-1} R') = 0`, the
  relation `|W| λ'(κ Q) = λ'(κ(i_n t)) + p^{s-1} λ'(κ(i_n R'))` between Kummer classes.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti TauCeti.ContCohomology LocalCover SplitLocal Standard
open Standard.KummerNaturality
open scoped Semidirect

local notation "k̄" => AlgebraicClosure

section Helpers

/-- The reductions of a restriction to `N` span the same subspace as those of `N`. -/
theorem PartI.reductionSpan_comp_subtype {R k M W : Type*} [CommRing R] [Field k] [AddCommGroup M]
    [Module R M] [AddCommGroup W] [Module k W] {σ : R →+* k} (f : M →ₛₗ[σ] W)
    (N : Submodule R M) :
    PartI.reductionSpan (f.comp N.subtype) ⊤ = PartI.reductionSpan f N := by
  unfold PartI.reductionSpan
  congr 1
  ext w
  constructor
  · rintro ⟨x, -, rfl⟩
    exact ⟨x, x.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, trivial, rfl⟩

/-- A free `ℤ_p`-module has no `ℕ`-torsion. -/
theorem eq_zero_of_nsmul_eq_zero_of_free {p : ℕ} [Fact p.Prime] {R : Type*} [AddCommGroup R]
    [Module ℤ_[p] R] [Module.Free ℤ_[p] R] (m : ℕ) (x : R) (hm : 0 < m) (h : m • x = 0) :
    x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p]] at h
  exact (smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

/-- The span of the image of a finite set has rank at most its cardinality. -/
theorem finrank_span_image_finset_le {p : ℕ} [Fact p.Prime] {ι R : Type*} [AddCommGroup R]
    [Module ℤ_[p] R] (S : Finset ι) (F : ι → R) :
    Module.finrank ℤ_[p] (Submodule.span ℤ_[p] (F '' (S : Set ι))) ≤ S.card := by
  classical
  rw [← Finset.coe_image]
  exact (finrank_span_finset_le_card _).trans Finset.card_image_le

end Helpers

section PointHom

open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom CategoryTheory.MonObj

variable {K₀ : Type} [Field K₀] {A B : AlgebraicGeometry.AbelianVariety K₀} (R : Type) [CommRing R]
  [Algebra K₀ R]

/-- The map of points of a product of homomorphisms (the pointwise group law) is the sum. -/
theorem AbelianVariety.pointHom_mul (f g : A ⟶ B) :
    AbelianVariety.pointHom (f * g) R =
      AbelianVariety.pointHom f R + AbelianVariety.pointHom g R := by
  ext P
  change Additive.toMul P ≫ AlgebraicGeometry.AbelianVariety.Hom.toOverHom (f * g) =
    (Additive.toMul P ≫ AlgebraicGeometry.AbelianVariety.Hom.toOverHom f) *
      (Additive.toMul P ≫ AlgebraicGeometry.AbelianVariety.Hom.toOverHom g)
  rw [AlgebraicGeometry.AbelianVariety.Hom.toOverHom_mul]
  exact MonObj.comp_mul (M := B.toOver) _ _ _

/-- `pointHom` as a homomorphism from the group of homomorphisms. -/
def AbelianVariety.pointHomMonoidHom : (A ⟶ B) →* Multiplicative
    ((ofTC A).Point R →+ (ofTC B).Point R) :=
  MonoidHom.mk' (fun f ↦ Multiplicative.ofAdd (AbelianVariety.pointHom f R))
    fun f g ↦ by rw [AbelianVariety.pointHom_mul]; rfl

theorem AbelianVariety.pointHom_div (f g : A ⟶ B) :
    AbelianVariety.pointHom (f / g) R = AbelianVariety.pointHom f R - AbelianVariety.pointHom g R :=
  congrArg Multiplicative.toAdd (map_div (AbelianVariety.pointHomMonoidHom (A := A) (B := B) R) f g)

theorem AbelianVariety.pointHom_zpow (f : A ⟶ B) (n : ℤ) :
    AbelianVariety.pointHom (f ^ n) R = n • AbelianVariety.pointHom f R :=
  congrArg Multiplicative.toAdd
    (map_zpow (AbelianVariety.pointHomMonoidHom (A := A) (B := B) R) f n)

/-- The points map of `n • 1 - e` in the endomorphism ring. -/
theorem AbelianVariety.pointHom_zsmul_one_sub (n : ℤ) (e : AlgebraicGeometry.AbelianVariety.End A)
    (P : (ofTC A).Point R) :
    AbelianVariety.pointHom (AlgebraicGeometry.AbelianVariety.End.toHom (n • 1 - e)) R P =
      n • P - AbelianVariety.pointHom (AlgebraicGeometry.AbelianVariety.End.toHom e) R P := by
  rw [AlgebraicGeometry.AbelianVariety.End.toHom_sub,
    AlgebraicGeometry.AbelianVariety.End.toHom_zsmul,
    AlgebraicGeometry.AbelianVariety.End.toHom_one, AbelianVariety.pointHom_div,
    AbelianVariety.pointHom_zpow, AbelianVariety.pointHom_id]
  rfl

end PointHom

section Chain

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {k : Type} [Field k] [CharZero k] {ρ : Field.absoluteGaloisGroup k →* ContinuousOut D}
  {p : ℕ} [Fact p.Prime] {s : AbelianSplitting ρ} {χ : Field.absoluteGaloisGroup k →* ℤ_[p]ˣ}
  {L W : Subgroup (TopologicalAbelianization D)} {hL : IsImageStable ρ L}
  {hW : IsImageStable ρ W} {b : ℕ}
  [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]
  [∀ n : ℕ, Finite (Gamma ρ ⧸ localLevel ρ p hL b n)]
  [∀ n : ℕ, Finite (Gamma ρ ⧸
    gammaSubgroup ρ (bnwSubgroup p L W b n) (isImageStable_bnwSubgroup hL hW b n))]
  {hρ : Continuous ρ} {hχ : Continuous χ}
  {hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))}
  {hH : ∀ n : ℕ, IsOpen (localLevel ρ p hL b n : Set (Gamma ρ))}
  {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k} {O : ValuationSubring k}
  {𝒢 : GoodModels 𝒥 z O} {Ω : Type} [Field Ω] [Algebra k Ω] {V : ValuationSubring Ω}
  {hV : V.comap (algebraMap k Ω) = O} {W' : Submodule ℤ_[p] (tate 𝒥 Ω p)}
  {qZ : ∀ n : ℕ, ZQuotient 𝒥 z 𝒢 Ω hV p b n} {𝒥Z : ∀ n : ℕ, (qZ n).curve.AbelJacobiSystem}
  {Cn : ℕ → SmoothProjCurve k} {isoC : ∀ n : ℕ, (Cn n).toOver ≅ cover 𝒥 z (p ^ n)}
  {𝒥C : ∀ n : ℕ, (Cn n).AbelJacobiSystem} [CompactSpace (OuterPullback ρ)]

/-- The endomorphism `|W| − smallE = |W| − i_n a_n` of `J'_n`, which `ℒ.pushPull` matches with the
projector `N_W` on the group side. -/
abbrev pushPullEnd (n : ℕ) : AlgebraicGeometry.AbelianVariety.End (𝒥Z n).J :=
  (Nat.card (wImage 𝒢 hV p b n W') : ℤ) • 1 - smallE (qZ n) (𝒥Z n) W'

omit [∀ n : ℕ, Finite (Gamma ρ ⧸
    gammaSubgroup ρ (bnwSubgroup p L W b n) (isImageStable_bnwSubgroup hL hW b n))] in
/-- If `c` is the class of the local system `y`, then `(|W| − smallE)_* c` is the class of the
system `N_W y`. -/
theorem LocalLevelComparison.isTateClassZ_pushPull
    (ℒ : LocalLevelComparison s χ hW hρ hχ hq hH W' qZ 𝒥Z isoC 𝒥C) (n : ℕ)
    {c : continuousCohomology 1 (tateRep (ofTC (𝒥Z n).J) k p)}
    {y : levelEdgeSystem p s χ (localLevel ρ p hL b n) hρ hχ (hH n)}
    (hy : ℒ.IsTateClassZ n c y) :
    ∃ y' : levelEdgeSystem p s χ (localLevel ρ p hL b n) hρ hχ (hH n),
      (∀ m, (y' : ∀ m, LevelEdgeH p s χ (localLevel ρ p hL b n) hρ hχ (hH n) m) m =
        levelEdgePushPull p s χ m (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
          (bnSubgroup_le_bnwSubgroup L W b n)) hρ hχ (hH n)
          ((y : ∀ m, LevelEdgeH p s χ (localLevel ρ p hL b n) hρ hχ (hH n) m) m)) ∧
      ℒ.IsTateClassZ n (ContinuousCohomology.map (ContinuousMonoidHom.id _)
        (tateRepHom k p (AlgebraicGeometry.AbelianVariety.End.toHom
          (pushPullEnd (𝒢 := 𝒢) (W' := W') (qZ := qZ) (𝒥Z := 𝒥Z) n))) 1 c) y' := by
  have : T2Space (Field.absoluteGaloisGroup k) := krullTopology_t2
  have hle := gammaSubgroup_mono (isImageStable_bnSubgroup (p := p) hL b n)
    (isImageStable_bnwSubgroup hL hW b n) (bnSubgroup_le_bnwSubgroup (p := p) L W b n)
  let v : ∀ m, ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ)
      (levelEdgeCoeffs p s χ (localLevel ρ p hL b n) m hρ hχ (hH n)).V ⟶
      ofDiscreteModule ℤ (OuterPullback ρ ⧸ geomKernel ρ)
        (levelEdgeCoeffs p s χ (localLevel ρ p hL b n) m hρ hχ (hH n)).V := fun m ↦
    ofDiscreteModuleMap (levelEdgeCoeffsPushPull p s χ m hle hρ hχ (hH n)).u.toIntLinearMap
      fun g v ↦ (levelEdgeCoeffsPushPull p s χ m hle hρ hχ (hH n)).u_smul g v
  have h := IsTateSystemClass.map hy (a := ContinuousMonoidHom.id _)
    (b := ContinuousMonoidHom.id _) (g' := toQuotientGeomKernel ρ) (fun _ ↦ rfl)
    (V' := fun m ↦ (levelEdgeCoeffs p s χ (localLevel ρ p hL b n) m hρ hχ (hH n)).V)
    (continuous_tateRep _ k p) (ℒ.eZ n) (fun m ↦ TateModule.proj m)
    (tateRepHom k p (AlgebraicGeometry.AbelianVariety.End.toHom
      (pushPullEnd (𝒢 := 𝒢) (W' := W') (qZ := qZ) (𝒥Z := 𝒥Z) n))) v
    (fun m t x hx ↦ by
      refine Subtype.ext ?_
      change ((ℒ.eZ n m ((levelEdgeCoeffsPushPull p s χ m hle hρ hχ (hH n)).u x) :
        TateModuleLevel p ((ofTC (𝒥Z n).J).Point (k̄ k)) m) : (ofTC (𝒥Z n).J).Point (k̄ k)) = _
      rw [ℒ.pushPull n m x, hx]
      rfl)
  exact ⟨⟨_, h.mem_levelEdgeSystem (ℒ.castZ n)⟩, fun m ↦ rfl, h⟩

omit [∀ n : ℕ, Finite (Gamma ρ ⧸
    gammaSubgroup ρ (bnwSubgroup p L W b n) (isImageStable_bnwSubgroup hL hW b n))] in
/-- `λ_n` kills the Kummer class of `(|W| − smallE) Q` (`splitfactor`'s second property with
`ℒ.pushPull`). -/
theorem LocalLevelComparison.lam_kummer_pushPullEnd
    (ℒ : LocalLevelComparison s χ hW hρ hχ hq hH W' qZ 𝒥Z isoC 𝒥C) (n : ℕ)
    {R : Type} [AddCommGroup R]
    (lam : levelEdgeSystem p s χ (localLevel ρ p hL b n) hρ hχ (hH n) →+ R)
    (hlam : ∀ y y' : levelEdgeSystem p s χ (localLevel ρ p hL b n) hρ hχ (hH n),
      (∀ m, (y' : ∀ m, LevelEdgeH p s χ (localLevel ρ p hL b n) hρ hχ (hH n) m) m =
        levelEdgePushPull p s χ m (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
          (bnSubgroup_le_bnwSubgroup L W b n)) hρ hχ (hH n)
          ((y : ∀ m, LevelEdgeH p s χ (localLevel ρ p hL b n) hρ hχ (hH n) m) m)) →
        lam y' = 0)
    (E : continuousCohomology 1 (tateRep (ofTC (𝒥Z n).J) k p) ≃+
      levelEdgeSystem p s χ (localLevel ρ p hL b n) hρ hχ (hH n))
    (hE : ∀ c y, E c = y ↔ ℒ.IsTateClassZ n c y) (Q : (ofTC (𝒥Z n).J).Point k) :
    lam (E (kummer (ofTC (𝒥Z n).J) k p (SectionConjecture.AbelianVariety.pointHom
      (AlgebraicGeometry.AbelianVariety.End.toHom
        (pushPullEnd (𝒢 := 𝒢) (W' := W') (qZ := qZ) (𝒥Z := 𝒥Z) n)) k Q))) = 0 := by
  rw [kummer_pointHom]
  obtain ⟨y', hy', hc⟩ := ℒ.isTateClassZ_pushPull n ((hE _ _).mp rfl)
  rw [(hE _ _).mpr hc]
  exact hlam _ _ hy'

/-- **The `splitnorm` step**: if `λ'` kills the Kummer classes of `(|W| − smallE)Q` and `R` has no
`ℕ`-torsion, then `m (a_n Q − t − p^{s-1} R') = 0` gives
`|W| λ'(κ Q) = λ'(κ(i_n t)) + p^{s-1} λ'(κ(i_n R'))` for `Q = π_{n,*} P`. -/
theorem lam_kummer_splitnorm (n : ℕ) {R : Type} [AddCommGroup R]
    (htf : ∀ (m : ℕ) (x : R), 0 < m → m • x = 0 → x = 0)
    (lam' : continuousCohomology 1 (tateRep (ofTC (𝒥Z n).J) k p) →+ R)
    (hkill : ∀ Q : (ofTC (𝒥Z n).J).Point k, lam' (kummer (ofTC (𝒥Z n).J) k p
      (AbelianVariety.pointHom (AlgebraicGeometry.AbelianVariety.End.toHom
        (pushPullEnd (𝒢 := 𝒢) (W' := W') (qZ := qZ) (𝒥Z := 𝒥Z) n)) k Q)) = 0)
    {P : (ofTC (𝒥C n).J).Point k} {t R' : (ofTC (imageAV (qZ n) (𝒥Z n) W')).Point k} {m s : ℕ}
    (hm : 0 < m)
    (h : m • (AbelianVariety.pointHom ((𝒥C n).pushforward (𝒥Z n) ((isoC n).hom ≫ (qZ n).π) ≫
        imageProj (qZ n) (𝒥Z n) W') k P - t - p ^ (s - 1) • R') = 0) :
    Nat.card (wImage 𝒢 hV p b n W') • lam' (kummer (ofTC (𝒥Z n).J) k p
        (AbelianVariety.pointHom ((𝒥C n).pushforward (𝒥Z n) ((isoC n).hom ≫ (qZ n).π)) k P)) =
      lam' (kummer (ofTC (𝒥Z n).J) k p (AbelianVariety.pointHom (imageIncl (qZ n) (𝒥Z n) W') k t)) +
        p ^ (s - 1) • lam' (kummer (ofTC (𝒥Z n).J) k p
          (AbelianVariety.pointHom (imageIncl (qZ n) (𝒥Z n) W') k R')) := by
  set Q := AbelianVariety.pointHom ((𝒥C n).pushforward (𝒥Z n) ((isoC n).hom ≫ (qZ n).π)) k P
  set i := AbelianVariety.pointHom (imageIncl (qZ n) (𝒥Z n) W') k
  set a := AbelianVariety.pointHom (imageProj (qZ n) (𝒥Z n) W') k
  set F : (ofTC (imageAV (qZ n) (𝒥Z n) W')).Point k →+ R :=
    (lam'.comp (kummer (ofTC (𝒥Z n).J) k p)).comp i
  have haQ : AbelianVariety.pointHom ((𝒥C n).pushforward (𝒥Z n) ((isoC n).hom ≫ (qZ n).π) ≫
      imageProj (qZ n) (𝒥Z n) W') k P = a Q := by
    rw [AbelianVariety.pointHom_comp]; rfl
  have h1 : Nat.card (wImage 𝒢 hV p b n W') • lam' (kummer (ofTC (𝒥Z n).J) k p Q) = F (a Q) := by
    have := hkill Q
    rw [AbelianVariety.pointHom_zsmul_one_sub, ← imageProj_imageIncl,
      AbelianVariety.pointHom_comp, map_sub, map_sub, sub_eq_zero, natCast_zsmul, map_nsmul,
      map_nsmul] at this
    exact this
  have h2 : F (a Q) = F t + p ^ (s - 1) • F R' := by
    rw [haQ] at h
    have := htf m (F (a Q - t - p ^ (s - 1) • R')) hm (by rw [← map_nsmul F m, h, map_zero])
    rw [map_sub, map_sub, map_nsmul, sub_sub, sub_eq_zero] at this
    exact this
  rw [h1, h2]
  rfl

end Chain

end SectionConjecture
