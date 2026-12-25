import SectionConjecture.Standard.PicardAlbanese
import SectionConjecture.PartI.CentreModel
import SectionConjecture.PartI.AbelPoint

/-!
# Comparing the given Jacobian with the Picard variety on points

Work over an algebraically closed extension, in arbitrary characteristic. The Picard
scheme represents the line bundle of the diagonal normalized at the base point.
The map to this group scheme factors through its abelian part because the curve is
reduced. On points the resulting map has values in the group of sections.
-/

namespace SectionConjecture.JacobianExistence

open CategoryTheory Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open scoped CategoryTheory.MonObj

noncomputable section

variable {k : Type} [Field k] {C D : AGp (Sp k)} {i : C ⟶ D}

/-- A morphism from a reduced scheme to the Picard scheme factors through its
abelian part, also in positive characteristic. -/
theorem IsAbPart.exists_lift (hi : IsAbPart i) {Y : Over (Sp k)} [IsReduced Y.left]
    (ψ : Y ⟶ PicCore.over D.alg) :
    ∃ a : Y ⟶ (asTC hi.ab).toOver, a.left ≫ i.alg.hom = ψ.left := by
  have := hi.closed
  have := hi.surj
  have : IsIso (pullback.fst ψ.left i.alg.hom) :=
    isIso_of_isClosedImmersion_of_surjective _
  let f := inv (pullback.fst ψ.left i.alg.hom) ≫ pullback.snd ψ.left i.alg.hom
  have hf : f ≫ i.alg.hom = ψ.left := by
    dsimp only [f]
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  have hw : f ≫ C.alg.π = Y.hom := by
    rw [← i.alg.over, ← Category.assoc, hf]
    exact ψ.w
  exact ⟨Over.homMk f hw, hf⟩

/-- On rational points, inclusion into the ambient group scheme gives sections. -/
def IsAbPart.toSections (hi : IsAbPart i) :
    (ofTC (asTC hi.ab)).Point k →+ Sec D (𝟙 (Sp k)) :=
  (Sec.map i).comp
    ((Sec.pushOver (E := C) (s := (SAV.spec k k).hom)).symm.trans
      (Sec.retag Sp.map_id)).toAddMonoidHom

/-- The abelian part embeds in the sections over the ground field. -/
theorem IsAbPart.toSections_injective (hi : IsAbPart i) :
    Function.Injective hi.toSections := by
  have := hi.closed
  have hinj : Function.Injective (Sec.map (s := 𝟙 (Sp k)) i) := by
    intro x y he
    apply Sec.ext
    apply (cancel_mono i.alg.hom).mp
    simpa only [Sec.map_hom] using congrArg Sec.hom he
  exact hinj.comp (AddEquiv.injective _)

/-- On a factorization through the abelian part, inclusion recovers the original point. -/
theorem IsAbPart.toSections_eval (hi : IsAbPart i) {Y : Over (Sp k)}
    {ψ : Y ⟶ PicCore.over D.alg} {a : Y ⟶ (asTC hi.ab).toOver}
    (ha : a.left ≫ i.alg.hom = ψ.left) (p : Over.mk (𝟙 (Sp k)) ⟶ Y) :
    hi.toSections (Additive.ofMul
      (CartesianMonoidalCategory.toUnit (SAV.spec k k) ≫ p ≫ a)) =
        (secOver D (Over.mk (𝟙 (Sp k)))).symm (p ≫ ψ) := by
  have hu : (CartesianMonoidalCategory.toUnit (SAV.spec k k)).left = 𝟙 _ := by
    simp [SAV.spec]
  apply Sec.ext
  change ((CartesianMonoidalCategory.toUnit (SAV.spec k k)).left ≫ p.left ≫ a.left) ≫
    i.alg.hom = p.left ≫ ψ.left
  rw [hu, Category.id_comp]
  exact (Category.assoc p.left a.left i.alg.hom).trans (congrArg (p.left ≫ ·) ha)

end
end SectionConjecture.JacobianExistence

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory SAV
open scoped CategoryTheory.MonObj

variable {K : Type} [Field K] {k : Type} [Field k] [Algebra K k] {X : SmoothProjCurve K}

/-- An Abel–Jacobi value along the identity is the image of the point `Spec k → X_k → J_k` of
`J_k` in `J(k)`. -/
theorem abelValue_id_eq (J : TauCeti.AlgebraicGeometry.AbelianVariety K)
    (φ : X.baseChange k ⟶ (J.baseChange k).toOver) (w : SAV.spec K k ⟶ X.toOver) :
    abelValue (ofTC J) φ (AlgHom.id K k) w =
      (baseChangeAbVarPointEquiv (E := k) (L := k) J).symm
        (Additive.ofMul (CartesianMonoidalCategory.toUnit (SAV.spec k k) ≫
          X.rationalPointOfSpec w ≫ φ)) := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  have hu : (CartesianMonoidalCategory.toUnit (SAV.spec k k)).left = 𝟙 _ := by
    simp [SAV.spec]
  change baseChangePoint (AlgHom.id K k) w ≫ φ.left ≫
      Limits.pullback.fst J.toOver.hom (SAV.spec K k).hom =
    𝟙 _ ≫ (((CartesianMonoidalCategory.toUnit (SAV.spec k k)).left ≫
      (X.rationalPointOfSpec w).left ≫ φ.left) ≫
        Limits.pullback.fst J.toOver.hom (SAV.spec K k).hom)
  rw [hu, SmoothProjCurve.rationalPointOfSpec_left, Category.id_comp, Category.id_comp]
  exact (Category.assoc _ _ _).symm

end SectionConjecture

namespace SectionConjecture.SmoothProjCurve

open CategoryTheory Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open JacobianExistence PicBaseChange
open scoped CategoryTheory.MonObj

variable {K k : Type} [Field K] [Field k] [Algebra K k] [IsAlgClosed k]

set_option maxHeartbeats 400000 in
/-- The universal property of the given Jacobian gives a comparison map to the abelian
part of the Picard scheme. It sends Abel values to the classes of point differences.
If surjective, it has bounded kernel because the two abelian varieties have equal dimension. -/
theorem exists_picardSections_of_jacobian {X : SmoothProjCurve K}
    [IsIntegral (X.sftBaseChange k).X] [AlgebraicGeometry.IsNoetherian (X.sftBaseChange k).X]
    (𝒥 : JacobianData K X) (y₀ : X.Point k)
    (reg : ∀ z, IsRegularLocalRing ((X.sftBaseChange k).X.Os z)) :
    let Y := X.sftBaseChange k
    ∃ (D : AGp (Sp k)) (P : Lines Y (PicCore.over D.alg)),
      IsProper D.alg.π ∧ GeometricallyConnected D.alg.π ∧
      ∃ (r : RepresentsZero Y ⟨y₀.left, Over.w y₀⟩ D P)
        (B : TauCeti.AlgebraicGeometry.AbelianVariety k)
        (f : (ofTC 𝒥.J).Point k →+ (ofTC B).Point k)
        (d : (ofTC B).Point k →+ Sec D (𝟙 (Sp k))), Function.Injective d ∧
        (Function.Surjective f → ∃ n : ℕ, n ≠ 0 ∧ ∀ x, f x = 0 → n • x = 0) ∧
        ∃ u : Y.X.Pic, ∀ (w : SAV.spec K k ⟶ X.toOver) (v : Y.X.PrimeDiv),
          v.val = (X.rationalPointOfSpec w).left (⊥ : PrimeSpectrum k) →
          r.onField (SFT.Cart.id Y)
            (d (f (abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k y₀) (AlgHom.id K k) w))) =
              Scheme.WeilDiv.toPic reg (Finsupp.single v 1) - u := by
  let Y := X.sftBaseChange k
  let q : star k ⟶ Y := ⟨y₀.left, Over.w y₀⟩
  let c := SFT.Cart.id Y
  have : IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : IsProjective Y.π := X.isProjective_sftBaseChange k q
  obtain ⟨D, P, hp, hc, r, ψ, hψ⟩ := X.exists_picardAbel_sftBaseChange k q
  have : IsProper D.alg.π := hp.isProper
  have : GeometricallyConnected D.alg.π := hc
  obtain ⟨C, i, hi⟩ := exists_abPart D
  have : IsReduced (PicCore.over Y).left := inferInstanceAs (IsReduced Y.X)
  obtain ⟨a, ha⟩ := hi.exists_lift ψ
  have heval (p : star k ⟶ Y) (v w : Y.X.PrimeDiv)
      (hv : v.val = p.hom (⊥ : PrimeSpectrum k)) (hw : w.val = q.hom (⊥ : PrimeSpectrum k)) :
      r.onField c ((secOver D (Over.mk (𝟙 (Sp k)))).symm (PicCore.toOver p ≫ ψ)) =
        Scheme.WeilDiv.toPic reg (Finsupp.single v 1 - Finsupp.single w 1) := by
    have hq : q.hom ≫ c.hom = 𝟙 (Sp k) ≫ q.hom := by
      change q.hom ≫ 𝟙 _ = 𝟙 _ ≫ q.hom
      rw [Category.comp_id, Category.id_comp]
    have hl : (cartLift c (PicCore.toOver p)).hom = p.hom := by
      have h := c.pb.lift_fst p.hom (𝟙 _) (p.over.trans (Category.id_comp _).symm)
      change (cartLift c (PicCore.toOver p)).hom ≫ 𝟙 _ = p.hom at h
      simpa only [Category.comp_id] using h
    exact hψ c reg (PicCore.toOver p) q hq v w (by rw [hl, hv]) hw
  have : IsIntegral (X.baseChangeModel k).toOver.left := inferInstanceAs (IsIntegral Y.X)
  obtain ⟨b, hb⟩ := exists_primeDiv_of_section (X.baseChangeModel k) (p := y₀.left) (Over.w y₀)
  have hz : y₀ ≫ a = MonObj.one (X := (asTC hi.ab).toOver) := by
    have hz' : hi.toSections (Additive.ofMul
        (CartesianMonoidalCategory.toUnit (SAV.spec k k) ≫ y₀ ≫ a)) = 0 := by
      refine (hi.toSections_eval ha (PicCore.toOver q)).trans ?_
      apply r.onField_injective c
      exact (heval q b b hb hb).trans ((congrArg (Scheme.WeilDiv.toPic reg)
        (sub_self _)).trans ((map_zero _).trans (map_zero _).symm))
    have hz'' := congrArg Additive.toMul
      (hi.toSections_injective (hz'.trans (map_zero _).symm))
    apply Over.OverMorphism.ext
    have hu : (CartesianMonoidalCategory.toUnit (SAV.spec k k)).left = 𝟙 _ := by
      simp [SAV.spec]
    have h := congrArg Over.Hom.left hz''
    change (CartesianMonoidalCategory.toUnit (SAV.spec k k)).left ≫ (y₀ ≫ a).left =
      (CartesianMonoidalCategory.toUnit (SAV.spec k k)).left ≫
        (MonObj.one (X := (asTC hi.ab).toOver)).left at h
    rwa [hu, Category.id_comp, Category.id_comp] at h
  obtain ⟨j, hj, -⟩ := (𝒥.isAlbanese k y₀).existsUnique_fac (asTC hi.ab) a hz
  let e := baseChangeAbVarPointEquiv (E := k) (L := k) 𝒥.J
  let g := AV.homPoint (ofTCHom j) k
  let f := g.comp e.toAddMonoidHom
  refine ⟨D, P, hp.isProper, hc, r, asTC hi.ab, f, hi.toSections,
    hi.toSections_injective, ?_, Scheme.WeilDiv.toPic reg (Finsupp.single b 1), ?_⟩
  · intro hf
    have hg : Function.Surjective g := fun z ↦ by
      obtain ⟨x, hx⟩ := hf z
      exact ⟨e x, hx⟩
    obtain ⟨n, hn, hker⟩ := exists_nsmul_ker_of_surjective_isAlbanese
      (X := X) (q := q) (𝒥.isAlbanese k y₀) r hi j hg
    refine ⟨n, hn, fun x hx ↦ e.injective ?_⟩
    rw [map_nsmul, map_zero]
    exact hker (e x) hx
  · intro w v hv
    let p : star k ⟶ Y := ⟨(X.rationalPointOfSpec w).left, Over.w _⟩
    have hval : f (abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k y₀) (AlgHom.id K k) w) =
        Additive.ofMul (CartesianMonoidalCategory.toUnit (SAV.spec k k) ≫
          X.rationalPointOfSpec w ≫ a) := by
      rw [abelValue_id_eq]
      refine (congrArg g (e.apply_symm_apply _)).trans ?_
      apply Additive.toMul.injective
      change (CartesianMonoidalCategory.toUnit (SAV.spec k k) ≫
          X.rationalPointOfSpec w ≫ 𝒥.abelJacobi k y₀) ≫
          TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom j = _
      simp only [Category.assoc, hj]
      rfl
    rw [hval]
    exact (congrArg (r.onField c) (hi.toSections_eval ha (PicCore.toOver p))).trans
      ((heval p v b hv hb).trans (map_sub _ _ _))

end SectionConjecture.SmoothProjCurve
