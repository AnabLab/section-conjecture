import SectionConjecture.PartI.AbelFactor
import SectionConjecture.PartI.AbelTrace
import SectionConjecture.PartI.BoundedDifferent
import SectionConjecture.PartI.CoverQuotientGalois
import SectionConjecture.PartI.LocalCoverQuotient
import SectionConjecture.PartI.PlaceCentres
import SectionConjecture.Standard.AbelJacobiTheorem
import SectionConjecture.Standard.RationalCurvePoints

/-!
# Centres of places on the local cover

Let `C_N → X` be the local cover (`LocalCover.cover`), `Ω` algebraically closed, and
`η_L : Spec L → (C_N)_Ω` a point with `L` a function field over `Ω`. For a place `R` of `L` let
`β(R) ∈ J(Ω)` be the Jacobian coordinate of the centre of `R` (`placeCentre`). This file proves:

* `SplitLocal.centreAbel_restrict`: `N β(R)` is the Abel–Jacobi value at the centre of `R|_{F_X}`;
* `SplitLocal.jacCoord_toBase_translateT`: translating a point of `(C_N)_Ω` by `t ∈ J[N](Ω)` adds
  `t` to its Jacobian coordinate;
* `SplitLocal.abelSum_jacCoord_principal`: `β` sums to `0` over every principal divisor of `L`;
* `LocalCover.CoverQuotient.exists_galois_translateT`: for a quotient `C_N → C_N / H`, the function
  field of `(C_N)_Ω` is Galois over that of `(C_N / H)_Ω`, and every automorphism is the
  translation by some `t ∈ H`.

They are used for the Kummer root in the cyclic cover (`SpecialKummerRoot.lean`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace SectionConjecture.SplitLocal

open LocalCover CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj

/-- `toBase` of a point followed by a base-changed morphism. -/
theorem toBase_comp_map {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    {W V : Over (Spec (.of K))} (c : SAV.spec Ω Ω ⟶ (baseChangeOver K Ω).obj W) (f : W ⟶ V) :
    toBase (c ≫ (baseChangeOver K Ω).map f) = toBase c ≫ f := by
  apply Over.OverMorphism.ext
  change (c.left ≫ ((baseChangeOver K Ω).map f).left) ≫ pullback.fst _ _ =
    (c.left ≫ pullback.fst _ _) ≫ f.left
  simp only [Over.pullback_map_left, Category.assoc, pullback.lift_fst]

/-- The base change of the local cover `C_N` is proper over `Ω`. -/
theorem isProper_cover_baseChange {K : Type} [Field K] [CharZero K] {X : SmoothProjCurve K}
    (𝒥 : X.AbelJacobiSystem) (z : X.Point K) (Ω : Type) [Field Ω] [Algebra K Ω] {N : ℕ}
    (hN : 0 < N) :
    IsProper ((baseChangeOver K Ω).obj (cover 𝒥 z N)).hom := by
  have : IsProper (X.baseChange K).hom := (X.baseChangeModel K).proper
  have : IsFinite (toCurve 𝒥 z N).left := isFinite_toCurve 𝒥 z hN
  have : IsProper (cover 𝒥 z N).hom := by
    rw [← toCurve_left_comp]
    infer_instance
  change IsProper (pullback.snd (cover 𝒥 z N).hom _)
  infer_instance

variable {K : Type} [Field K] {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem} {z : X.Point K}
  {Ω : Type} [Field Ω] [Algebra K Ω]

variable (K Ω) in
/-- `Spec Ω` over `K`, as `Spec Ω` over `Ω` viewed over `K`. -/
def specOverΩ : SAV.spec K Ω ⟶
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).obj (SAV.spec Ω Ω) :=
  Over.homMk (𝟙 _) (by simp [SAV.spec])

/-- `toBase c` is `c` viewed over `K`, followed by the projection `W_Ω → W`. -/
theorem toBase_eq_comp {W : Over (Spec (.of K))} (c : SAV.spec Ω Ω ⟶ (baseChangeOver K Ω).obj W) :
    toBase c = specOverΩ K Ω ≫ (Over.map (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).map c ≫
      projΩ Ω W := by
  apply Over.OverMorphism.ext
  change c.left ≫ pullback.fst _ _ = 𝟙 _ ≫ c.left ≫ pullback.fst _ _
  rw [Category.id_comp]

/-- `toBase c` lies over `Spec Ω → Spec K`. -/
theorem specOverΩ_comp_projSpecΩ {W : Over (Spec (.of K))}
    (c : SAV.spec Ω Ω ⟶ (baseChangeOver K Ω).obj W) :
    specOverΩ K Ω ≫ (Over.map (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).map c ≫
      projSpecΩ Ω W = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change 𝟙 _ ≫ c.left ≫ pullback.snd _ _ = 𝟙 _
  rw [Category.id_comp]
  have h := Over.w c
  simp only [SAV.spec, Over.mk_hom] at h
  rw [show ((baseChangeOver K Ω).obj W).hom = pullback.snd _ _ from rfl] at h
  rw [h, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  rfl

/-- `specOverΩ_comp_projSpecΩ`, followed by a morphism. -/
theorem specOverΩ_comp_projSpecΩ_assoc {W : Over (Spec (.of K))}
    (c : SAV.spec Ω Ω ⟶ (baseChangeOver K Ω).obj W) {Z : Over (Spec (.of K))}
    (h : SAV.spec K Ω ⟶ Z) :
    specOverΩ K Ω ≫ (Over.map (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).map c ≫
      projSpecΩ Ω W ≫ h = h := by
  calc _ = (specOverΩ K Ω ≫ (Over.map (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).map c ≫
        projSpecΩ Ω W) ≫ h := by simp only [Category.assoc]
    _ = h := by rw [specOverΩ_comp_projSpecΩ, Category.id_comp]

/-- The comparison `J_K ≅ J` is multiplicative. -/
theorem mul_comp_jacSelfIso {Y : Over (Spec (.of K))} (a b : Y ⟶ (jac 𝒥 K).toOver) :
    (a * b) ≫ (jacSelfIso 𝒥).hom = (a ≫ (jacSelfIso 𝒥).hom) * (b ≫ (jacSelfIso 𝒥).hom) := by
  let adj := Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap K K)))
  let e : (Y ⟶ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap K K)))).obj
      𝒥.J.toOver) ≃* ((Over.map (Spec.map (CommRingCat.ofHom (algebraMap K K)))).obj Y ⟶
        𝒥.J.toOver) :=
    { (adj.homEquiv Y 𝒥.J.toOver).symm with
      map_mul' := adjunction_homEquiv_symm_mul adj Y 𝒥.J.toOver }
  have h : e (a * b) = e a * e b := _root_.map_mul e a b
  rw [comp_jacSelfIso, comp_jacSelfIso, comp_jacSelfIso]
  change _ ≫ e (a * b) = (_ ≫ e a) * (_ ≫ e b)
  rw [h, MonObj.comp_mul]
  rfl

/-- The point morphism of `t ∈ J(Ω)`, through `J_K ≅ J`, is `t`. -/
theorem pointMorph_comp_jacSelfIso (t : (ofTC 𝒥.J).Point Ω) :
    pointMorph 𝒥 K t ≫ (jacSelfIso 𝒥).hom = Additive.toMul t := by
  have hs : overMapSelf (SAV.spec K Ω) ≫ specTower = 𝟙 _ := by
    apply Over.OverMorphism.ext
    exact Category.id_comp _
  rw [comp_jacSelfIso, pointMorph]
  change overMapSelf _ ≫ ((Over.mapPullbackAdj _).homEquiv _ _).symm
    (((Over.mapPullbackAdj _).homEquiv _ _) (specTower ≫ ptHom 𝒥 t)) = _
  rw [Equiv.symm_apply_apply, ← Category.assoc, hs, Category.id_comp]
  rfl

/-- **Translating the centre by `t ∈ J[N](Ω)` adds `t` to its Jacobian coordinate.** -/
theorem jacCoord_toBase_translateT {N : ℕ}
    (c : SAV.spec Ω Ω ⟶ (baseChangeOver K Ω).obj (cover 𝒥 z N)) (t : Torsion 𝒥 Ω N) :
    jacCoord 𝒥 z (toBase (c ≫ translateT 𝒥 z t)) =
      jacCoord 𝒥 z (toBase c) + (t : (ofTC 𝒥.J).Point Ω) := by
  have h1 : toBase (c ≫ translateT 𝒥 z t) ≫ toJac 𝒥 z N =
      (toBase c ≫ toJac 𝒥 z N) * pointMorph 𝒥 K (t : (ofTC 𝒥.J).Point Ω) := by
    rw [toBase_eq_comp, toBase_eq_comp, Functor.map_comp]
    simp only [Category.assoc]
    rw [translateT, map_translateΩ_fstΩ_assoc, translateBy_toJac, MonObj.comp_mul,
      MonObj.comp_mul]
    dsimp only [fstΩ, sndΩ]
    rw [specOverΩ_comp_projSpecΩ_assoc]
  have h2 : toBase (c ≫ translateT 𝒥 z t) ≫ toJac 𝒥 z N ≫ (jacSelfIso 𝒥).hom =
      (toBase c ≫ toJac 𝒥 z N ≫ (jacSelfIso 𝒥).hom) *
        Additive.toMul (t : (ofTC 𝒥.J).Point Ω) := by
    rw [← Category.assoc, h1, mul_comp_jacSelfIso, pointMorph_comp_jacSelfIso, Category.assoc]
  exact congrArg Additive.ofMul h2

/-- The point `c ≫ a` of `J_Ω`, for `a` the base change of the Jacobian coordinate, is the Jacobian
coordinate of `toBase c`. -/
theorem baseChangeAbVarPointEquiv_symm_jacCoord {N : ℕ}
    (c : SAV.spec Ω Ω ⟶ (baseChangeOver K Ω).obj (cover 𝒥 z N)) :
    (baseChangeAbVarPointEquiv (E := Ω) (L := Ω) 𝒥.J).symm
        (Additive.ofMul (c ≫ (baseChangeOver K Ω).map (toJac 𝒥 z N ≫ (jacSelfIso 𝒥).hom))) =
      jacCoord 𝒥 z (toBase c) := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  change 𝟙 _ ≫ ((c.left ≫ ((baseChangeOver K Ω).map (toJac 𝒥 z N ≫
    (jacSelfIso 𝒥).hom)).left) ≫ pullback.fst _ _) =
      (c.left ≫ pullback.fst _ _) ≫ (toJac 𝒥 z N ≫ (jacSelfIso 𝒥).hom).left
  simp only [Over.pullback_map_left, Category.id_comp, Category.assoc, pullback.lift_fst]

variable [IsAlgClosed Ω]

/-- **The Abel value at the centre of a restricted place.** Let `η_L : Spec L → (C_N)_Ω` lie over
`η_X : Spec F_X → X_Ω`. The Abel–Jacobi value at the centre of `R|_{F_X}` is `N` times the
Jacobian coordinate of the centre of `R` on `C_N` (`abelValue_toCurve`). -/
theorem centreAbel_restrict {N : ℕ} [IsProper ((baseChangeOver K Ω).obj (cover 𝒥 z N)).hom]
    {FX L : Type} [Field FX]
    [Algebra Ω FX] (hFX : TauCeti.IsFunctionField Ω FX) (ηX : SAV.spec Ω FX ⟶ X.baseChange Ω)
    [Field L] [Algebra Ω L] [Algebra FX L] [IsScalarTower Ω FX L] [Algebra.IsIntegral FX L]
    (hL : TauCeti.IsFunctionField Ω L)
    (ηL : SAV.spec Ω L ⟶ (baseChangeOver K Ω).obj (cover 𝒥 z N))
    (hηL : ηL ≫ (baseChangeOver K Ω).map (toCurve 𝒥 z N ≫ (curveSelfIso (X := X)).hom) =
      SAV.specMap (IsScalarTower.toAlgHom Ω FX L) ≫ ηX) (R : TauCeti.Place Ω L) :
    centreAbel 𝒥 z hFX ηX (R.restrict Ω FX) =
      N • jacCoord 𝒥 z (toBase (placeCentre hL ηL R)) := by
  rw [centreAbel, ← placeCentre_restrict hL hFX ηX R, ← hηL, placeCentre_comp,
    toBase_comp_map]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact abelValue_toCurve 𝒥 z N _

/-- **The Jacobian coordinates of the centres kill principal divisors**: for a function field `L`
over `Ω` with a point `η_L : Spec L → (C_N)_Ω`, the values `β(R)` of the Jacobian coordinate at the
centres of the places of `L` sum to `0` over every principal divisor. The `L`-point `η_L` of the
Jacobian specializes to `β(R)` at `R` (`AbelKummer.specializesAt_placeCentre`), so this is
`AbelKummer.abelSum_principal_of_specializesAt`. -/
theorem abelSum_jacCoord_principal {N : ℕ}
    [IsProper ((baseChangeOver K Ω).obj (cover 𝒥 z N)).hom] {L : Type} [Field L] [Algebra Ω L]
    (hL : TauCeti.IsFunctionField Ω L)
    (ηL : SAV.spec Ω L ⟶ (baseChangeOver K Ω).obj (cover 𝒥 z N)) (w : Lˣ) :
    AbelKummer.abelSum (fun R ↦ jacCoord 𝒥 z (toBase (placeCentre hL ηL R)))
      (TauCeti.Divisor.principal hL w) = 0 := by
  let A := ofTC (𝒥.J.baseChange Ω)
  let a : (baseChangeOver K Ω).obj (cover 𝒥 z N) ⟶ A.sch :=
    (baseChangeOver K Ω).map (toJac 𝒥 z N ≫ (jacSelfIso 𝒥).hom)
  have he := AbelKummer.abelSum_principal_of_specializesAt hL A (Additive.ofMul (ηL ≫ a))
    (fun R ↦ Additive.ofMul (placeCentre hL ηL R ≫ a))
    (fun R ↦ AbelKummer.specializesAt_placeCentre hL ηL A a R) (ratFunc_points_constant A) w
  let e := (baseChangeAbVarPointEquiv (E := Ω) (L := Ω) 𝒥.J).symm.toAddMonoidHom
  have h := map_abelSum e (fun R ↦ Additive.ofMul (placeCentre hL ηL R ≫ a))
    (TauCeti.Divisor.principal hL w)
  simp only [e, AddEquiv.coe_toAddMonoidHom, a, baseChangeAbVarPointEquiv_symm_jacCoord] at h
  rw [← h, he, map_zero]

end SectionConjecture.SplitLocal

namespace SectionConjecture.LocalCover.CoverQuotient

open CategoryTheory.Limits TauCeti.AlgebraicGeometry

variable {K : Type} [Field K] {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem} {z : X.Point K}
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] {N : ℕ}
  {H : AddSubgroup (Torsion 𝒥 Ω N)} (q : CoverQuotient 𝒥 z Ω N H)

/-- **The function field of `(C_N)_Ω` is Galois over that of `(C_N / H)_Ω`, with group `H`
acting by the translations.** Let `η_C : Spec F_C → (C_N)_Ω` be the generic point over `η_D`
(`exists_genericPoint_comp_eq`). Then `[F_C : F_X] ≤ #J[N](Ω)` (`finrank_le_card_torsion`) and
`[F_D : F_X] = #(J[N](Ω)/H)`, so `[F_C : F_D] ≤ #H`; the translations by `H` give `#H` distinct
`F_D`-automorphisms of `F_C`. Hence `F_C / F_D` is Galois and every automorphism is a
translation. -/
theorem exists_galois_translateT [CharZero K] (hN : 0 < N) {FX FD : Type} [Field FX]
    [Field FD] [Algebra Ω FX] [Algebra Ω FD] [Algebra FX FD] [IsScalarTower Ω FX FD]
    (ηX : SAV.spec Ω FX ⟶ X.baseChange Ω) [Flat ηX.left] [Mono ηX.left]
    (ηD : SAV.spec Ω FD ⟶ q.curve.baseChange Ω) [Flat ηD.left] [Mono ηD.left]
    (h : ηD ≫ (baseChangeOver K Ω).map (q.toCurve ≫ (curveSelfIso (X := X)).hom) =
      SAV.specMap (IsScalarTower.toAlgHom Ω FX FD) ≫ ηX) :
    ∃ (FC : Type) (_ : Field FC) (_ : Algebra Ω FC) (_ : Algebra FD FC)
      (_ : IsScalarTower Ω FD FC) (ηC : SAV.spec Ω FC ⟶ (baseChangeOver K Ω).obj (cover 𝒥 z N)),
      ηC ≫ (baseChangeOver K Ω).map q.π = SAV.specMap (IsScalarTower.toAlgHom Ω FD FC) ≫ ηD ∧
        FiniteDimensional FX FD ∧ FiniteDimensional FD FC ∧ IsGalois FD FC ∧
          ∀ g : FC ≃ₐ[FD] FC, ∃ t ∈ H, SAV.specMap ((g : FC →ₐ[FD] FC).restrictScalars Ω) ≫ ηC =
            ηC ≫ translateT 𝒥 z t := by
  obtain ⟨_, _, _⟩ := q.isFinite_etale_surjective hN (q.map_torsionGalois_le hN)
  have hπ := isPullback_baseChangeOver_map Ω q.π
  have : IsFinite ((baseChangeOver K Ω).map q.π).left := MorphismProperty.of_isPullback hπ ‹_›
  have : Etale ((baseChangeOver K Ω).map q.π).left := MorphismProperty.of_isPullback hπ ‹_›
  have : Surjective ((baseChangeOver K Ω).map q.π).left :=
    MorphismProperty.of_isPullback hπ ‹_›
  have : IsIntegral ((baseChangeOver K Ω).obj (cover 𝒥 z N)).left :=
    isIntegral_cover_baseChange 𝒥 z Ω hN
  obtain ⟨FC, _, _, _, _, ηC, _, _, hC⟩ :=
    exists_genericPoint_comp_eq ηD ((baseChangeOver K Ω).map q.π)
  let : Algebra FX FC := ((algebraMap FD FC).comp (algebraMap FX FD)).toAlgebra
  have : IsScalarTower FX FD FC := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Ω FX FC := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply Ω FD FC, IsScalarTower.algebraMap_apply Ω FX FD]
    rfl
  have hCX : ηC ≫ (baseChangeOver K Ω).map
      (LocalCover.toCurve 𝒥 z N ≫ (curveSelfIso (X := X)).hom) =
        SAV.specMap (IsScalarTower.toAlgHom Ω FX FC) ≫ ηX := by
    rw [← q.π_toCurve_assoc, Functor.map_comp, reassoc_of% hC, h, ← Category.assoc,
      ← SAV.specMap_comp]
    exact congrArg (SAV.specMap · ≫ ηX) (AlgHom.ext fun _ ↦ rfl)
  -- `F_C` is finite over `F_X`.
  obtain ⟨C, ⟨e⟩⟩ := exists_smoothProjCurve 𝒥 z hN
  let e' := (baseChangeOver K Ω).mapIso e
  have : IsFinite (LocalCover.toCurve 𝒥 z N).left := isFinite_toCurve 𝒥 z hN
  have : IsFinite ((baseChangeOver K Ω).map (LocalCover.toCurve 𝒥 z N)).left :=
    MorphismProperty.of_isPullback (isPullback_baseChangeOver_map Ω _) ‹_›
  have : IsIso ((baseChangeOver K Ω).map (curveSelfIso (X := X)).hom).left :=
    inferInstanceAs (IsIso ((Over.forget _).map ((baseChangeOver K Ω).mapIso curveSelfIso).hom))
  have : IsIso e'.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e'.hom))
  have : IsIso e'.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e'.inv))
  have : IsFinite ((baseChangeOver K Ω).map
      (LocalCover.toCurve 𝒥 z N ≫ (curveSelfIso (X := X)).hom)).left := by
    rw [Functor.map_comp, Over.comp_left]
    infer_instance
  let r : (C.baseChangeCurve Ω).toOver ⟶ (X.baseChangeCurve Ω).toOver :=
    e'.hom ≫ (baseChangeOver K Ω).map (LocalCover.toCurve 𝒥 z N ≫ (curveSelfIso (X := X)).hom)
  have : IsFinite r.left := inferInstanceAs (IsFinite (e'.hom.left ≫ _))
  have : Flat (ηC ≫ e'.inv).left := inferInstanceAs (Flat (ηC.left ≫ e'.inv.left))
  have : Mono (ηC ≫ e'.inv).left := inferInstanceAs (Mono (ηC.left ≫ e'.inv.left))
  have hpb := Standard.isPullback_generic_of_isFinite (X.baseChangeCurve Ω)
    (C.baseChangeCurve Ω) ηX ⟨‹_›, ‹_›⟩ (ηC ≫ e'.inv) ⟨‹_›, ‹_›⟩ r
    (by rw [Category.assoc, Iso.inv_hom_id_assoc, hCX])
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap FX FC))) :=
    MorphismProperty.of_isPullback hpb ‹_›
  have : FiniteDimensional FX FC :=
    RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp this)
  have : FiniteDimensional FX FD := Module.Finite.left FX FD FC
  have : FiniteDimensional FD FC := Module.Finite.right FX FD FC
  -- `[F_C : F_D] ≤ #H`.
  have hCX' := finrank_le_card_torsion 𝒥 z hN ηX ηC hCX
  obtain ⟨τ, hτ⟩ := q.exists_addMonoidHom_algEquiv hN ηX ηD h
  obtain ⟨FC', _, _, _, _, _, hC', σ', hσ'⟩ := q.exists_functionField_cover hN ηX ηD h
  obtain ⟨-, hgal, ⟨eD⟩⟩ := isGalois_of_finrank_le_card hC' σ' hσ' τ hτ
  have : Finite (Torsion 𝒥 Ω N) :=
    Nat.finite_of_card_ne_zero (Module.finrank_pos.trans_le hCX').ne'
  have hD : Module.finrank FX FD = Nat.card (Torsion 𝒥 Ω N ⧸ H) := by
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr eD.toEquiv]
    rfl
  have hle : Module.finrank FD FC ≤ Nat.card H := by
    have h₁ := Module.finrank_mul_finrank FX FD FC
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H, ← hD, ← h₁] at hCX'
    exact Nat.le_of_mul_le_mul_left hCX' Module.finrank_pos
  -- `H` acts faithfully on `F_C` over `F_D`.
  have hlift (t : H) : ∃ g : FC →ₐ[FD] FC,
      SAV.specMap (g.restrictScalars Ω) ≫ ηC = ηC ≫ translateT 𝒥 z (t : Torsion 𝒥 Ω N) := by
    have := isIso_translateT_left 𝒥 z (t : Torsion 𝒥 Ω N)
    have : Flat (ηC ≫ translateT 𝒥 z (t : Torsion 𝒥 Ω N)).left :=
      inferInstanceAs (Flat (ηC.left ≫ (translateT 𝒥 z (t : Torsion 𝒥 Ω N)).left))
    have : Mono (ηC ≫ translateT 𝒥 z (t : Torsion 𝒥 Ω N)).left :=
      inferInstanceAs (Mono (ηC.left ≫ (translateT 𝒥 z (t : Torsion 𝒥 Ω N)).left))
    exact exists_algHom_specMap_comp ηC _ _ ηD hC (by rw [Category.assoc, q.invariant _ t.2])
  choose σ hσ using hlift
  let σe (t : H) : FC ≃ₐ[FD] FC := AlgEquiv.ofBijective (σ t) (σ t).bijective
  have hσe : Function.Injective σe := fun s t hst ↦ by
    refine Subtype.ext (translateT_injective 𝒥 z N ?_)
    refine ext_of_comp_eq ηC ((baseChangeOver K Ω).map
      (LocalCover.toCurve 𝒥 z N ≫ (curveSelfIso (X := X)).hom)).left ?_ ?_
    · rw [← Over.comp_left, ← Over.comp_left, Functor.map_comp, translateT_toCurve_assoc,
        translateT_toCurve_assoc]
    · have : σ s = σ t := AlgHom.ext fun a ↦ DFunLike.congr_fun hst a
      rw [← hσ, ← hσ, this]
  have hcard : Nat.card H ≤ Nat.card (FC ≃ₐ[FD] FC) := Nat.card_le_card_of_injective σe hσe
  have hcard' : Nat.card (FC ≃ₐ[FD] FC) ≤ Module.finrank FD FC := by
    rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  have hgalC : IsGalois FD FC := IsGalois.of_card_aut_eq_finrank FD FC (by omega)
  have hbij : Function.Bijective σe := hσe.bijective_of_nat_card_le (by omega)
  refine ⟨FC, inferInstance, inferInstance, inferInstance, inferInstance, ηC, hC, inferInstance,
    inferInstance, hgalC, fun g ↦ ?_⟩
  obtain ⟨t, rfl⟩ := hbij.2 g
  exact ⟨t, t.2, hσ t⟩

end SectionConjecture.LocalCover.CoverQuotient
