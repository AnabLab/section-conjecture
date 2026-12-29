import SectionConjecture.PartI.CoverQuotientGalois
import SectionConjecture.PartI.QuotientInvariance
import SectionConjecture.Standard.AbelJacobiTheorem

/-!
# The function field of a quotient of a local cover over an algebraically closed field

A step of `CoverTower.exists_isFractionRing_zQuotient_centre` (`LevelCoverZQuotient.lean`; draft
§4, splitlocal.tex l.21–33 and l.52–60). Let `q : C_N → C_N / H` be a quotient of the local cover
by a group `H ⊆ J[N](Ω)` of translations, `Ω` algebraically closed, and `j : Ω' → Ω` an embedding
of an algebraically closed field `Ω'`. Over `Ω'`, the function field of `(C_N / H)_{Ω'}` is the
field of invariants in that of `(C_N)_{Ω'}` of the translations by `j⁻¹(H)`.

* `LocalCover.exists_algHom_specMap_comp_of_isDominant`: a dominant field-valued point of an
  irreducible scheme factors through its generic point;
* `LocalCover.torsionAlgHom j N : J[N](Ω₁) → J[N](Ω₂)` along `j : Ω₁ → Ω₂`, and
  `LocalCover.translateT_left_baseChangeProj`: the translation by `j(t)` lies over the translation
  by `t`;
* `LocalCover.CoverQuotient.translateT_comp_baseChangeMap_eq_self_iff`: the translation by
  `t ∈ J[N](Ω')` fixes `π_{Ω'}` exactly when `j(t) ∈ H`;
* `LocalCover.CoverQuotient.exists_mem_range_iff`: the function field of `(C_N / H)_{Ω'}` is the
  field of invariants of the translations by `j⁻¹(H)` in that of `(C_N)_{Ω'}`, which is Galois
  over the function field of `X_{Ω'}` with group `J[N](Ω')`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace SectionConjecture.LocalCover

/-! ### Field-valued points through the generic point -/

section Generic

variable {Ω : Type} [Field Ω]

/-- **A dominant field-valued point factors through the generic point.** Let `ξ : Spec F → Y` be
a flat monomorphism from a field into an irreducible scheme over `Ω` (its generic point, with
function field `F`), and `h : Spec L → Y` dominant. Then `h = ξ ∘ Spec β` for an `Ω`-algebra map
`β : F → L`: `h` maps to the generic point, so it factors through `Spec 𝒪_{Y,η} ≅ Spec F`. -/
theorem exists_algHom_specMap_comp_of_isDominant {F L : Type} [Field F] [Field L] [Algebra Ω F]
    [Algebra Ω L] {Y : Over (Spec (.of Ω))} [IrreducibleSpace Y.left] (ξ : SAV.spec Ω F ⟶ Y)
    [Flat ξ.left] [Mono ξ.left] (h : SAV.spec Ω L ⟶ Y) [IsDominant h.left] :
    ∃ β : F →ₐ[Ω] L, SAV.specMap β ≫ ξ = h := by
  obtain ⟨i, hi⟩ := ξ.left.exists_iso_generic_of_flat_mono
  have : IrreducibleSpace (SAV.spec Ω L).left := inferInstanceAs (IrreducibleSpace (Spec (.of L)))
  let x := genericPoint (Spec (.of L))
  let q := (Spec (.of L)).fromSpecStalk x
  have : Surjective q := ⟨Function.surjective_to_subsingleton _⟩
  have : IsIso q := Flat.isIso_of_surjective_of_mono _
  have lift (y : Y.left) (hy : h.left x = y) :
      ∃ a : Spec (.of L) ⟶ Spec (Y.left.presheaf.stalk y), a ≫ Y.left.fromSpecStalk y = h.left := by
    subst y
    exact ⟨inv q ≫ Spec.map (h.left.stalkMap x), by
      rw [Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk]
      exact IsIso.inv_hom_id_assoc q h.left⟩
  obtain ⟨a, ha⟩ := lift _ h.left.apply_genericPoint
  obtain ⟨g, hg⟩ := Spec.map_surjective (a ≫ i.inv)
  have hh : h.left = Spec.map g ≫ ξ.left := by
    rw [hg, ← hi, Category.assoc, Iso.inv_hom_id_assoc, ha]
  have hc : CommRingCat.ofHom (algebraMap Ω F) ≫ g = CommRingCat.ofHom (algebraMap Ω L) := by
    apply Spec.map_injective
    have h₁ : h.left ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap Ω L)) := Over.w h
    have h₂ : ξ.left ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap Ω F)) := Over.w ξ
    rw [Spec.map_comp, ← h₁, ← h₂, hh, Category.assoc]
  refine ⟨{ g.hom with commutes' := fun c ↦ congrArg (fun φ ↦ φ.hom c) hc }, ?_⟩
  apply Over.OverMorphism.ext
  rw [Over.comp_left, hh]
  rfl

end Generic

/-! ### Translations along an embedding of fields -/

section Translations

variable {K : Type} [Field K] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
  {k : Type} [Field k] [Algebra K k]
  {Ω₁ Ω₂ : Type} [Field Ω₁] [Algebra k Ω₁] [Algebra K Ω₁] [IsScalarTower K k Ω₁]
  [Field Ω₂] [Algebra k Ω₂] [Algebra K Ω₂] [IsScalarTower K k Ω₂]

/-- `j : Ω₁ → Ω₂` acts on `pointMorph t` through its action on `t`, as `specMap_comp_pointMorph`
for automorphisms. -/
theorem specMap_comp_pointMorph_of_algHom (j : Ω₁ →ₐ[k] Ω₂) (t : (ofTC 𝒥.J).Point Ω₁) :
    SAV.specMap j ≫ pointMorph 𝒥 k t =
      pointMorph 𝒥 k ((ofTC 𝒥.J).map (j.restrictScalars K) t) := by
  let adj := Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (algebraMap K k)))
  apply (adj.homEquiv (SAV.spec k Ω₂) 𝒥.J.toOver).symm.injective
  change (adj.homEquiv (SAV.spec k Ω₂) 𝒥.J.toOver).symm
      (SAV.specMap j ≫ (adj.homEquiv (SAV.spec k Ω₁) 𝒥.J.toOver)
        (specTower ≫ ptHom 𝒥 t)) =
    (adj.homEquiv (SAV.spec k Ω₂) 𝒥.J.toOver).symm
      ((adj.homEquiv (SAV.spec k Ω₂) 𝒥.J.toOver)
        (specTower ≫ ptHom 𝒥 ((ofTC 𝒥.J).map (j.restrictScalars K) t)))
  rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have h : (Over.map (Spec.map (CommRingCat.ofHom (algebraMap K k)))).map
      (SAV.specMap j) ≫ specTower =
        specTower ≫ SAV.specMap (j.restrictScalars K) := by
    apply Over.OverMorphism.ext
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    simp
    rfl
  rw [← Category.assoc, h, Category.assoc]
  rfl

variable (k) in
/-- **`J[N](Ω₁) → J[N](Ω₂)` along `j : Ω₁ → Ω₂`.** -/
def torsionAlgHom (j : Ω₁ →ₐ[k] Ω₂) (N : ℕ) : Torsion 𝒥 Ω₁ N →+ Torsion 𝒥 Ω₂ N :=
  AddMonoidHom.codRestrict (((ofTC 𝒥.J).map (j.restrictScalars K)).comp
    (Torsion 𝒥 Ω₁ N).subtype) (Torsion 𝒥 Ω₂ N) fun t ↦ AddSubgroup.torsionBy.nsmul_iff.mpr (by
      rw [AddMonoidHom.comp_apply, ← map_nsmul, AddSubgroup.coe_subtype, Torsion.nsmul t, map_zero])

/-- `torsionAlgHom j N t` is the image of `t` under `J(Ω₁) → J(Ω₂)`. -/
@[simp]
theorem coe_torsionAlgHom (j : Ω₁ →ₐ[k] Ω₂) {N : ℕ} (t : Torsion 𝒥 Ω₁ N) :
    (torsionAlgHom 𝒥 k j N t : (ofTC 𝒥.J).Point Ω₂) =
      (ofTC 𝒥.J).map (j.restrictScalars K) (t : (ofTC 𝒥.J).Point Ω₁) :=
  rfl

/-- **The translation by `j(t)` lies over the translation by `t`**: the projection
`(C_N)_{Ω₂} → (C_N)_{Ω₁}` along `j : Ω₁ → Ω₂` carries the translation by `j(t)` to that by `t`.
Both are `(x, u) ↦ (x, u + t)` on the `J`-coordinate (`specMap_comp_pointMorph_of_algHom`). -/
theorem translateT_left_baseChangeProj (z : X.Point k) (j : Ω₁ →ₐ[k] Ω₂) {N : ℕ}
    (t : Torsion 𝒥 Ω₁ N) :
    (translateT 𝒥 z (torsionAlgHom 𝒥 k j N t)).left ≫
        SmoothProjCurve.baseChangeProj (cover 𝒥 z N) j =
      SmoothProjCurve.baseChangeProj (cover 𝒥 z N) j ≫ (translateT 𝒥 z t).left := by
  let P : coverΩ 𝒥 z Ω₂ N ⟶ coverΩ 𝒥 z Ω₁ N :=
    Over.homMk (SmoothProjCurve.baseChangeProj (cover 𝒥 z N) j) (by
      change SmoothProjCurve.baseChangeProj (cover 𝒥 z N) j ≫
          ((baseChangeOver k Ω₁).obj (cover 𝒥 z N)).hom ≫
            Spec.map (CommRingCat.ofHom (algebraMap k Ω₁)) =
        ((baseChangeOver k Ω₂).obj (cover 𝒥 z N)).hom ≫
          Spec.map (CommRingCat.ofHom (algebraMap k Ω₂))
      rw [baseChangeProj_hom_assoc, spec_algHom_comp])
  have hP₁ : P ≫ fstΩ 𝒥 z Ω₁ N = fstΩ 𝒥 z Ω₂ N :=
    Over.OverMorphism.ext (baseChangeProj_bcFst (cover 𝒥 z N) j)
  have hP₂ : P ≫ sndΩ 𝒥 z Ω₁ N = sndΩ 𝒥 z Ω₂ N ≫ SAV.specMap j := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left]
    exact baseChangeProj_hom (cover 𝒥 z N) j
  have key : (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k Ω₂)))).map
      (translateT 𝒥 z (torsionAlgHom 𝒥 k j N t)) ≫ P =
        P ≫ (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k Ω₁)))).map
          (translateT 𝒥 z t) := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · have e : (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k Ω₂)))).map
          (translateT 𝒥 z (torsionAlgHom 𝒥 k j N t)) ≫ P ≫ fstΩ 𝒥 z Ω₁ N =
            P ≫ (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k Ω₁)))).map
              (translateT 𝒥 z t) ≫ fstΩ 𝒥 z Ω₁ N := by
        rw [hP₁, map_translateΩ_fstΩ, map_translateΩ_fstΩ, comp_translateBy]
        refine hom_ext 𝒥 z ?_ ?_
        · rw [translateBy_toCurve, translateBy_toCurve, hP₁]
        · rw [translateBy_toJac, translateBy_toJac, hP₁, ← Category.assoc P, hP₂, Category.assoc,
            specMap_comp_pointMorph_of_algHom]
          rfl
      exact congrArg Over.Hom.left e
    · have e : (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k Ω₂)))).map
          (translateT 𝒥 z (torsionAlgHom 𝒥 k j N t)) ≫ P ≫ sndΩ 𝒥 z Ω₁ N =
            P ≫ (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k Ω₁)))).map
              (translateT 𝒥 z t) ≫ sndΩ 𝒥 z Ω₁ N := by
        rw [hP₂, map_translateΩ_sndΩ_assoc, map_translateΩ_sndΩ, hP₂]
      exact congrArg Over.Hom.left e
  exact congrArg Over.Hom.left key

/-! ### Translations fixing the quotient map over a subfield -/

namespace CoverQuotient

variable {𝒥} {z : X.Point k} {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {N : ℕ} {H : AddSubgroup (Torsion 𝒥 Ω N)} (q : CoverQuotient 𝒥 z Ω N H)

/-- **The translation by `t ∈ J[N](Ω')` fixes `π_{Ω'}` exactly when `j(t) ∈ H`**, for an
embedding `j : Ω' → Ω` over `k`. The projections `(C_N)_Ω → (C_N)_{Ω'}` and
`(C_N / H)_Ω → (C_N / H)_{Ω'}` intertwine `π_Ω` with `π_{Ω'}` and the translation by `j(t)` with
that by `t` (`translateT_left_baseChangeProj`). A morphism over `Ω` into `(C_N / H)_Ω` is
determined by its composite with the projection, and the projection out of `(C_N)_Ω` is an
epimorphism (`epi_baseChangeProj`); so the condition descends and ascends, and over `Ω` it is
`j(t) ∈ H` (`translateT_comp_eq_self_iff`). -/
theorem translateT_comp_baseChangeMap_eq_self_iff [CharZero k] [IsAlgClosed Ω] (hN : 0 < N)
    {Ω' : Type} [Field Ω'] [Algebra k Ω'] [Algebra K Ω'] [IsScalarTower K k Ω']
    (j : Ω' →ₐ[k] Ω) (t : Torsion 𝒥 Ω' N) :
    translateT 𝒥 z t ≫ (baseChangeOver k Ω').map q.π = (baseChangeOver k Ω').map q.π ↔
      torsionAlgHom 𝒥 k j N t ∈ H := by
  rw [← q.translateT_comp_eq_self_iff hN]
  have hT := translateT_left_baseChangeProj 𝒥 z j t
  have hnat := SmoothProjCurve.baseChangeProj_naturality q.π j
  constructor
  · intro h
    have h' := congrArg Over.Hom.left h
    rw [Over.comp_left] at h'
    apply Over.OverMorphism.ext
    apply bc_ext
    · rw [Over.comp_left, Category.assoc, ← baseChangeProj_bcFst q.curve.toOver j,
        ← reassoc_of% hnat, reassoc_of% hT, reassoc_of% h', reassoc_of% hnat,
        baseChangeProj_bcFst]
    · rw [Over.comp_left, Category.assoc, Over.w, Over.w]
  · intro h
    have h' := congrArg Over.Hom.left h
    rw [Over.comp_left] at h'
    apply Over.OverMorphism.ext
    rw [Over.comp_left, ← cancel_epi (SmoothProjCurve.baseChangeProj (cover 𝒥 z N) j),
      ← reassoc_of% hT, hnat, reassoc_of% h']

end CoverQuotient

end Translations

/-! ### The function field of the quotient -/

section FunctionField

variable {K : Type} [Field K] {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem} {z : X.Point K}
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] {N : ℕ} {H : AddSubgroup (Torsion 𝒥 Ω N)}

/-- **The function field of `(C_N / H)_{Ω'}` is the field of invariants of `j⁻¹(H)`** (draft §4,
splitlocal.tex l.21–33; D. Mumford, *Abelian varieties*, §7, Theorem 1, for the quotient of a
curve by a finite group). Let `η_C`, `η_D` be generic points of `(C_N)_{Ω'}` and
`(C_N / H)_{Ω'}`, with function fields `F_C`, `F_D`, for `Ω'` algebraically closed with an
embedding `j : Ω' → Ω`. Then `π_{Ω'}` gives `β : F_D → F_C` (`F_C` finite over `F_D`), and the
translations give `F_C`-automorphisms `T t` (`t ∈ J[N](Ω')`) with `η_C ∘ Spec (T t) = [t] ∘ η_C`,
and `β(F_D)` is the field of invariants of the `T t` with `j(t) ∈ H`.

The `T t` are automorphisms over the function field `F_X` of `X_{Ω'}`
(`exists_algHom_specMap_comp`), distinct for distinct `t` (`translateT_injective`), while
`[F_C : F_X] ≤ #J[N](Ω')` (`finrank_le_card_torsion`); so `F_C / F_X` is Galois with group
`J[N](Ω')`. The subfield `β(F_D) ⊇ F_X` is the fixed field of the `T t` fixing it, and `T t`
fixes it exactly when the translation by `t` fixes `π_{Ω'}` (`ext_of_comp_eq`), that is, when
`j(t) ∈ H` (`CoverQuotient.translateT_comp_baseChangeMap_eq_self_iff`). -/
theorem CoverQuotient.exists_mem_range_iff (q : CoverQuotient 𝒥 z Ω N H) [CharZero K]
    (hN : 0 < N) {Ω' : Type} [Field Ω'] [IsAlgClosed Ω'] [Algebra K Ω'] (j : Ω' →ₐ[K] Ω)
    {FC FD : Type} [Field FC] [Field FD] [Algebra Ω' FC] [Algebra Ω' FD]
    (ηC : SAV.spec Ω' FC ⟶ (baseChangeOver K Ω').obj (cover 𝒥 z N)) [Flat ηC.left]
    [Mono ηC.left] (ηD : SAV.spec Ω' FD ⟶ q.curve.baseChange Ω') [Flat ηD.left]
    [Mono ηD.left] :
    ∃ (β : FD →ₐ[Ω'] FC) (T : Torsion 𝒥 Ω' N → (FC ≃ₐ[Ω'] FC)),
      ηC ≫ (baseChangeOver K Ω').map q.π = SAV.specMap β ≫ ηD ∧
      (∀ t, SAV.specMap (T t).toAlgHom ≫ ηC = ηC ≫ translateT 𝒥 z t) ∧
      β.toRingHom.Finite ∧
      ∀ x, x ∈ Set.range β ↔ ∀ t, torsionAlgHom 𝒥 K j N t ∈ H → T t x = x := by
  classical
  have : IsIntegral ((baseChangeOver K Ω').obj (cover 𝒥 z N)).left :=
    isIntegral_cover_baseChange 𝒥 z Ω' hN
  have : GeometricallyIntegral (q.curve.baseChange Ω').hom :=
    (q.curve.baseChangeCurve Ω').geometricallyIntegral
  have : IsIntegral (q.curve.baseChange Ω').left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (q.curve.baseChange Ω').hom
  have : IsProper (q.curve.baseChange Ω').hom := (q.curve.baseChangeCurve Ω').proper
  have : GeometricallyIntegral (X.baseChange Ω').hom :=
    (X.baseChangeCurve Ω').geometricallyIntegral
  have : IsIntegral (X.baseChange Ω').left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (X.baseChange Ω').hom
  have : Nonempty (SAV.spec Ω' FC).left := inferInstanceAs (Nonempty (Spec (.of FC)))
  obtain ⟨_, _, _⟩ := q.isFinite_etale_surjective hN (q.map_torsionGalois_le hN)
  have : Etale ((baseChangeOver K Ω').map q.π).left :=
    MorphismProperty.of_isPullback (isPullback_baseChangeOver_map Ω' q.π) ‹_›
  -- `π_{Ω'}` on the generic points.
  have : Flat (ηC ≫ (baseChangeOver K Ω').map q.π).left :=
    inferInstanceAs (Flat (ηC.left ≫ ((baseChangeOver K Ω').map q.π).left))
  have : IsDominant (ηC ≫ (baseChangeOver K Ω').map q.π).left :=
    (ηC ≫ (baseChangeOver K Ω').map q.π).left.isDominant_of_flat
  obtain ⟨β, hβ⟩ :=
    exists_algHom_specMap_comp_of_isDominant ηD (ηC ≫ (baseChangeOver K Ω').map q.π)
  -- The function field `F_X` of `X_{Ω'}`.
  obtain ⟨FX, _, _, ηX, hXf, hXm⟩ := (X.baseChangeCurve Ω').exists_genericPoint
  have := hXf
  have := hXm
  set πX := (baseChangeOver K Ω').map (LocalCover.toCurve 𝒥 z N ≫ (curveSelfIso (X := X)).hom)
    with hπX
  set πD := (baseChangeOver K Ω').map (q.toCurve ≫ (curveSelfIso (X := X)).hom) with hπD
  have hπ : (baseChangeOver K Ω').map q.π ≫ πD = πX := by
    rw [hπD, hπX, ← Functor.map_comp, q.π_toCurve_assoc]
  have : Etale (LocalCover.toCurve 𝒥 z N).left := etale_toCurve 𝒥 z hN
  have : Etale ((baseChangeOver K Ω').map (LocalCover.toCurve 𝒥 z N)).left :=
    MorphismProperty.of_isPullback (isPullback_baseChangeOver_map Ω' _) ‹_›
  have : IsIso ((baseChangeOver K Ω').map (curveSelfIso (X := X)).hom).left :=
    inferInstanceAs (IsIso ((Over.forget _).map ((baseChangeOver K Ω').mapIso curveSelfIso).hom))
  have : Flat (ηC ≫ πX).left := by
    rw [hπX, Functor.map_comp, Over.comp_left, Over.comp_left]
    infer_instance
  have : IsDominant (ηC ≫ πX).left := (ηC ≫ πX).left.isDominant_of_flat
  obtain ⟨γC, hγC⟩ := exists_algHom_specMap_comp_of_isDominant ηX (ηC ≫ πX)
  have hCD : SAV.specMap β ≫ ηD ≫ πD = ηC ≫ πX := by
    rw [reassoc_of% hβ, hπ]
  have : IsDominant ((SAV.specMap β).left ≫ (ηD ≫ πD).left) := by
    rw [← Over.comp_left, hCD]
    infer_instance
  have : IsDominant (ηD ≫ πD).left := IsDominant.of_comp (SAV.specMap β).left _
  obtain ⟨γD, hγD⟩ := exists_algHom_specMap_comp_of_isDominant ηX (ηD ≫ πD)
  have hγ : β.comp γD = γC := algHom_eq_of_specMap_comp_eq ηX (by
    rw [SAV.specMap_comp, Category.assoc, hγD, hCD, hγC])
  let : Algebra FX FC := γC.toRingHom.toAlgebra
  let : Algebra FX FD := γD.toRingHom.toAlgebra
  let : Algebra FD FC := β.toRingHom.toAlgebra
  have : IsScalarTower Ω' FX FC := IsScalarTower.of_algebraMap_eq fun c ↦ (γC.commutes c).symm
  have : IsScalarTower FX FD FC :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (DFunLike.congr_fun hγ c).symm
  have hCX : ηC ≫ πX = SAV.specMap (IsScalarTower.toAlgHom Ω' FX FC) ≫ ηX := hγC.symm
  -- `F_C` is finite over `F_X`.
  obtain ⟨C, ⟨e⟩⟩ := exists_smoothProjCurve 𝒥 z hN
  let e' := (baseChangeOver K Ω').mapIso e
  have : IsFinite (LocalCover.toCurve 𝒥 z N).left := isFinite_toCurve 𝒥 z hN
  have : IsFinite ((baseChangeOver K Ω').map (LocalCover.toCurve 𝒥 z N)).left :=
    MorphismProperty.of_isPullback (isPullback_baseChangeOver_map Ω' _) ‹_›
  have : IsIso e'.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e'.hom))
  have : IsIso e'.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e'.inv))
  have : IsFinite πX.left := by
    rw [hπX, Functor.map_comp, Over.comp_left]
    infer_instance
  let r : (C.baseChangeCurve Ω').toOver ⟶ (X.baseChangeCurve Ω').toOver := e'.hom ≫ πX
  have : IsFinite r.left := inferInstanceAs (IsFinite (e'.hom.left ≫ πX.left))
  have : Flat (ηC ≫ e'.inv).left := inferInstanceAs (Flat (ηC.left ≫ e'.inv.left))
  have : Mono (ηC ≫ e'.inv).left := inferInstanceAs (Mono (ηC.left ≫ e'.inv.left))
  have hpb := Standard.isPullback_generic_of_isFinite (X.baseChangeCurve Ω')
    (C.baseChangeCurve Ω') ηX ⟨‹_›, ‹_›⟩ (ηC ≫ e'.inv) ⟨‹_›, ‹_›⟩ r
    (by rw [Category.assoc, Iso.inv_hom_id_assoc, hCX])
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap FX FC))) :=
    MorphismProperty.of_isPullback hpb ‹_›
  have : FiniteDimensional FX FC :=
    RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp this)
  -- The translations act on `F_C` over `F_X`.
  have hlift (t : Torsion 𝒥 Ω' N) : ∃ g : FC →ₐ[FX] FC,
      SAV.specMap (g.restrictScalars Ω') ≫ ηC = ηC ≫ translateT 𝒥 z t := by
    have := isIso_translateT_left 𝒥 z t
    have : Flat (ηC ≫ translateT 𝒥 z t).left :=
      inferInstanceAs (Flat (ηC.left ≫ (translateT 𝒥 z t).left))
    have : Mono (ηC ≫ translateT 𝒥 z t).left :=
      inferInstanceAs (Mono (ηC.left ≫ (translateT 𝒥 z t).left))
    exact exists_algHom_specMap_comp ηC _ πX ηX hCX (by
      rw [Category.assoc, hπX, Functor.map_comp, translateT_toCurve_assoc])
  choose g hg using hlift
  have hinj {a b : FC →ₐ[FX] FC} (e : SAV.specMap (a.restrictScalars Ω') ≫ ηC =
      SAV.specMap (b.restrictScalars Ω') ≫ ηC) : a = b :=
    AlgHom.restrictScalars_injective Ω' (algHom_eq_of_specMap_comp_eq ηC e)
  have hcomp (a b : FC →ₐ[FX] FC) : SAV.specMap ((a.comp b).restrictScalars Ω') =
      SAV.specMap (a.restrictScalars Ω') ≫ SAV.specMap (b.restrictScalars Ω') := by
    rw [← SAV.specMap_comp]
    exact congrArg SAV.specMap (AlgHom.ext fun _ ↦ rfl)
  have hid : SAV.specMap ((AlgHom.id FX FC).restrictScalars Ω') ≫ ηC = ηC := by
    change SAV.specMap (AlgHom.id Ω' FC) ≫ ηC = ηC
    rw [SAV.specMap_id, Category.id_comp]
  have hadd (s t : Torsion 𝒥 Ω' N) : g (s + t) = (g s).comp (g t) := hinj (by
    rw [hg, hcomp, Category.assoc, hg, ← Category.assoc, hg, Category.assoc, translateT_add])
  have hzero : g 0 = AlgHom.id FX FC := hinj (by rw [hg, translateT_zero, Category.comp_id, hid])
  let T' (t : Torsion 𝒥 Ω' N) : FC ≃ₐ[FX] FC :=
    AlgEquiv.ofAlgHom (g t) (g (-t)) (by rw [← hadd, add_neg_cancel, hzero])
      (by rw [← hadd, neg_add_cancel, hzero])
  have hT (t : Torsion 𝒥 Ω' N) :
      SAV.specMap ((T' t).restrictScalars Ω').toAlgHom ≫ ηC = ηC ≫ translateT 𝒥 z t := hg t
  have hT'inj : Function.Injective T' := by
    intro s t hst
    apply translateT_injective 𝒥 z N
    have hst' : ((T' s).restrictScalars Ω').toAlgHom = ((T' t).restrictScalars Ω').toAlgHom := by
      rw [hst]
    refine ext_of_comp_eq ηC πX.left ?_ (by rw [← hT, ← hT, hst'])
    rw [← Over.comp_left, ← Over.comp_left, hπX, Functor.map_comp, translateT_toCurve_assoc,
      translateT_toCurve_assoc]
  -- `F_C / F_X` is Galois with group `J[N](Ω')`.
  have : Finite (Torsion 𝒥 Ω' N) := Nat.finite_of_card_ne_zero (by
    rw [card_torsion 𝒥 Ω' hN]
    exact pow_ne_zero _ hN.ne')
  have hle := finrank_le_card_torsion 𝒥 z hN ηX ηC hCX
  have hcard : Nat.card (Torsion 𝒥 Ω' N) ≤ Nat.card (FC ≃ₐ[FX] FC) :=
    Nat.card_le_card_of_injective T' hT'inj
  have hGal : Nat.card (FC ≃ₐ[FX] FC) ≤ Module.finrank FX FC := by
    rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  have heq : Nat.card (FC ≃ₐ[FX] FC) = Module.finrank FX FC :=
    le_antisymm hGal (hle.trans hcard)
  have : IsGalois FX FC := IsGalois.of_card_aut_eq_finrank FX FC heq
  have hT'surj : Function.Surjective T' :=
    (hT'inj.bijective_of_nat_card_le (heq.trans_le hle)).2
  refine ⟨β, fun t ↦ (T' t).restrictScalars Ω', hβ.symm, hT, Module.Finite.right FX FD FC,
    fun x ↦ ⟨?_, fun hx ↦ ?_⟩⟩
  · rintro ⟨y, rfl⟩ t ht
    have hinv := (q.translateT_comp_baseChangeMap_eq_self_iff hN j t).mpr ht
    have e : SAV.specMap (((T' t).restrictScalars Ω').toAlgHom.comp β) ≫ ηD =
        SAV.specMap β ≫ ηD := by
      rw [SAV.specMap_comp, Category.assoc, hβ, ← Category.assoc, hT, Category.assoc, hinv]
    exact DFunLike.congr_fun (algHom_eq_of_specMap_comp_eq ηD e) y
  -- `β(F_D)` is the fixed field of the translations fixing it.
  let D : IntermediateField FX FC :=
    { β.fieldRange with
      algebraMap_mem' := fun c ↦ AlgHom.mem_fieldRange.mpr ⟨γD c, DFunLike.congr_fun hγ c⟩ }
  have hD : x ∈ IntermediateField.fixedField (IntermediateField.fixingSubgroup D) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    obtain ⟨t, rfl⟩ := hT'surj σ
    have hfix : ((T' t).restrictScalars Ω').toAlgHom.comp β = β := AlgHom.ext fun y ↦
      (mem_fixingSubgroup_iff _).mp hσ (β y) (AlgHom.mem_fieldRange.mpr ⟨y, rfl⟩)
    have h₁ : ηC ≫ translateT 𝒥 z t ≫ (baseChangeOver K Ω').map q.π =
        ηC ≫ (baseChangeOver K Ω').map q.π := by
      rw [← Category.assoc, ← hT, Category.assoc, ← hβ, ← Category.assoc, ← SAV.specMap_comp,
        hfix]
    have h₂ : translateT 𝒥 z t ≫ (baseChangeOver K Ω').map q.π =
        (baseChangeOver K Ω').map q.π :=
      ext_of_comp_eq ηC (q.curve.baseChange Ω').hom ((Over.w _).trans (Over.w _).symm) h₁
    exact hx t ((q.translateT_comp_baseChangeMap_eq_self_iff hN j t).mp h₂)
  rw [IsGalois.fixedField_fixingSubgroup] at hD
  exact AlgHom.mem_fieldRange.mp hD

end FunctionField

end SectionConjecture.LocalCover
