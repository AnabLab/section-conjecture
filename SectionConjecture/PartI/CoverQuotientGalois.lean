import SectionConjecture.PartI.RowCoverPullback
import SectionConjecture.Standard.CurveCoverGenericFibre
import SectionConjecture.Standard.GenericCoverDegree
import SectionConjecture.Standard.TateRank

/-!
# The function field of a quotient of a local cover is Galois

Let `char K = 0`, `Ω` algebraically closed, `N > 0`, and `π : C_N → C_N / H` a quotient of the
local cover by a group `H ⊆ J[N](Ω)` of translations (`CoverQuotient`, `splitlocal.tex`
l.21–75). This file proves the pieces of `CoverQuotient.isGalois_functionField`
(`SplitKummer.lean`; `splitlocal.tex` l.98–113): the function field `F_D` of `(C_N / H)_Ω` is
Galois over the function field `F_X` of `X_Ω`, with group `J[N](Ω)/H`.

* `isGalois_of_finrank_le_card`: a Galois criterion by counting degrees and automorphisms;
* `LocalCover.finrank_le_card_torsion`: the function field `F_C` of `(C_N)_Ω` has degree at most
  `#J[N](Ω)` over `F_X`, since the geometric points of `C_N` over a point of `X` differ by
  translations by `J[N]`;
* `LocalCover.CoverQuotient.exists_addMonoidHom_algEquiv`: the translations act on `F_D` over
  `F_X`, with kernel `H`;
* `LocalCover.CoverQuotient.exists_functionField_cover`: `F_C ⊇ F_D` is finite over `F_X`, of
  degree at most `#J[N](Ω)`, and the translations by `H` give distinct `F_D`-algebra
  endomorphisms of `F_C`.

Together: `[F_D : F_X] ≤ #J[N](Ω) / #H ≤ #Aut(F_D / F_X) ≤ [F_D : F_X]`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace SectionConjecture

/-- **A Galois criterion by counting.** Let `F_X ⊆ F_D ⊆ F_C` be fields with `F_C / F_X` finite,
and `H` a subgroup of an abelian group `G` with `[F_C : F_X] ≤ #G`. Let `σ` be an injective map
from `H` to the `F_D`-algebra endomorphisms of `F_C`, and `τ : G → Aut(F_D / F_X)` a homomorphism
with kernel `H`. Then `F_D / F_X` is Galois with group `G / H`: as `#H ≤ [F_C : F_D]`,
`[F_D : F_X] = [F_C : F_X] / [F_C : F_D] ≤ #G / #H = #(G / H)`, while `τ` embeds `G / H` in
`Aut(F_D / F_X)`, which has at most `[F_D : F_X]` elements. -/
theorem isGalois_of_finrank_le_card {FX FD FC G : Type} [Field FX] [Field FD] [Field FC]
    [Algebra FX FD] [Algebra FD FC] [Algebra FX FC] [IsScalarTower FX FD FC]
    [FiniteDimensional FX FC] [AddCommGroup G] {H : AddSubgroup G}
    (hC : Module.finrank FX FC ≤ Nat.card G) (σ : H → (FC →ₐ[FD] FC))
    (hσ : Function.Injective σ) (τ : G →+ Additive (FD ≃ₐ[FX] FD))
    (hτ : ∀ t, τ t = 0 ↔ t ∈ H) :
    FiniteDimensional FX FD ∧ IsGalois FX FD ∧
      Nonempty ((FD ≃ₐ[FX] FD) ≃* Multiplicative (G ⧸ H)) := by
  have : FiniteDimensional FX FD := Module.Finite.left FX FD FC
  have : FiniteDimensional FD FC := Module.Finite.right FX FD FC
  have : Finite G := Nat.finite_of_card_ne_zero (Module.finrank_pos.trans_le hC).ne'
  have hH : Nat.card H ≤ Module.finrank FD FC := by
    have := Nat.card_le_card_of_injective σ hσ
    rw [Nat.card_eq_fintype_card (α := FC →ₐ[FD] FC)] at this
    exact this.trans AlgHom.card_le
  have hD : Module.finrank FX FD ≤ Nat.card (G ⧸ H) := by
    refine Nat.le_of_mul_le_mul_right ?_ (Module.finrank_pos (R := FD) (M := FC))
    calc Module.finrank FX FD * Module.finrank FD FC = Module.finrank FX FC :=
          Module.finrank_mul_finrank FX FD FC
      _ ≤ Nat.card (G ⧸ H) * Nat.card H :=
          hC.trans (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H).le
      _ ≤ Nat.card (G ⧸ H) * Module.finrank FD FC := Nat.mul_le_mul_left _ hH
  let τ' := QuotientAddGroup.lift H τ fun t ht ↦ (AddMonoidHom.mem_ker).mpr ((hτ t).mpr ht)
  have hτ' : Function.Injective τ' := by
    rw [QuotientAddGroup.injective_lift_iff]
    ext t
    rw [AddMonoidHom.mem_ker]
    exact (hτ t).symm
  have hGal : Nat.card (FD ≃ₐ[FX] FD) ≤ Module.finrank FX FD := by
    rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  have hle : Nat.card (G ⧸ H) ≤ Nat.card (Additive (FD ≃ₐ[FX] FD)) :=
    Nat.card_le_card_of_injective τ' hτ'
  have heq : Nat.card (FD ≃ₐ[FX] FD) = Module.finrank FX FD :=
    le_antisymm hGal (hD.trans hle)
  refine ⟨inferInstance, IsGalois.of_card_aut_eq_finrank FX FD heq, ⟨?_⟩⟩
  have hbij : Function.Bijective τ' :=
    hτ'.bijective_of_nat_card_le ((heq.trans_le hD).trans_eq' rfl)
  exact AddEquiv.toMultiplicativeRight (AddEquiv.ofBijective τ' hbij).symm

namespace LocalCover

/-! ### Generic points -/

section Generic

variable {Ω : Type} [Field Ω]

/-- An `Ω`-algebra map `f : L → M` is determined by `Spec f ≫ η` when `η` is a monomorphism. -/
theorem algHom_eq_of_specMap_comp_eq {L M : Type} [CommRing L] [CommRing M] [Algebra Ω L]
    [Algebra Ω M] {Y : Over (Spec (.of Ω))} {f g : L →ₐ[Ω] M} (η : SAV.spec Ω L ⟶ Y)
    [Mono η.left] (h : SAV.specMap f ≫ η = SAV.specMap g ≫ η) : f = g := by
  have h' : Spec.map (CommRingCat.ofHom f.toRingHom) = Spec.map (CommRingCat.ofHom g.toRingHom) :=
    (cancel_mono η.left).mp congr($(h).left)
  have h'' := congrArg CommRingCat.Hom.hom (Spec.map_injective h')
  exact AlgHom.ext fun x ↦ DFunLike.congr_fun h'' x

/-- **Generic points with the same image differ by an automorphism.** Let `η, η' : Spec L → Y`
be flat monomorphisms into an integral scheme `Y` over `Ω` (the generic point, with its function
field `L`), and `π : Y → Z` with `η ≫ π = Spec(E → L) ≫ x` for a monomorphism `x : Spec E → Z`,
and `η' ≫ π = η ≫ π`. Then `η' = Spec(g) ≫ η` for an `E`-algebra map `g : L → L`: both are
`Spec L ≅ Spec 𝒪_{Y,η}` followed by the generic point (`exists_stalk_spec_map`). This is the
argument of `Standard.card_torsion_le_cover_degree` (`GenericCoverDegree.lean`). -/
theorem exists_algHom_specMap_comp {E L : Type} [Field E] [Field L] [Algebra Ω E]
    [Algebra Ω L] [Algebra E L] [IsScalarTower Ω E L] {Y Z : Over (Spec (.of Ω))}
    [IsIntegral Y.left] (η η' : SAV.spec Ω L ⟶ Y) [Flat η.left] [Mono η.left] [Flat η'.left]
    [Mono η'.left] (π : Y ⟶ Z) (x : SAV.spec Ω E ⟶ Z) [Mono x.left]
    (h : η ≫ π = SAV.specMap (IsScalarTower.toAlgHom Ω E L) ≫ x) (h' : η' ≫ π = η ≫ π) :
    ∃ g : L →ₐ[E] L, SAV.specMap (g.restrictScalars Ω) ≫ η = η' := by
  obtain ⟨u, _, he⟩ := SmoothProjCurve.exists_stalk_spec_map η.left
  obtain ⟨v, _, hf⟩ := SmoothProjCurve.exists_stalk_spec_map η'.left
  obtain ⟨a, ha₀⟩ := Spec.map_surjective (Spec.map v ≫ inv (Spec.map u))
  have ha : Spec.map a ≫ η.left = η'.left := by
    rw [ha₀, ← he, Category.assoc, IsIso.inv_hom_id_assoc, hf]
  have h₁ : η.left ≫ π.left = Spec.map (CommRingCat.ofHom (algebraMap E L)) ≫ x.left :=
    congr($(h).left)
  have h₂ : η'.left ≫ π.left = η.left ≫ π.left := congr($(h').left)
  have hb : CommRingCat.ofHom (algebraMap E L) ≫ a = CommRingCat.ofHom (algebraMap E L) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← cancel_mono x.left, Category.assoc, ← h₁, ← Category.assoc, ha, h₂]
  exact ⟨{ a.hom with commutes' := fun t ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hb) t },
    Over.OverMorphism.ext ha⟩

/-- **The generic point of a finite étale cover.** Let `f : Y → Z` be a finite étale surjection of
schemes over `Ω` with `Y` integral, and `b : Spec E → Z` a flat monomorphism. Then there is a
flat monomorphism `η : Spec L → Y` from a field `L ⊇ E` with `η ≫ f = Spec(E → L) ≫ b`: the
fibre of `f` over `b` is `Spec L` (`Standard.exists_genericPoint_of_finiteEtale`, with `L` in an
algebraic closure of `E`). -/
theorem exists_genericPoint_comp_eq {E : Type} [Field E] [Algebra Ω E]
    {Y Z : Over (Spec (.of Ω))} [IsIntegral Y.left] (b : SAV.spec Ω E ⟶ Z) [Flat b.left]
    [Mono b.left] (f : Y ⟶ Z) [IsFinite f.left] [Etale f.left] [Surjective f.left] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra Ω L) (_ : Algebra E L) (_ : IsScalarTower Ω E L)
      (η : SAV.spec Ω L ⟶ Y), Flat η.left ∧ Mono η.left ∧
        η ≫ f = SAV.specMap (IsScalarTower.toAlgHom Ω E L) ≫ b := by
  let i : E →ₐ[Ω] AlgebraicClosure E := IsScalarTower.toAlgHom Ω E (AlgebraicClosure E)
  let e : E ≃ₐ[Ω] i.fieldRange := AlgEquiv.ofInjectiveField i
  have : IsIso (SAV.specMap (e : E →ₐ[Ω] i.fieldRange)).left :=
    inferInstanceAs (IsIso (Spec.map e.toRingEquiv.toCommRingCatIso.hom))
  have : Flat (SAV.specMap (e : E →ₐ[Ω] i.fieldRange) ≫ b).left :=
    inferInstanceAs (Flat ((SAV.specMap (e : E →ₐ[Ω] i.fieldRange)).left ≫ b.left))
  have : Mono (SAV.specMap (e : E →ₐ[Ω] i.fieldRange) ≫ b).left :=
    inferInstanceAs (Mono ((SAV.specMap (e : E →ₐ[Ω] i.fieldRange)).left ≫ b.left))
  obtain ⟨L, hL, η, hη₁, hη₂, hη⟩ := Standard.exists_genericPoint_of_finiteEtale i.fieldRange
    (SAV.specMap (e : E →ₐ[Ω] i.fieldRange) ≫ b) f
  let : Algebra E L := ((IntermediateField.inclusion hL).toRingHom.comp
    (e : E →ₐ[Ω] i.fieldRange).toRingHom).toAlgebra
  have : IsScalarTower Ω E L := IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext
    (IsScalarTower.algebraMap_apply Ω E (AlgebraicClosure E) c)
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, η, hη₁, hη₂, ?_⟩
  rw [hη, ← Category.assoc, ← SAV.specMap_comp]
  rfl

/-- **Morphisms out of an integral scheme agree if they agree at the generic point**: if
`f, g : Y → W` agree over a separated `s` and `η ≫ f = η ≫ g` for a flat `η : Spec L → Y` from a
field, then `f = g` (`ext_of_isDominant_of_isSeparated`; `η` is dominant). -/
theorem ext_of_comp_eq {L : Type} [Field L] [Algebra Ω L] {Y W : Over (Spec (.of Ω))}
    [IsIntegral Y.left] (η : SAV.spec Ω L ⟶ Y) [Flat η.left] {f g : Y ⟶ W} {S : Scheme}
    (s : W.left ⟶ S) [IsSeparated s] (hs : f.left ≫ s = g.left ≫ s) (h : η ≫ f = η ≫ g) :
    f = g := by
  have : Nonempty (SAV.spec Ω L).left := inferInstanceAs (Nonempty (Spec (.of L)))
  have : IsDominant η.left := η.left.isDominant_of_flat
  exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated s hs η.left congr($(h).left))

end Generic

/-- The base change `W_Ω → V_Ω` of `g : W → V` is a base change of `g`. -/
theorem isPullback_baseChangeOver_map {K : Type} [Field K] (Ω : Type) [Field Ω] [Algebra K Ω]
    {W V : Over (Spec (.of K))} (g : W ⟶ V) :
    IsPullback (pullback.fst W.hom (Spec.map (CommRingCat.ofHom (algebraMap K Ω))))
      ((baseChangeOver K Ω).map g).left g.left
      (pullback.fst V.hom (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))) := by
  refine IsPullback.of_bot (v₂₁ := pullback.snd V.hom _) (v₂₂ := V.hom)
    (h₃₁ := Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ?_ ?_ (IsPullback.of_hasPullback _ _)
  · have h₁ : ((baseChangeOver K Ω).map g).left ≫ pullback.snd V.hom _ = pullback.snd W.hom _ :=
      Over.w ((baseChangeOver K Ω).map g)
    have h₂ : g.left ≫ V.hom = W.hom := Over.w g
    rw [h₁, h₂]
    exact IsPullback.of_hasPullback _ _
  · simp only [Over.pullback_map_left, pullback.lift_fst]

variable {K : Type} [Field K] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)

/-- **`(C_N)_Ω` is integral**, for `char K = 0` and `N > 0`: it is the base change of the curve
`C_N` (`exists_smoothProjCurve`), which is geometrically integral. -/
theorem isIntegral_cover_baseChange [CharZero K] (z : X.Point K) (Ω : Type) [Field Ω]
    [Algebra K Ω] {N : ℕ} (hN : 0 < N) :
    IsIntegral ((baseChangeOver K Ω).obj (cover 𝒥 z N)).left := by
  obtain ⟨C, ⟨e⟩⟩ := exists_smoothProjCurve 𝒥 z hN
  have : GeometricallyIntegral (C.baseChange Ω).hom := (C.baseChangeCurve Ω).geometricallyIntegral
  have : IsIntegral (C.baseChange Ω).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (C.baseChange Ω).hom
  let i := (baseChangeOver K Ω).mapIso e
  have : IsIso i.inv.left := inferInstanceAs (IsIso ((Over.forget _).map i.inv))
  have : Nonempty ((baseChangeOver K Ω).obj (cover 𝒥 z N)).left :=
    ⟨i.hom.left (Classical.arbitrary _)⟩
  exact isIntegral_of_isOpenImmersion i.inv.left

/-- The translations of `(C_N)_Ω` are isomorphisms, with inverse the translation by `-t`. -/
theorem isIso_translateT_left (z : X.Point K) {Ω : Type} [Field Ω] [Algebra K Ω] {N : ℕ}
    (t : Torsion 𝒥 Ω N) : IsIso (translateT 𝒥 z t).left :=
  ⟨(translateT 𝒥 z (-t)).left, by
    rw [← Over.comp_left, translateT_add, add_neg_cancel, translateT_zero, Over.id_left], by
    rw [← Over.comp_left, translateT_add, neg_add_cancel, translateT_zero, Over.id_left]⟩

/-- Distinct elements of `J[N](Ω)` translate `(C_N)_Ω` differently: they move the base point
differently (`translatePoint_injective`). -/
theorem translateT_injective (z : X.Point K) {Ω : Type} [Field Ω] [Algebra K Ω] (N : ℕ) :
    Function.Injective (translateT 𝒥 z : Torsion 𝒥 Ω N → _) := by
  intro s t h
  apply translatePoint_injective (SemiCartesianMonoidalCategory.toUnit _ ≫ basePoint 𝒥 z N)
  rw [translatePoint_eq, translatePoint_eq]
  exact congrArg (fun f ↦ _ ≫ (Over.map _).map f ≫ _) h

/-- `#J[N](L) = N^{2g}` for `L` algebraically closed (`Standard.card_torsion_eq`). -/
theorem card_torsion [CharZero K] (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] {N : ℕ}
    (hN : 0 < N) : Nat.card (Torsion 𝒥 L N) = N ^ (2 * (ofTC 𝒥.J).dimNat) := by
  rw [← Standard.card_torsion_eq (ofTC 𝒥.J) L hN]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ AddSubgroup.torsionBy.nsmul_iff)

/-- **The function field of `(C_N)_Ω` has degree at most `#J[N](Ω)` over that of `X_Ω`.** Let
`η_C : Spec F_C → (C_N)_Ω` be a monomorphism over `η_X : Spec F_X → X_Ω`, with `F_C / F_X` finite.
Each `F_X`-embedding `φ` of `F_C` into an algebraic closure `Ω'` gives a point `P_φ` of `C_N`
over `Ω'`, and these lie over one point of `X`. So they differ by translations by `J[N](Ω')`
(`exists_translatePoint_of_comp_toCurve_eq`), and `φ ↦ P_φ` is injective as `η_C` is a
monomorphism. As `F_C / F_X` is separable, the embeddings number `[F_C : F_X]`, and
`#J[N](Ω') = N^{2g} = #J[N](Ω)` (`card_torsion`). -/
theorem finrank_le_card_torsion [CharZero K] (z : X.Point K) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    [Algebra K Ω] {N : ℕ} (hN : 0 < N) {FX FC : Type} [Field FX] [Field FC] [Algebra Ω FX]
    [Algebra Ω FC] [Algebra FX FC] [IsScalarTower Ω FX FC] [FiniteDimensional FX FC]
    (ηX : SAV.spec Ω FX ⟶ X.baseChange Ω)
    (ηC : SAV.spec Ω FC ⟶ (baseChangeOver K Ω).obj (cover 𝒥 z N)) [Mono ηC.left]
    (h : ηC ≫ (baseChangeOver K Ω).map (toCurve 𝒥 z N ≫ (curveSelfIso (X := X)).hom) =
      SAV.specMap (IsScalarTower.toAlgHom Ω FX FC) ≫ ηX) :
    Module.finrank FX FC ≤ Nat.card (Torsion 𝒥 Ω N) := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : CharZero FX := charZero_of_injective_algebraMap (algebraMap Ω FX).injective
  let Ω' := AlgebraicClosure FC
  let : Algebra K Ω' := ((algebraMap Ω Ω').comp (algebraMap K Ω)).toAlgebra
  have : IsScalarTower K Ω Ω' := IsScalarTower.of_algebraMap_eq' rfl
  let sΩ := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  let tw : SAV.spec K Ω' ⟶ (Over.map sΩ).obj (SAV.spec Ω Ω') :=
    Over.homMk (𝟙 _) (by
      change 𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap Ω Ω')) ≫ sΩ = _
      rw [Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl)
  let P (φ : FC →ₐ[FX] Ω') : SAV.spec K Ω' ⟶ cover 𝒥 z N :=
    tw ≫ (Over.map sΩ).map (SAV.specMap (φ.restrictScalars Ω) ≫ ηC) ≫ fstΩ 𝒥 z Ω N
  have hP (φ : FC →ₐ[FX] Ω') : (P φ ≫ toCurve 𝒥 z N) ≫ (curveSelfIso (X := X)).hom =
      tw ≫ (Over.map sΩ).map (SAV.specMap (IsScalarTower.toAlgHom Ω FX Ω') ≫ ηX) ≫
        projΩ Ω X.toOver := by
    have hφ : (φ.restrictScalars Ω).comp (IsScalarTower.toAlgHom Ω FX FC) =
        IsScalarTower.toAlgHom Ω FX Ω' := AlgHom.ext fun a ↦ φ.commutes a
    simp only [P, Category.assoc]
    rw [fstΩ, ← map_baseChange_projΩ (toCurve 𝒥 z N ≫ (curveSelfIso (X := X)).hom),
      ← Functor.map_comp_assoc, Category.assoc, h, ← Category.assoc (SAV.specMap _),
      ← SAV.specMap_comp, hφ]
  have hP' (φ : FC →ₐ[FX] Ω') :
      P (IsScalarTower.toAlgHom FX FC Ω') ≫ toCurve 𝒥 z N = P φ ≫ toCurve 𝒥 z N := by
    rw [← cancel_mono (curveSelfIso (X := X)).hom, hP, hP]
  have hPinj : Function.Injective P := by
    intro φ ψ e
    have e' := congrArg Over.Hom.left e
    simp only [P, tw, Over.comp_left, Over.homMk_left, Category.id_comp] at e'
    have e'' := hom_ext_projΩ (Over.OverMorphism.ext e')
    exact AlgHom.restrictScalars_injective Ω (algHom_eq_of_specMap_comp_eq ηC e'')
  choose t ht using fun φ ↦ exists_translatePoint_of_comp_toCurve_eq (hP' φ)
  have htinj : Function.Injective t := fun φ ψ e ↦ hPinj (by rw [← ht φ, ← ht ψ, e])
  have : Finite (Torsion 𝒥 Ω' N) := Nat.finite_of_card_ne_zero (by
    rw [card_torsion 𝒥 Ω' hN]
    exact pow_ne_zero _ hN.ne')
  calc Module.finrank FX FC = Field.finSepDegree FX FC :=
        (Field.finSepDegree_eq_finrank_of_isSeparable FX FC).symm
    _ ≤ Nat.card (Torsion 𝒥 Ω' N) := Nat.card_le_card_of_injective t htinj
    _ = Nat.card (Torsion 𝒥 Ω N) := by rw [card_torsion 𝒥 Ω' hN, card_torsion 𝒥 Ω hN]

namespace CoverQuotient

variable {𝒥} {z : X.Point K} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] {N : ℕ}
  {H : AddSubgroup (Torsion 𝒥 Ω N)} (q : CoverQuotient 𝒥 z Ω N H)

/-- **`J[N](Ω)` acts on the function field `F_D` of `(C_N / H)_Ω` over `F_X`, with kernel `H`.**
The translation by `t` of `(C_N / H)_Ω` (`deckHom`) is an automorphism over `X_Ω`, so it moves
the generic point `η_D` to a generic point over `η_X`, which is `η_D ∘ Spec τ_t` for an
`F_X`-automorphism `τ_t` of `F_D` (`exists_algHom_specMap_comp`). Then `τ_t = 1` exactly when
the translation by `t` is the identity of `(C_N / H)_Ω` (`ext_of_comp_eq`), that is, when it
fixes `π_Ω`, i.e. `t ∈ H` (`translateT_comp_eq_self_iff`). -/
theorem exists_addMonoidHom_algEquiv [CharZero K] (hN : 0 < N) {FX FD : Type} [Field FX]
    [Field FD] [Algebra Ω FX] [Algebra Ω FD] [Algebra FX FD] [IsScalarTower Ω FX FD]
    (ηX : SAV.spec Ω FX ⟶ X.baseChange Ω) [Mono ηX.left]
    (ηD : SAV.spec Ω FD ⟶ q.curve.baseChange Ω) [Flat ηD.left] [Mono ηD.left]
    (h : ηD ≫ (baseChangeOver K Ω).map (q.toCurve ≫ (curveSelfIso (X := X)).hom) =
      SAV.specMap (IsScalarTower.toAlgHom Ω FX FD) ≫ ηX) :
    ∃ τ : Torsion 𝒥 Ω N →+ Additive (FD ≃ₐ[FX] FD), ∀ t, τ t = 0 ↔ t ∈ H := by
  have : GeometricallyIntegral (q.curve.baseChange Ω).hom :=
    (q.curve.baseChangeCurve Ω).geometricallyIntegral
  have : IsIntegral (q.curve.baseChange Ω).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (q.curve.baseChange Ω).hom
  have : IsProper (q.curve.baseChange Ω).hom := (q.curve.baseChangeCurve Ω).proper
  have hρ (t : Torsion 𝒥 Ω N) : q.deckHom t ≫ (baseChangeOver K Ω).map
      (q.toCurve ≫ (curveSelfIso (X := X)).hom) =
        (baseChangeOver K Ω).map (q.toCurve ≫ (curveSelfIso (X := X)).hom) :=
    q.homΩ_ext (by
      rw [q.π_deckHom_assoc, ← Functor.map_comp, q.π_toCurve_assoc, Functor.map_comp,
        translateT_toCurve_assoc])
  have hlift (t : Torsion 𝒥 Ω N) : ∃ g : FD →ₐ[FX] FD,
      SAV.specMap (g.restrictScalars Ω) ≫ ηD = ηD ≫ q.deckHom t := by
    have : IsIso (q.deckHom t).left :=
      inferInstanceAs (IsIso ((Over.forget _).map (q.deckIso t).hom))
    have : Flat (ηD ≫ q.deckHom t).left :=
      inferInstanceAs (Flat (ηD.left ≫ (q.deckHom t).left))
    have : Mono (ηD ≫ q.deckHom t).left :=
      inferInstanceAs (Mono (ηD.left ≫ (q.deckHom t).left))
    exact exists_algHom_specMap_comp ηD (ηD ≫ q.deckHom t) _ ηX h (by rw [Category.assoc, hρ])
  choose g hg using hlift
  have hinj {a b : FD →ₐ[FX] FD} (e : SAV.specMap (a.restrictScalars Ω) ≫ ηD =
      SAV.specMap (b.restrictScalars Ω) ≫ ηD) : a = b :=
    AlgHom.restrictScalars_injective Ω (algHom_eq_of_specMap_comp_eq ηD e)
  have hcomp (a b : FD →ₐ[FX] FD) : SAV.specMap ((a.comp b).restrictScalars Ω) =
      SAV.specMap (a.restrictScalars Ω) ≫ SAV.specMap (b.restrictScalars Ω) := by
    rw [← SAV.specMap_comp]
    exact congrArg SAV.specMap (AlgHom.ext fun _ ↦ rfl)
  have hid : SAV.specMap ((AlgHom.id FX FD).restrictScalars Ω) ≫ ηD = ηD := by
    change SAV.specMap (AlgHom.id Ω FD) ≫ ηD = ηD
    rw [SAV.specMap_id, Category.id_comp]
  have hadd (s t : Torsion 𝒥 Ω N) : g (s + t) = (g s).comp (g t) := hinj (by
    rw [hg, hcomp, Category.assoc, hg, ← Category.assoc, hg, Category.assoc, ← q.deckHom_add])
  have hzero : g 0 = AlgHom.id FX FD := hinj (by rw [hg, q.deckHom_zero, Category.comp_id, hid])
  let e (t : Torsion 𝒥 Ω N) : FD ≃ₐ[FX] FD :=
    AlgEquiv.ofAlgHom (g t) (g (-t)) (by rw [← hadd, add_neg_cancel, hzero])
      (by rw [← hadd, neg_add_cancel, hzero])
  have he (t : Torsion 𝒥 Ω N) : e t = 1 ↔ g t = AlgHom.id FX FD :=
    ⟨fun h₁ ↦ AlgHom.ext fun a ↦ DFunLike.congr_fun h₁ a,
      fun h₁ ↦ AlgEquiv.ext fun a ↦ DFunLike.congr_fun h₁ a⟩
  refine ⟨{ toFun := fun t ↦ Additive.ofMul (e t)
            map_zero' := congrArg Additive.ofMul ((he 0).mpr hzero)
            map_add' := fun s t ↦ congrArg Additive.ofMul
              (AlgEquiv.ext fun a ↦ DFunLike.congr_fun (hadd s t) a) }, fun t ↦ ?_⟩
  change Additive.ofMul (e t) = Additive.ofMul 1 ↔ t ∈ H
  rw [Additive.ofMul.apply_eq_iff_eq, he]
  refine ⟨fun h₁ ↦ ?_, fun ht ↦ hinj (by rw [hg, q.deckHom_of_mem ht, Category.comp_id, hid])⟩
  have h₂ : ηD ≫ q.deckHom t = ηD ≫ 𝟙 _ := by rw [← hg, h₁, hid, Category.comp_id]
  have h₃ : q.deckHom t = 𝟙 _ :=
    ext_of_comp_eq ηD (q.curve.baseChange Ω).hom ((Over.w _).trans (Over.w _).symm) h₂
  rw [← q.translateT_comp_eq_self_iff hN, ← q.π_deckHom, h₃, Category.comp_id]

/-- **The function field `F_C` of `(C_N)_Ω` over that `F_D` of `(C_N / H)_Ω`.** There is a field
`F_C ⊇ F_D`, finite over `F_X` of degree at most `#J[N](Ω)`, with an injective map from `H` to
the `F_D`-algebra endomorphisms of `F_C`. As `π_Ω : (C_N)_Ω → (C_N / H)_Ω` is finite étale and
surjective (`isFinite_etale_surjective`), its fibre over `η_D` is the generic point of
`(C_N)_Ω`, with function field `F_C ⊇ F_D` (`exists_genericPoint_comp_eq`). It is finite over
`F_X`, as the generic fibre of the finite `(C_N)_Ω → X_Ω`
(`Standard.isPullback_generic_of_isFinite`), of degree at most `#J[N](Ω)`
(`finrank_le_card_torsion`). For `t ∈ H` the translation by `t` fixes `π_Ω`, so it moves `η_C`
to a generic point over `η_D`, which is `η_C ∘ Spec σ_t` for an `F_D`-algebra map `σ_t` of
`F_C` (`exists_algHom_specMap_comp`); distinct translations give distinct `σ_t`
(`ext_of_comp_eq`, `translateT_injective`). -/
theorem exists_functionField_cover [CharZero K] (hN : 0 < N) {FX FD : Type} [Field FX]
    [Field FD] [Algebra Ω FX] [Algebra Ω FD] [Algebra FX FD] [IsScalarTower Ω FX FD]
    (ηX : SAV.spec Ω FX ⟶ X.baseChange Ω) [Flat ηX.left] [Mono ηX.left]
    (ηD : SAV.spec Ω FD ⟶ q.curve.baseChange Ω) [Flat ηD.left] [Mono ηD.left]
    (h : ηD ≫ (baseChangeOver K Ω).map (q.toCurve ≫ (curveSelfIso (X := X)).hom) =
      SAV.specMap (IsScalarTower.toAlgHom Ω FX FD) ≫ ηX) :
    ∃ (FC : Type) (_ : Field FC) (_ : Algebra FX FC) (_ : Algebra FD FC)
      (_ : IsScalarTower FX FD FC), FiniteDimensional FX FC ∧
        Module.finrank FX FC ≤ Nat.card (Torsion 𝒥 Ω N) ∧
          ∃ σ : H → (FC →ₐ[FD] FC), Function.Injective σ := by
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
  refine ⟨FC, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    finrank_le_card_torsion 𝒥 z hN ηX ηC hCX, ?_⟩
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
  refine ⟨σ, fun s t hst ↦ Subtype.ext (translateT_injective 𝒥 z N ?_)⟩
  refine ext_of_comp_eq ηC ((baseChangeOver K Ω).map
    (LocalCover.toCurve 𝒥 z N ≫ (curveSelfIso (X := X)).hom)).left ?_ (by rw [← hσ, ← hσ, hst])
  rw [← Over.comp_left, ← Over.comp_left, Functor.map_comp, translateT_toCurve_assoc,
    translateT_toCurve_assoc]

end CoverQuotient

end LocalCover

end SectionConjecture
