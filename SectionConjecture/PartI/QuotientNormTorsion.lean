import SectionConjecture.PartI.LocalCoverQuotient
import SectionConjecture.Foundations.AbVarProduct
import SectionConjecture.Foundations.AbelJacobiBaseChange
import SectionConjecture.Foundations.JacobianPullback
import SectionConjecture.Foundations.JacobianPushforward
import OAI.NumberTheory.ShaAV.Pow.Points

/-!
# The norm along a quotient of a local cover is onto torsion

Steps of `CoverTower.exists_zQuotientHom_eq_of_torsion` (`KummerGraphNorm.lean`; draft §5,
splitglobal.tex l.174–183; splitlocal.tex l.52–60). Let `π : C_N → C_N / H` be the quotient of a
local cover by a group `H ⊆ J[N](Ω)` of translations (`CoverQuotient`), and `C` a curve over `k`
with an isomorphism `C ≅ C_N` over `k`.

* `AbelianVariety.pointHom_id_pow`: the point map of `𝟙 ^ d` is multiplication by `d`;
* `LocalCover.translateAutOfIso isoC`: the translations of `(C_N)_Ω` by `J[N](Ω)`, moved to
  `C_Ω`, as automorphisms; `LocalCover.translateGroupOfIso isoC H`, the image of `H`, is finite
  for `N > 0` (`finite_translateGroupOfIso`), as `J[N](Ω)` is (`SAV.PowAPI.finite`);
* `LocalCover.CoverQuotient.isQuotient_comp_π`: over `Ω`, `C → C_N / H` is the quotient by
  `translateGroupOfIso` (`IsQuotient`), by the universal property `descΩ` of `C_N / H`;
* `LocalCover.CoverQuotient.exists_pointHom_pushforward_eq`: the Jacobian norm `π_*` along
  `C → C_N / H` is onto the torsion of `J_{C_N/H}(L)`, for an algebraically closed `L` with
  `L → Ω` over `k`: `π_* π^* = [|G|]` (`pullbackAt_comp_pushforwardAt`), `[|G|]` is onto `J(Ω)`
  (`SAV.PowAPI.surj`), and torsion points over `Ω` come from `L` (`SAV.PowAPI.desc`);
* `SmoothProjCurve.AbelJacobiSystem.exists_pointHom_pushforward_toBaseChange_map_eq`: for a curve
  `Y/K` and `φ : Y_k ≅ C`, torsion points of `J_C(L)` come from `J_Y(F)` along `ι_K : F → L`, for
  `F` algebraically closed (`SAV.PowAPI.desc`), `J_Y(L) = J_{Y_k}(L)` and the norm along `φ`, which
  is invertible.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.AbelianVariety
open scoped CategoryTheory.MonObj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace SectionConjecture

open SmoothProjCurve SmoothProjCurve.AbelJacobiSystem

/-! ### Point maps -/

namespace AbelianVariety

variable {K : Type} [Field K]

/-- The point map of `𝟙 ^ d`, the `d`-th power of the identity in the group of homomorphisms
(the pointwise group law), is multiplication by `d`. -/
theorem pointHom_id_pow {A : AbelianVariety K} (d : ℕ) (R : Type) [CommRing R] [Algebra K R]
    (P : (ofTC A).Point R) : pointHom (𝟙 A ^ d) R P = d • P := by
  have h (Q : SAV.spec K R ⟶ A.toOver) : Q ≫ Hom.toOverHom (𝟙 A ^ d) = Q ^ d := by
    rw [toOverHom_pow, Hom.toOverHom_id, MonObj.comp_pow, Category.comp_id]
  exact (congrArg Additive.ofMul (h (Additive.toMul P))).trans (ofMul_pow d _)

/-- `A_L(L) ≃ A(L)` carries the point map of `g_L` to that of `g`: the case `M = L` of
`baseChangePointEquiv_pointHom_baseChange` (`CoordEndo.lean`, not imported here), for points of
`A_L` written as points of `ofTC (A.baseChange L)`. -/
private theorem baseChangePointEquiv_pointHom_baseChange_self {A B : AbelianVariety K}
    (g : A ⟶ B) (L : Type) [Field L] [Algebra K L] (x : (ofTC (A.baseChange L)).Point L) :
    AV.baseChangePointEquiv (k := L) (ofTC B) L (pointHom (Hom.baseChange g L) L x) =
      pointHom g L (AV.baseChangePointEquiv (k := L) (ofTC A) L x) := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  refine (AV.baseChangePointEquiv_left (k := L) (ofTC B) L _).trans ?_
  change ((Additive.toMul x).left ≫ (Hom.toOverHom (Hom.baseChange g L)).left) ≫ _ =
    (Additive.toMul (AV.baseChangePointEquiv (k := L) (ofTC A) L x)).left ≫
      (Hom.toOverHom g).left
  rw [AV.baseChangePointEquiv_left (k := L) (ofTC A) L x]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  exact toOverHom_baseChange_fst (L := L) g

end AbelianVariety

/-! ### The translations of `C_Ω` and the quotient map -/

namespace LocalCover

variable {k : Type} [Field k] {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k}
  {Ω : Type} [Field Ω] [Algebra k Ω] {N : ℕ} {C : SmoothProjCurve k}

variable (𝒥 z) in
/-- The translation by `t ∈ J[N](Ω)` as an automorphism of `(C_N)_Ω`, with inverse the
translation by `-t`. -/
def translateTIso (t : Torsion 𝒥 Ω N) :
    (baseChangeOver k Ω).obj (cover 𝒥 z N) ≅ (baseChangeOver k Ω).obj (cover 𝒥 z N) where
  hom := translateT 𝒥 z t
  inv := translateT 𝒥 z (-t)
  hom_inv_id := by rw [translateT_add, add_neg_cancel, translateT_zero]
  inv_hom_id := by rw [translateT_add, neg_add_cancel, translateT_zero]

/-- **The translations of `C_Ω`**: the translation by `t ∈ J[N](Ω)` of `(C_N)_Ω`, moved to `C_Ω`
along an isomorphism `C ≅ C_N` over `k`. -/
def translateAutOfIso (isoC : C.toOver ≅ cover 𝒥 z N) :
    Multiplicative (Torsion 𝒥 Ω N) →* Aut (C.baseChange Ω) where
  toFun t := (baseChangeOver k Ω).mapIso isoC ≪≫ translateTIso 𝒥 z t.toAdd ≪≫
    ((baseChangeOver k Ω).mapIso isoC).symm
  map_one' := Iso.ext (by
    change (baseChangeOver k Ω).map isoC.hom ≫ translateT 𝒥 z 0 ≫
      (baseChangeOver k Ω).map isoC.inv = 𝟙 _
    rw [translateT_zero, Category.id_comp, Iso.map_hom_inv_id])
  map_mul' s t := Iso.ext (by
    change (baseChangeOver k Ω).map isoC.hom ≫ translateT 𝒥 z (s.toAdd + t.toAdd) ≫
        (baseChangeOver k Ω).map isoC.inv =
      ((baseChangeOver k Ω).map isoC.hom ≫ translateT 𝒥 z t.toAdd ≫
        (baseChangeOver k Ω).map isoC.inv) ≫
      (baseChangeOver k Ω).map isoC.hom ≫ translateT 𝒥 z s.toAdd ≫
        (baseChangeOver k Ω).map isoC.inv
    rw [Category.assoc, Category.assoc, Iso.map_inv_hom_id_assoc, translateT_add_assoc,
      add_comm])

/-- `translateAutOfIso isoC t` is `φ_Ω⁻¹ ∘ τ_t ∘ φ_Ω`, for `φ = isoC` and the translation
`τ_t` of `(C_N)_Ω`. -/
@[simp]
theorem translateAutOfIso_hom (isoC : C.toOver ≅ cover 𝒥 z N)
    (t : Multiplicative (Torsion 𝒥 Ω N)) :
    (translateAutOfIso isoC t).hom =
      (baseChangeOver k Ω).map isoC.hom ≫ translateT 𝒥 z t.toAdd ≫
        (baseChangeOver k Ω).map isoC.inv :=
  rfl

/-- **The group of the translations by `H`** on `C_Ω` (`translateAutOfIso`). -/
def translateGroupOfIso (isoC : C.toOver ≅ cover 𝒥 z N) (H : AddSubgroup (Torsion 𝒥 Ω N)) :
    Subgroup (Aut (C.baseChange Ω)) :=
  (AddSubgroup.toSubgroup H).map (translateAutOfIso isoC)

/-- The translation by an element of `H` lies in `translateGroupOfIso isoC H`. -/
theorem translateAutOfIso_mem_translateGroupOfIso (isoC : C.toOver ≅ cover 𝒥 z N)
    {H : AddSubgroup (Torsion 𝒥 Ω N)} {t : Torsion 𝒥 Ω N} (ht : t ∈ H) :
    translateAutOfIso isoC (Multiplicative.ofAdd t) ∈ translateGroupOfIso isoC H :=
  ⟨Multiplicative.ofAdd t, ht, rfl⟩

/-- `translateGroupOfIso` is finite for `N > 0`, since `J[N](Ω)` is (`SAV.PowAPI.finite`). -/
theorem finite_translateGroupOfIso [CharZero k] (hN : 0 < N) (isoC : C.toOver ≅ cover 𝒥 z N)
    (H : AddSubgroup (Torsion 𝒥 Ω N)) : Finite (translateGroupOfIso isoC H) := by
  have : Finite (Torsion 𝒥 Ω N) := by
    have := (SAV.PowAPI.finite (ofTC 𝒥.J) Ω hN).to_subtype
    exact Finite.of_injective
      (fun t : Torsion 𝒥 Ω N ↦
        (⟨t.1, Torsion.nsmul t⟩ : {x : (ofTC 𝒥.J).Point Ω | N • x = 0}))
      fun s t h ↦ Subtype.ext (congrArg Subtype.val h)
  refine Finite.of_surjective (α := H)
    (fun t ↦ ⟨translateAutOfIso isoC (Multiplicative.ofAdd t.1),
      translateAutOfIso_mem_translateGroupOfIso isoC t.2⟩) ?_
  rintro ⟨τ, t, ht, rfl⟩
  exact ⟨⟨t.toAdd, ht⟩, rfl⟩

/-- **`C → C_N / H` is the quotient by the translations by `H` over `Ω`**: they act over
`C_N / H` (`CoverQuotient.invariant`), and invariant morphisms to abelian varieties factor through
it, by the universal property `descΩ` of `C_N / H`. -/
theorem CoverQuotient.isQuotient_comp_π {H : AddSubgroup (Torsion 𝒥 Ω N)}
    (q : CoverQuotient 𝒥 z Ω N H) (isoC : C.toOver ≅ cover 𝒥 z N) :
    IsQuotient (baseChangeMap (isoC.hom ≫ q.π) Ω) (translateGroupOfIso isoC H) := by
  have hπ : baseChangeMap (isoC.hom ≫ q.π) Ω =
      (baseChangeOver k Ω).map isoC.hom ≫ (baseChangeOver k Ω).map q.π :=
    Functor.map_comp _ _ _
  refine ⟨?_, fun A f hf ↦ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    change (translateAutOfIso isoC t).hom ≫ baseChangeMap (isoC.hom ≫ q.π) Ω =
      baseChangeMap (isoC.hom ≫ q.π) Ω
    rw [translateAutOfIso_hom, hπ, Category.assoc, Category.assoc, Iso.map_inv_hom_id_assoc,
      q.invariant (Multiplicative.toAdd t) ht]
  · have hF : ∀ t ∈ H, translateT 𝒥 z t ≫ (baseChangeOver k Ω).map isoC.inv ≫ f =
        (baseChangeOver k Ω).map isoC.inv ≫ f := by
      intro t ht
      have h := hf _ (translateAutOfIso_mem_translateGroupOfIso isoC ht)
      rw [translateAutOfIso_hom] at h
      conv_rhs => rw [← h]
      simp only [Category.assoc, Iso.map_inv_hom_id_assoc]
      rfl
    refine ⟨q.liftΩ _ hF, ?_,
      fun g (hg : baseChangeMap (isoC.hom ≫ q.π) Ω ≫ g = f) ↦ q.homΩ_ext ?_⟩
    · change baseChangeMap (isoC.hom ≫ q.π) Ω ≫ q.liftΩ _ hF = f
      rw [hπ, Category.assoc, CoverQuotient.π_liftΩ, Iso.map_hom_inv_id_assoc]
    · rw [CoverQuotient.π_liftΩ, ← hg, hπ, Category.assoc, Iso.map_inv_hom_id_assoc]

/-- **The norm along `C → C_N / H` is onto torsion** (draft §5, splitglobal.tex l.174–183;
splitlocal.tex l.52–60): for an algebraically closed `L` with `j : L → Ω` over `k`, every torsion
point `x` of `J_{C_N/H}(L)` is `π_* w` for a torsion point `w` of `J_C(L)`. Over `Ω`, write
`j(x) = |G| x'` (`SAV.PowAPI.surj`), for the group `G` of `translateGroupOfIso`; then
`π_* π^* x' = j(x)` (`pullbackAt_comp_pushforwardAt`), and `π^* x'` is torsion, so it comes from
`L` (`SAV.PowAPI.desc`). -/
theorem CoverQuotient.exists_pointHom_pushforward_eq [CharZero k] [IsAlgClosed Ω] (hN : 0 < N)
    {H : AddSubgroup (Torsion 𝒥 Ω N)} (q : CoverQuotient 𝒥 z Ω N H)
    (𝒥Z : q.curve.AbelJacobiSystem) (isoC : C.toOver ≅ cover 𝒥 z N) (𝒥C : C.AbelJacobiSystem)
    {L : Type} [Field L] [Algebra k L] [IsAlgClosed L] (j : L →ₐ[k] Ω) {M : ℕ} (hM : 0 < M)
    (x : (ofTC 𝒥Z.J).Point L) (hx : M • x = 0) :
    ∃ M' : ℕ, 0 < M' ∧ ∃ w : (ofTC 𝒥C.J).Point L, M' • w = 0 ∧
      AbelianVariety.pointHom (𝒥C.pushforward 𝒥Z (isoC.hom ≫ q.π)) L w = x := by
  classical
  obtain ⟨d, hd, P, hPQ⟩ : ∃ d : ℕ, 0 < d ∧ ∃ P : 𝒥Z.J.baseChange Ω ⟶ 𝒥C.J.baseChange Ω,
      P ≫ Hom.baseChange (𝒥C.pushforward 𝒥Z (isoC.hom ≫ q.π)) Ω = 𝟙 _ ^ d := by
    have := finite_translateGroupOfIso hN isoC H
    let : Fintype (translateGroupOfIso isoC H) := Fintype.ofFinite _
    let y₀ : C.Point Ω := pointΩ Ω (LocalCover.basePoint 𝒥 z N ≫ isoC.inv)
    refine ⟨Fintype.card (translateGroupOfIso isoC H), Fintype.card_pos,
      𝒥Z.pullbackAt 𝒥C (baseChangeMap (isoC.hom ≫ q.π) Ω) (translateGroupOfIso isoC H) y₀, ?_⟩
    rw [baseChange_pushforward 𝒥C 𝒥Z _ Ω y₀]
    exact pullbackAt_comp_pushforwardAt 𝒥Z 𝒥C (q.isQuotient_comp_π isoC) y₀
  -- `π_* π^* = [d]` on points over `Ω`.
  have hPQ' (y : (ofTC (𝒥Z.J.baseChange Ω)).Point Ω) :
      AbelianVariety.pointHom (Hom.baseChange (𝒥C.pushforward 𝒥Z (isoC.hom ≫ q.π)) Ω) Ω
        (AbelianVariety.pointHom P Ω y) = d • y := by
    rw [← AddMonoidHom.comp_apply, ← AbelianVariety.pointHom_comp, hPQ]
    exact AbelianVariety.pointHom_id_pow d Ω y
  obtain ⟨x', hx'⟩ := SAV.PowAPI.surj (ofTC 𝒥Z.J) Ω hd ((ofTC 𝒥Z.J).map j x)
  replace hx' : d • x' = (ofTC 𝒥Z.J).map j x := hx'
  let eZ := AV.baseChangePointEquiv (k := Ω) (ofTC 𝒥Z.J) Ω
  let eC := AV.baseChangePointEquiv (k := Ω) (ofTC 𝒥C.J) Ω
  have hx'M : (M * d) • eZ.symm x' = 0 := by
    rw [← map_nsmul, mul_nsmul', hx', ← map_nsmul, hx, map_zero, map_zero]
  obtain ⟨w', hw', hw'M⟩ : ∃ w' : (ofTC 𝒥C.J).Point Ω,
      AbelianVariety.pointHom (𝒥C.pushforward 𝒥Z (isoC.hom ≫ q.π)) Ω w' =
        (ofTC 𝒥Z.J).map j x ∧ (M * d) • w' = 0 := by
    refine ⟨eC (AbelianVariety.pointHom P Ω (eZ.symm x')), ?_, ?_⟩
    · refine (AbelianVariety.baseChangePointEquiv_pointHom_baseChange_self
        (𝒥C.pushforward 𝒥Z (isoC.hom ≫ q.π)) Ω
        (AbelianVariety.pointHom P Ω (eZ.symm x'))).symm.trans ?_
      refine (congrArg eZ (hPQ' (eZ.symm x'))).trans ?_
      exact (map_nsmul eZ d (eZ.symm x')).trans
        ((congrArg (d • ·) (eZ.apply_symm_apply x')).trans hx')
    · refine (map_nsmul eC _ _).symm.trans ?_
      refine (congrArg eC (map_nsmul (AbelianVariety.pointHom P Ω) _ _).symm).trans ?_
      refine (congrArg (fun y ↦ eC (AbelianVariety.pointHom P Ω y)) hx'M).trans ?_
      exact (congrArg eC (map_zero (AbelianVariety.pointHom P Ω))).trans (map_zero eC)
  obtain ⟨w, hw, hjw⟩ := SAV.PowAPI.desc (ofTC 𝒥C.J) (Nat.mul_pos hM hd) j w' hw'M
  refine ⟨M * d, Nat.mul_pos hM hd, w, hw, (ofTC 𝒥Z.J).map_injective j ?_⟩
  rw [← AbelianVariety.pointHom_map, hjw, hw']

end LocalCover

/-! ### Torsion points of `J_C` from `J_Y` -/

namespace SmoothProjCurve.AbelJacobiSystem

/-- **Torsion points of `J_C(L)` come from `J_Y(F)`** (draft §5, splitglobal.tex l.174–183): for
a curve `Y/K`, an isomorphism `φ : Y_k ≅ C` over `k` and `ι_K : F → L` over `K` with `F`
algebraically closed, every torsion point of `J_C(L)` is the image of a point of `J_Y(F)` under
`J_Y(F) → J_Y(L) = J_{Y_k}(L)` followed by the norm along `φ`. Torsion points over `L` come from
`F` (`SAV.PowAPI.desc`), and the norm along `φ` is inverted by the norm along `φ⁻¹`. -/
theorem exists_pointHom_pushforward_toBaseChange_map_eq {K k : Type} [Field K] [CharZero K]
    [Field k] [CharZero k] [Algebra K k] {Y : SmoothProjCurve K} (𝒥Y : Y.AbelJacobiSystem)
    {C : SmoothProjCurve k} (𝒥C : C.AbelJacobiSystem)
    (φ : (Y.baseChangeCurve k).toOver ≅ C.toOver) {F L : Type} [Field F] [Algebra K F]
    [IsAlgClosed F] [Field L] [Algebra K L] [Algebra k L] [IsScalarTower K k L]
    (ιK : F →ₐ[K] L) {N : ℕ} (hN : 0 < N) (w : (ofTC 𝒥C.J).Point L) (hw : N • w = 0) :
    ∃ u : (ofTC 𝒥Y.J).Point F,
      AbelianVariety.pointHom ((𝒥Y.baseChange k).pushforward 𝒥C φ.hom) L
        (AV.toBaseChange (k := k) (ofTC 𝒥Y.J) ((ofTC 𝒥Y.J).map ιK u)) = w := by
  let e := AV.baseChangePointEquiv (k := k) (ofTC 𝒥Y.J) L
  let v := AbelianVariety.pointHom (𝒥C.pushforward (𝒥Y.baseChange k) φ.inv) L w
  have hv0 : N • v = 0 :=
    (map_nsmul (AbelianVariety.pointHom (𝒥C.pushforward (𝒥Y.baseChange k) φ.inv) L) N w).symm.trans
      (by rw [hw, map_zero])
  have hv : N • e v = 0 := (map_nsmul e N v).symm.trans ((congrArg e hv0).trans (map_zero e))
  obtain ⟨u, -, hu⟩ := SAV.PowAPI.desc (ofTC 𝒥Y.J) hN ιK (e v) hv
  refine ⟨u, ?_⟩
  have h1 : AV.toBaseChange (k := k) (ofTC 𝒥Y.J) ((ofTC 𝒥Y.J).map ιK u) = v := by
    rw [hu]
    exact e.injective (AV.baseChangePointEquiv_toBaseChange (ofTC 𝒥Y.J) (e v))
  refine (congrArg (AbelianVariety.pointHom ((𝒥Y.baseChange k).pushforward 𝒥C φ.hom) L) h1).trans ?_
  change AbelianVariety.pointHom ((𝒥Y.baseChange k).pushforward 𝒥C φ.hom) L
    (AbelianVariety.pointHom (𝒥C.pushforward (𝒥Y.baseChange k) φ.inv) L w) = w
  rw [← AddMonoidHom.comp_apply, ← AbelianVariety.pointHom_comp, ← pushforward_comp, φ.inv_hom_id,
    pushforward_id, AbelianVariety.pointHom_id, AddMonoidHom.id_apply]

end SmoothProjCurve.AbelJacobiSystem

end SectionConjecture
