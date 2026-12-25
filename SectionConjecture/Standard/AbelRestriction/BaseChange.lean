import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.HilbertSchemes.Sections
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FinitePush
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PushBC
import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.ConnectedRank

/-!
# Acyclic line bundles in families

Affine base change for sections of acyclic line bundles gives vector bundles of sections
for the Abel restriction calculation (Milne, *Jacobian Varieties*, Remark 6.10(b)).
-/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli

namespace SectionConjecture.JacobianExistence

noncomputable section

set_option maxHeartbeats 400000

/-- The pullback of a line bundle to every Noetherian affine base has vanishing higher
cohomology. -/
def RelativeAcyclic {X S : Scheme.{0}} (f : X ⟶ S) (L : X.Line) : Prop :=
  ∀ {R : Type} [CommRing R] [IsNoetherianRing R] {Z : Scheme.{0}}
    {i : Z ⟶ X} {g : Z ⟶ Sp R} {u : Sp R ⟶ S},
    IsPullback i g f u → (i.lineMap L).toMod.Acyclic

section AffineChart

variable {X Y : Scheme.{0}}

private abbrev openPiece (U : X.Opens) :=
  (TopSite.map U.ι.cts).pieceOpen (U := U) (fun x => x.property)

private theorem openSlice (U : X.Opens) : (openPiece U).IsSlice :=
  (TopSite.map U.ι.cts).isSlice_pieceOpen _ U.ι.isOpenEmbedding U.range_ι.ge

private def sectionRing (U : X.Opens) : X.𝒪.Sec U ≃+* (U : Scheme).𝒪.Sections :=
  RingEquiv.ofBijective (U.ι.map𝒪.over (openPiece U).hom)
    ((openSlice U).bijective_actHom U.ι.map𝒪.good fun x _ ↦
      ConcreteCategory.bijective_of_isIso (U.ι.stalkMap x))

private theorem sectionRing_resLE (f : X ⟶ Y) (U : Y.Opens) (V : X.Opens)
    (h : V ≤ f ⁻¹ᵁ U) :
    (sectionRing V).toRingHom.comp (f.map𝒪.appLE h) =
      (f.resLE U V h).map𝒪.sections.comp (sectionRing U).toRingHom := by
  let pull (v : (V : Scheme) ⟶ Y) (hv : ∀ x, v x ∈ U) :=
    v.map𝒪.over ((TopSite.map v.cts).pieceOpen (U := U) hv).hom
  have congr {v w : (V : Scheme) ⟶ Y} (e : v = w) (hv hw) : pull v hv = pull w hw := by
    cases e
    rfl
  calc
    _ = pull (V.ι ≫ f) (fun x => h x.property) := by
      dsimp only [pull]
      rw [Scheme.Hom.map𝒪_comp]
      rfl
    _ = pull (f.resLE U V h ≫ U.ι) (fun x => (f.resLE U V h x).property) :=
      congr (f.resLE_comp_ι h).symm _ _
    _ = _ := by
      dsimp only [pull]
      rw [Scheme.Hom.map𝒪_comp]
      rfl

private theorem sectionRing_sq (f : X ⟶ Y) (U : Y.Opens) :
    (sectionRing (f ⁻¹ᵁ U)).toRingHom.comp (f.map𝒪.app U) =
      (f ∣_ U).map𝒪.sections.comp (sectionRing U).toRingHom := by
  have h := sectionRing_resLE f U (f ⁻¹ᵁ U) le_rfl
  rw [Scheme.Hom.resLE_eq_morphismRestrict] at h
  exact h

private def gammaRing (X : Scheme.{0}) : Γ(X, ⊤) ≃+* X.𝒪.Sections :=
  RingEquiv.ofBijective X.toSpecΓ.spSections (by
    constructor
    · intro a b h
      apply X.germOs_ext
      intro x hx
      have e := congrArg (fun s : X.𝒪.Sections ↦ s x ()) h
      change X.toSpecΓ.spCoord a x = X.toSpecΓ.spCoord b x at e
      simpa only [Scheme.Hom.spCoord_toSpecΓ] using e
    · intro s
      let a := (X.secEquiv ⊤).symm (X.𝒪.toSec ⊤ s)
      refine ⟨a, ?_⟩
      ext x u
      change X.toSpecΓ.spCoord a x = s x u
      rw [Scheme.Hom.spCoord_toSpecΓ]
      exact congrArg (fun r : X.𝒪.Sec ⊤ ↦ r x ⟨trivial⟩)
        ((X.secEquiv ⊤).apply_symm_apply (X.𝒪.toSec ⊤ s)))

private def chartRing (U : X.Opens) : Γ(U.toScheme, ⊤) ≃+* X.𝒪.Sec U :=
  (gammaRing U.toScheme).trans (sectionRing U).symm

private def openSections (U : X.Opens) (L : X.Line) :
    L.toMod.Sec U →ₛₗ[(sectionRing U).toRingHom] (U.ι.lineMap L).toMod.Sections :=
  (U.ι.map𝒪.mapLineOfEq rfl).over (openPiece U).hom

private theorem openSections_bijective (U : X.Opens) (L : X.Line) :
    Function.Bijective (openSections U L) := by
  let u := U.ι.map𝒪.mapLineOfEq (rfl : U.ι.lineMap L = U.ι.lineMap L)
  change Function.Bijective (u.over (openPiece U).hom)
  exact (openSlice U).bijective_actHom u.good fun x _ ↦
    (U.ι.map𝒪.isBC_mapLineOfEq (rfl : U.ι.lineMap L = U.ι.lineMap L) x).bijective
      (ConcreteCategory.bijective_of_isIso (U.ι.stalkMap x))

private abbrev chartProjection (f : X ⟶ Y) (U : Y.Opens) [IsAffine U.toScheme] :
    (f ⁻¹ᵁ U).toScheme ⟶ Sp Γ(U.toScheme, ⊤) :=
  (f ∣_ U) ≫ U.toScheme.isoSpec.hom

private theorem chartPullback (f : X ⟶ Y) (U : Y.Opens) [IsAffine U.toScheme] :
    IsPullback (f ⁻¹ᵁ U).ι (chartProjection f U) f (U.toScheme.isoSpec.inv ≫ U.ι) := by
  have h : IsPullback (𝟙 (f ⁻¹ᵁ U).toScheme) (chartProjection f U) (f ∣_ U)
      U.toScheme.isoSpec.inv := IsPullback.of_horiz_isIso ⟨by simp [chartProjection]⟩
  simpa only [Category.id_comp] using h.paste_horiz (isPullback_morphismRestrict f U).flip

private def chartSections (f : X ⟶ Y) (U : Y.Opens) [IsAffine U.toScheme] (L : X.Line) :
    (L.toMod.fwd f).Sec U →ₛₗ[(chartRing U).symm.toRingHom]
      S (chartProjection f U) ((f ⁻¹ᵁ U).ι.lineMap L) := by
  let a := (L.toMod.counit f).app U
  let b := openSections (Opens.comap f.cts U) L
  have hρ (r : Y.𝒪.Sec U) :
      (sectionRing (Opens.comap f.cts U)) (f.map𝒪.app U r) =
        (chartProjection f U).spSections ((chartRing U).symm r) := by
    have hcomp := Scheme.Hom.comp_spSections (f ∣_ U) U.toScheme.isoSpec.hom
    have heq : (gammaRing U.toScheme) ((chartRing U).symm r) = sectionRing U r :=
      (gammaRing U.toScheme).apply_symm_apply _
    exact (DFunLike.congr_fun (sectionRing_sq f U) r).trans
      ((congrArg (f ∣_ U).map𝒪.sections heq.symm).trans
        (DFunLike.congr_fun hcomp _).symm)
  refine ⟨⟨fun s => b (a s), fun s t => ?_⟩, ?_⟩
  · exact (congrArg b (a.map_add s t)).trans (b.map_add (a s) (a t))
  · intro r s
    exact (congrArg b (a.map_smulₛₗ r s)).trans
      ((b.map_smulₛₗ _ _).trans (congrArg (· • b (a s)) (hρ r)))

private theorem chartSections_bijective (f : X ⟶ Y) (U : Y.Opens) [IsAffine U.toScheme]
    (L : X.Line) : Function.Bijective (chartSections f U L) :=
  (openSections_bijective (f ⁻¹ᵁ U) L).comp ((L.toMod.isPush_counit f).bijective_app U)

private theorem chartSections_raw (f : X ⟶ Y) (U : Y.Opens) [IsAffine U.toScheme]
    (L : X.Line) (s : (L.toMod.fwd f).Sec U) :
    S.raw (chartSections f U L s) =
      (f ⁻¹ᵁ U).ι.rawMap ((L.toMod.counit f).rawMap s.extend) := by
  funext x
  let y : X := x.val
  change (f ⁻¹ᵁ U).ι.map𝒪 x ((L.toMod.counit f).app U s y ⟨x.property⟩) =
    (f ⁻¹ᵁ U).ι.map𝒪 x ((L.toMod.counit f) y (s.extend (f y)))
  rw [ModSh.Map.app_apply, s.extend_of_mem x.property]
  rfl

end AffineChart

variable {X B : Scheme.{0}} {f : X ⟶ B} {L : X.Line}

private theorem RelativeAcyclic.finite_flat_sec (h : RelativeAcyclic f L)
    [IsProper f] [Flat f] [IsLocallyNoetherian B] (U : B.Opens) (hU : IsAffineOpen U) :
    Module.Finite (B.𝒪.Sec U) ((L.toMod.fwd f).Sec U) ∧
      Module.Flat (B.𝒪.Sec U) ((L.toMod.fwd f).Sec U) := by
  have : IsAffine U.toScheme := hU
  let A := Γ(U.toScheme, ⊤)
  let p := chartProjection f U
  let P := (f ⁻¹ᵁ U).ι.lineMap L
  have hsq := chartPullback f U
  have : IsProper p := MorphismProperty.of_isPullback (P := @IsProper) hsq inferInstance
  have : Flat p := MorphismProperty.of_isPullback (P := @Flat) hsq inferInstance
  have : IsNoetherianRing A :=
    IsLocallyNoetherian.component_noetherian (X := U.toScheme) ⟨⊤, isAffineOpen_top _⟩
  have hfin : Module.Finite A (S p P) := S.finite_sections p P
  have hproj : Module.Projective A (S p P) := S.projective p (h hsq)
  have hflat : Module.Flat A (S p P) := inferInstance
  let E := (L.toMod.fwd f).Sec U
  let ρ := chartRing U
  let c := chartSections f U L
  have hc : Function.Bijective c := chartSections_bijective f U L
  have : RingHomInvPair ρ.symm.toRingHom ρ.toRingHom := RingHomInvPair.of_ringEquiv_symm ρ
  have : RingHomInvPair ρ.toRingHom ρ.symm.toRingHom := RingHomInvPair.of_ringEquiv ρ
  let c' : E ≃ₛₗ[ρ.symm.toRingHom] S p P := LinearEquiv.ofBijective c hc
  have hbc : IsBC ρ.toRingHom c'.symm :=
    IsBC.of_bijective c'.symm.toLinearMap ρ.surjective c'.symm.bijective
  exact ⟨hbc.finite, hbc.flat⟩

/-- Acyclicity on affine changes of base makes the direct image a vector bundle of constant rank
on a connected base. -/
theorem RelativeAcyclic.vb_fwd (h : RelativeAcyclic f L)
    [IsProper f] [Flat f] [IsLocallyNoetherian B] [ConnectedSpace B] :
    ∃ n, (L.toMod.fwd f).VBOfRank n := by
  have hq : (L.toMod.fwd f).QC := L.qc.pushMod f
  have hfp : (L.toMod.fwd f).FP := ModSh.fp_iff_qc_ft.mpr
    ⟨hq, hq.ft_iff.mpr fun U hU => (h.finite_flat_sec U hU).1⟩
  exact (hfp.vb_of_flat_sec fun U hU => (h.finite_flat_sec U hU).2).exists_rank

section BaseChange

variable {Z T : Scheme.{0}} {i : Z ⟶ X} {g : Z ⟶ T} {u : T ⟶ B}

private def pushComparison (sq : IsPullback i g f u) :
    ModSh.Map u.map𝒪 (L.toMod.fwd f) ((i.lineMap L).toMod.fwd g) :=
  ((i.lineMap L).toMod.isPush_counit g).squarePush (L.toMod.counit f)
    (i.map𝒪.mapLineOfEq rfl) sq.w

private theorem pushComparison_square (sq : IsPullback i g f u) (s : (L.toMod.fwd f).Raw) :
    ((i.lineMap L).toMod.counit g).rawMap ((pushComparison (L := L) sq).rawMap s) =
      i.rawMap ((L.toMod.counit f).rawMap s) :=
  ((i.lineMap L).toMod.isPush_counit g).squarePush_raw (L.toMod.counit f)
    (i.map𝒪.mapLineOfEq rfl) sq.w s

private theorem RelativeAcyclic.pushComparison_appLE (h : RelativeAcyclic f L)
    [IsProper f] [Flat f] [IsLocallyNoetherian B] (sq : IsPullback i g f u)
    {U : B.Opens} {V : T.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (e : V ≤ u ⁻¹ᵁ U) :
    IsBC (u.map𝒪.appLE e) ((pushComparison (L := L) sq).appLE e) := by
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  let E := f ⁻¹ᵁ U
  let F := g ⁻¹ᵁ V
  have hle : F ≤ i ⁻¹ᵁ E := ModSh.square_le_preimage sq.w e
  let j := i.resLE E F hle
  let r := u.resLE U V e
  have hj : j ≫ E.ι = F.ι ≫ i := i.resLE_comp_ι hle
  let eU : U.toScheme ≅ Sp Γ(U.toScheme, ⊤) := U.toScheme.isoSpec
  let eV : V.toScheme ≅ Sp Γ(V.toScheme, ⊤) := V.toScheme.isoSpec
  let σ : Γ(U.toScheme, ⊤) →+* Γ(V.toScheme, ⊤) := Sp.pre (eV.inv ≫ r ≫ eU.hom)
  have hr : r ≫ eU.hom = eV.hom ≫ Sp.map σ := by
    have he := congrArg (eV.hom ≫ ·) (Sp.map_pre (eV.inv ≫ r ≫ eU.hom))
    exact (he.trans (eV.hom_inv_id_assoc (r ≫ eU.hom))).symm
  have hUV : IsPullback r eV.hom eU.hom (Sp.map σ) :=
    IsPullback.of_vert_isIso ⟨hr⟩
  have hEF : IsPullback j (g ∣_ V) (f ∣_ U) r := by
    have ho := (isPullback_morphismRestrict g V).flip.paste_horiz sq
    have ho' : IsPullback (j ≫ E.ι) (g ∣_ V) f (r ≫ U.ι) := by
      rw [hj, u.resLE_comp_ι e]
      exact ho
    apply ho'.of_right _ (isPullback_morphismRestrict f U).flip
    rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι f U, ← Category.assoc, hj,
      Category.assoc, sq.w, ← Category.assoc, ← morphismRestrict_ι g V]
    rw [Category.assoc (g ∣_ V) r U.ι]
    exact congrArg ((g ∣_ V) ≫ ·) (u.resLE_comp_ι e).symm
  let p := chartProjection f U
  let q := chartProjection g V
  let P := E.ι.lineMap L
  let Q := F.ι.lineMap (i.lineMap L)
  have hPB : IsPullback j q p (Sp.map σ) := hEF.paste_vert hUV
  have hp := chartPullback f U
  have : IsProper p := MorphismProperty.of_isPullback (P := @IsProper) hp inferInstance
  have : Flat p := MorphismProperty.of_isPullback (P := @Flat) hp inferInstance
  have : IsNoetherianRing Γ(U.toScheme, ⊤) :=
    IsLocallyNoetherian.component_noetherian (X := U.toScheme) ⟨⊤, isAffineOpen_top _⟩
  have hL : j.lineMap P = Q := by
    change j.lineMap (E.ι.lineMap L) = F.ι.lineMap (i.lineMap L)
    calc
      _ = (j ≫ E.ι).lineMap L := by rw [Scheme.Hom.comp_lineMap, MonoidHom.comp_apply]
      _ = (F.ι ≫ i).lineMap L := by rw [hj]
      _ = _ := by rw [Scheme.Hom.comp_lineMap, MonoidHom.comp_apply]
  let a := chartSections f U L
  let b := chartSections g V (i.lineMap L)
  let d := (pushComparison (L := L) sq).appLE e
  let ρ := chartRing U
  let τ := chartRing V
  have hσ (k : Γ(U.toScheme, ⊤)) :
      τ (σ k) = u.map𝒪.appLE e (ρ k) := by
    apply (sectionRing V).injective
    have hsec : eV.hom.spSections.comp σ = r.map𝒪.sections.comp eU.hom.spSections :=
      (Scheme.Hom.spSections_comp_map eV.hom σ).symm.trans
        ((congrArg (fun (v : V.toScheme ⟶ Sp Γ(U.toScheme, ⊤)) => v.spSections) hr.symm).trans
          (Scheme.Hom.comp_spSections r eU.hom))
    change (sectionRing V) ((sectionRing V).symm ((gammaRing V.toScheme) (σ k))) =
      (sectionRing V) (u.map𝒪.appLE e (ρ k))
    rw [RingEquiv.apply_symm_apply]
    have he := DFunLike.congr_fun (sectionRing_resLE u U V e) (ρ k)
    change (sectionRing V) (u.map𝒪.appLE e (ρ k)) = r.map𝒪.sections (sectionRing U (ρ k)) at he
    rw [he]
    change eV.hom.spSections (σ k) =
      r.map𝒪.sections ((sectionRing U) ((sectionRing U).symm ((gammaRing U.toScheme) k)))
    rw [RingEquiv.apply_symm_apply]
    exact DFunLike.congr_fun hsec k
  have hcoef : τ.toRingHom.comp (σ.comp ρ.symm.toRingHom) = u.map𝒪.appLE e := by
    refine RingHom.ext fun k => ?_
    exact (hσ (ρ.symm k)).trans (congrArg (u.map𝒪.appLE e) (ρ.apply_symm_apply k))
  have hsec (s : (L.toMod.fwd f).Sec U) : b (d s) = S.res hPB.w hL (a s) := by
    apply S.ext
    dsimp only [a, b]
    rw [chartSections_raw, S.raw_res, chartSections_raw, ← RingHom.comp_apply,
      ← Scheme.Hom.comp_rawMap, hj, Scheme.Hom.comp_rawMap, RingHom.comp_apply,
      ← pushComparison_square (L := L) sq s.extend]
    funext z
    let y : Z := z.val
    change F.ι.map𝒪 z (((i.lineMap L).toMod.counit g) y ((d s).extend (g y))) =
      F.ι.map𝒪 z (((i.lineMap L).toMod.counit g) y ((pushComparison (L := L) sq) (g y)
        (s.extend (u (g y)))))
    rw [(d s).extend_of_mem z.property, s.extend_of_mem (e z.property)]
    rfl
  have : RingHomInvPair τ.symm.toRingHom τ.toRingHom := RingHomInvPair.of_ringEquiv_symm τ
  have : RingHomInvPair τ.toRingHom τ.symm.toRingHom := RingHomInvPair.of_ringEquiv τ
  let eb : ((i.lineMap L).toMod.fwd g).Sec V ≃ₛₗ[τ.symm.toRingHom] S q Q :=
    LinearEquiv.ofBijective b (chartSections_bijective g V (i.lineMap L))
  have hb : IsBC τ.toRingHom eb.symm :=
    IsBC.of_bijective eb.symm.toLinearMap τ.surjective eb.symm.bijective
  have ha : IsBC ρ.symm.toRingHom a :=
    IsBC.of_bijective a ρ.symm.surjective (chartSections_bijective f U L)
  refine (hb.comp ((S.bc_res (h hp) hPB hL).comp ha)).congr hcoef ?_
  intro s
  apply eb.injective
  change eb (eb.symm (S.res hPB.w hL (a s))) = eb (d s)
  rw [LinearEquiv.apply_symm_apply]
  exact (hsec s).symm

private theorem RelativeAcyclic.pushComparison_isBC (h : RelativeAcyclic f L)
    [IsProper f] [Flat f] [IsLocallyNoetherian B] (sq : IsPullback i g f u) :
    (pushComparison (L := L) sq).IsBC := by
  have : IsProper g := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  have hE := (L.toMod.isPush_counit f).qc L.qc
  have hE' := ((i.lineMap L).toMod.isPush_counit g).qc (i.lineMap L).qc
  intro y
  obtain ⟨U, hU, hy, _⟩ := ModSh.exists_affine (x := u y) Filter.univ_mem
  obtain ⟨V, hV, hy', e⟩ := ModSh.exists_affine ((u ⁻¹ᵁ U).isOpen.mem_nhds (x := y) hy)
  change V ≤ u ⁻¹ᵁ U at e
  refine (((hE.secModels hU).map_iff (pushComparison (L := L) sq) e).mp
    ((ModSh.models_iff hV.affineData).mpr ⟨hE'.secModels hV,
      h.pushComparison_appLE sq hU hV e⟩)) y hy'

/-- The direct image of a relatively acyclic line bundle commutes with pullback. -/
def RelativeAcyclic.bc (h : RelativeAcyclic f L)
    [IsProper f] [Flat f] [IsLocallyNoetherian B] [IsLocallyNoetherian T]
    (sq : IsPullback i g f u) : ((L.toMod.fwd f).pb u).Equiv ((i.lineMap L).toMod.fwd g) :=
  (h.pushComparison_isBC sq).pbEquiv

end BaseChange

end

end SectionConjecture.JacobianExistence
