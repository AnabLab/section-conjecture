import SectionConjecture.PartI.JetSchemes.SpecialFibre
import SectionConjecture.PartI.GoodModelsSpecialFibre
import SectionConjecture.Standard.JacobianGenus
import SectionConjecture.Standard.SplitPlace
import SectionConjecture.Curves.FunctionField
import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Extension

/-! # The genus of the geometric special fibre of a good curve model -/

noncomputable section

namespace SectionConjecture.JacobianGenus

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.AGp
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open TauCeti.AlgebraicGeometry JacobianExistence
open LogBound.Vertical (model)

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- Over any characteristic, the dimension of a Jacobian is bounded by the dimension of
the first cohomology of the structure sheaf, since the abelian part of the Picard scheme
has an injective map on tangent spaces to the Picard scheme. -/
theorem dimNat_le_hOne_of_point (X : SmoothProjCurve K) (𝒥 : JacobianData K X)
    (z : X.Point L) : (ofTC 𝒥.J).dimNat ≤
      (X.sftBaseChange L).X.𝒪.self.h (X.sftBaseChange L).π 1 := by
  let Y := X.sftBaseChange L
  let x : star L ⟶ Y := ⟨z.left, Over.w z⟩
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : IsProjective Y.π := X.isProjective_sftBaseChange L x
  have : Smooth Y.π := X.smooth_sftBaseChange L
  have : GeometricallyConnected Y.π := X.geometricallyConnected_sftBaseChange L
  obtain ⟨D, P, hDp, _, r⟩ := Picard.exists_rep Y x
  have : IsProper D.alg.π := hDp.isProper
  obtain ⟨C, i, hi⟩ := exists_abPart D
  have : IsClosedImmersion i.alg.hom := hi.closed
  have hdi : Function.Injective (i.d (Sp.pt (RingHom.id L))) :=
    d_injective i (fun x y h ↦ by
      apply pt.ext
      apply i.alg.hom.pt_injective
      simpa only [← alg_val] using congrArg (fun z ↦ z.val) h)
  have : Module.Finite L D.ratLie := Module.Finite.of_surjective
    (Lie.tanEquiv D _).symm.toLinearMap (Lie.tanEquiv D _).symm.surjective
  have hC : C.dim ≤ Y.X.𝒪.self.h Y.π 1 :=
    ((i.d _).finrank_le_finrank_of_injective hdi).trans (PicCore.Tangent.h r).le
  obtain ⟨J, Q, q⟩ := DualTheory.exists_dual hi.ab
  let A := asTC q.right
  have hA : model (ofTC A) = J := AGp.fromCommOver_over J
  have hQ : ∃ Q' : Bi C (model (ofTC A)), IsDual C (model (ofTC A)) Q' := by
    rw [hA]
    exact ⟨Q, q⟩
  obtain ⟨_, q'⟩ := hQ
  obtain ⟨b, hb, hu⟩ := pointed_albanese r hi q'
  have hAlbanese := isAlbanese_of_pointed z A b hb hu
  have hdim := AbelianVariety.dim_eq_of_iso ((𝒥.isAlbanese L z).uniqueUpToIso hAlbanese)
  change (ofTC (𝒥.J.baseChange L)).dim = topologicalKrullDim (model (ofTC A)).alg.X at hdim
  unfold SAV.AbVar.dimNat
  rw [← AV.baseChange_dim (k := L) (ofTC 𝒥.J)]
  change (WithBot.unbotD 0 (ofTC (𝒥.J.baseChange L)).dim).toNat ≤ _
  rw [hdim, hA, q.right.toGood.topologicalKrullDim, DualTheory.dim q]
  simpa using hC

end SectionConjecture.JacobianGenus

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence
open TauCeti.AlgebraicGeometry

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]
  {X : SmoothProjCurve k}

local notation "O_k" => placeSubring p (algebraMap k ℂ_[p])
local notation "κ" => IsLocalRing.ResidueField O_k
local notation "F̄" => AlgebraicClosure (ZMod p)

/-- The Witt residue map from the valuation ring is local. -/
private theorem isLocalHom_wittResidue (θ : O_k →+* WittVector p F̄) :
    IsLocalHom (WittVector.constantCoeff.comp θ) := by
  let c : O_k →+* F̄ := WittVector.constantCoeff.comp θ
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp0 : (p : k) ≠ 0 := by
    intro h
    have hnorm := Standard.norm_natCast_prime (σ := algebraMap k ℂ_[p])
    rw [h, map_zero, norm_zero] at hnorm
    exact (inv_pos.mpr hp).ne' hnorm.symm
  have hcp : c (p : O_k) = 0 := by
    rw [map_natCast, ← map_natCast (algebraMap (ZMod p) F̄), CharP.cast_eq_zero, map_zero]
  refine ⟨fun x hx ↦ ?_⟩
  apply Standard.isUnit_of_norm_eq_one
  have hle := (Standard.mem_placeSubring_iff (x : k)).mp x.2
  by_contra hne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hp) (lt_of_le_of_ne hle hne)
  let y : O_k := ⟨(x : k) ^ n / (p : k), by
    rw [Standard.mem_placeSubring_iff, map_div₀, map_pow, norm_div, norm_pow,
      Standard.norm_natCast_prime]
    exact (div_le_one (inv_pos.mpr hp)).mpr hn.le⟩
  have hy : x ^ n = (p : O_k) * y := by
    apply Subtype.ext
    change (x : k) ^ n = (p : k) * ((x : k) ^ n / (p : k))
    rw [mul_comm, div_mul_cancel₀ _ hp0]
  have hw : c x ^ n = 0 := by rw [← map_pow, hy, map_mul, hcp, zero_mul]
  exact (isUnit_iff_ne_zero.mp hx) (eq_zero_of_pow_eq_zero hw)

/-- The Witt special fibre is the scalar extension of the residue-field special fibre. -/
private def jetSpecialFibre_iso_baseChange (θ : O_k →+* WittVector p F̄)
    [IsLocalHom (WittVector.constantCoeff.comp θ)]
    (𝒵 : Over (Spec (.of O_k))) :
    letI := (IsLocalRing.ResidueField.lift (WittVector.constantCoeff.comp θ)).toAlgebra
    jetSpecialFibre p θ 𝒵 ≅ (baseChangeOver κ F̄).obj ((specialFibre O_k).obj 𝒵) := by
  let c : O_k →+* F̄ := WittVector.constantCoeff.comp θ
  letI : Algebra κ F̄ := (IsLocalRing.ResidueField.lift c).toAlgebra
  let j := Sp.map (algebraMap κ F̄)
  let r := Sp.map (algebraMap O_k κ)
  have hjr : j ≫ r = Sp.map c := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
  change (Over.pullback (Sp.map c)).obj 𝒵 ≅ (Over.pullback j).obj ((Over.pullback r).obj 𝒵)
  rw [← hjr]
  exact (Over.pullbackComp j r).app 𝒵

/-- The structural morphism of the Witt special fibre of a good curve model is
geometrically integral. -/
private theorem jetSpecialFibre_geometricallyIntegral (θ : O_k →+* WittVector p F̄)
    (𝒳 : X.GoodModel O_k) : GeometricallyIntegral (jetSpecialFibre p θ 𝒳.sch).hom := by
  have : GeometricallyIntegral 𝒳.sch.hom :=
    GeometricallyIntegral.of_smooth_connected 𝒳.sch.hom
  dsimp [jetSpecialFibre]
  infer_instance

variable [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- The geometric special fibre of a good model has function-field genus at least
the dimension of the generic Jacobian (draft §2, intnorms.tex l.259–282). -/
theorem GoodModels.exists_jetSpecialFibre_model (𝒥 : X.AbelJacobiSystem) (z : X.Point k)
    (𝒢 : GoodModels 𝒥 z O_k) (θ : O_k →+* WittVector p F̄) :
    ∃ (C : SmoothProjCurve F̄) (E : Type) (_ : Field E) (_ : Algebra F̄ E)
        (η : SAV.spec F̄ E ⟶ C.toOver),
      C.toOver = jetSpecialFibre p θ 𝒢.curve.sch ∧ Flat η.left ∧ Mono η.left ∧
        TauCeti.IsFunctionField F̄ E ∧ (ofTC 𝒥.J).dimNat ≤ TauCeti.genus F̄ E := by
  let Y := jetSpecialFibre p θ 𝒢.curve.sch
  have : GeometricallyIntegral Y.hom := jetSpecialFibre_geometricallyIntegral θ 𝒢.curve
  let := isLocalHom_wittResidue θ
  let : Algebra κ F̄ :=
    (IsLocalRing.ResidueField.lift (WittVector.constantCoeff.comp θ)).toAlgebra
  obtain ⟨X₀, 𝒥₀, z₀, e, -, hdim, -⟩ := 𝒢.exists_specialFibre_abel
  have e₀ : X₀.baseChange κ ≅ X₀.toOver := by
    change (Over.pullback (Sp.map (algebraMap κ κ))).obj _ ≅ _
    rw [show Sp.map (algebraMap κ κ) = 𝟙 _ from Spec.map_id _]
    exact Over.pullbackId.app _
  let e' : Y ≅ X₀.baseChange F̄ :=
    jetSpecialFibre_iso_baseChange θ _ ≪≫ (baseChangeOver κ F̄).mapIso (e ≪≫ e₀)
  have hY : topologicalKrullDim Y.left = 1 :=
    (IsHomeomorph.topologicalKrullDim_eq _
      ((Over.forget _).mapIso e').hom.homeomorph.isHomeomorph).trans
      ((topologicalKrullDim_pullback_Spec_map_of_field X₀.toOver.hom).trans X₀.dim_eq_one)
  have : Smooth Y.hom := by
    dsimp [Y, jetSpecialFibre]
    infer_instance
  let C : SmoothProjCurve F̄ := ⟨Y, hY⟩
  have hd : (ofTC 𝒥.J).dimNat ≤ X₀.toSFT.X.𝒪.self.h X₀.toSFT.π 1 := by
    have h := JacobianGenus.dimNat_le_hOne_of_point X₀ 𝒥₀ z₀
    rw [JacobianGenus.h_sftBaseChange] at h
    change (WithBot.unbotD 0 𝒥₀.J.dim).toNat ≤ _ at h
    rw [hdim] at h
    exact h
  let a := X₀.toSFT.cart (Sp.map (algebraMap κ F̄))
  have : IsIso e'.hom.left := ((Over.forget _).mapIso e').isIso_hom
  have he' : IsPullback e'.hom.left C.toSFT.π (X₀.sftBaseChange F̄).π (𝟙 _) :=
    .of_horiz_isIso ⟨by
      rw [Category.comp_id]
      change e'.hom.left ≫ (X₀.baseChange F̄).hom = Y.hom
      exact Over.w e'.hom⟩
  have hpb : IsPullback (e'.hom.left ≫ a.hom) C.toSFT.π X₀.toSFT.π
      (Sp.map (algebraMap κ F̄)) := by
    simpa only [Category.id_comp] using he'.paste_horiz a.pb
  have : CompactSpace X₀.toSFT.X :=
    (quasiCompact_iff_compactSpace X₀.toOver.hom).mp inferInstance
  have : QuasiSeparatedSpace X₀.toSFT.X := quasiSeparatedSpace_of_quasiSeparated X₀.toOver.hom
  have hc : C.toSFT.X.𝒪.self.h C.toSFT.π 1 = X₀.toSFT.X.𝒪.self.h X₀.toSFT.π 1 :=
    (e'.hom.left ≫ a.hom).map𝒪.isBC_toMod.h_eq hpb X₀.toSFT.X.𝒪.vb_self.qc 1
  obtain ⟨E, _, _, η, hE, hflat, hmono⟩ := C.exists_curveFunctionField
  have hg := JacobianGenus.finrank_cohomology_one_eq_genus hE C η ⟨hflat, hmono⟩
  rw [← JacobianGenus.h_eq_finrank_cohomology] at hg
  change C.toSFT.X.𝒪.self.h C.toSFT.π 1 = genus F̄ E at hg
  have : Algebra.EssFiniteType F̄ E := IntermediateField.fg_top_iff.mp hE.fg
  have hK : TauCeti.IsFunctionField F̄ E := TauCeti.isFunctionField_iff_trdeg_eq_one.mpr hE.trdeg_eq_one
  refine ⟨C, E, _, _, η, rfl, hflat, hmono, hK, ?_⟩
  rw [← genus_eq_tauCeti]
  exact hd.trans (hc.symm.trans hg).le

end SectionConjecture.LocalCover
