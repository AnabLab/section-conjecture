import SectionConjecture.PartI.PicardEvaluation
import SectionConjecture.PartI.ConstantCentre
import SectionConjecture.Curves.FunctionField
import SectionConjecture.Standard.JacobianGenus

/-!
# The Abel map into the Picard scheme

Let `X` be a smooth projective curve over a field `k` with a rational point `q`, and let `D`
represent `Pic⁰` of `X` (openai/math's `RepresentsZero`). A morphism `φ : X → D` is an *Abel map*
based at `q` (`IsAbelMap`) if it sends every point `t` of `X` with values in a field `Ω` to the
class of the divisor `t - q` on `X_Ω`. Such a map exists (`exists_onField_abel_cart`).

* `IsAbelMap.injective_comp`: if `X` has positive genus, an Abel map separates the `Ω`-points of
  `X` for every field `Ω` (J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry*, Springer,
  1986, proof of Proposition 2.3). Unlike `exists_abel_injective`, this holds in every
  characteristic.
* `IsAbelMap.comp_eq_zeroHom`: an Abel map sends its base point to the origin.
* `JacobianData.exists_comp_eq_isAbelMap`: the Abel map of `X_L` based at a point `x₀` factors
  through the Abel–Jacobi map `𝒥.abelJacobi L x₀` of Jacobian data `𝒥`. It factors through the
  abelian part of the Picard scheme, an abelian variety, and then through the Albanese property.
* `JacobianData.dim_le_h_one`: the Jacobian has dimension at most `h¹(X, 𝒪_X)`, in every
  characteristic. So a Jacobian of positive dimension forces positive genus.
-/

namespace SectionConjecture.PicBaseChange

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore

/-- `φ : Y → D` is the **Abel map** of `Y` based at `q`, for `D` representing `Pic⁰` of `Y`: it
sends every point `t` of `Y` with values in a field `K` to the class of the divisor `t - q` on
the base change `Y'` of `Y` to `K`. The conditions on `Y'` hold for a smooth geometrically
integral curve; `exists_onField_abel_cart` constructs such a map. -/
def IsAbelMap {k : Type} [Field k] {Y : SchFT k} {q : star k ⟶ Y} {D : AGp (Sp k)}
    {P : Lines Y (PicCore.over D.alg)} (r : RepresentsZero Y q D P)
    (φ : PicCore.over Y ⟶ PicCore.over D.alg) : Prop :=
  ∀ {K : Type} [Field K] {i : Sp K ⟶ Sp k} {Y' : SchFT K} (c : SFT.Cart i Y' Y)
    (reg : ∀ z, IsRegularLocalRing (Y'.X.Os z)) [IsIntegral Y'.X]
    [AlgebraicGeometry.IsNoetherian Y'.X] (t : Over.mk i ⟶ PicCore.over Y)
    (q' : star K ⟶ Y'), q'.hom ≫ c.hom = i ≫ q.hom → ∀ a b : Y'.X.PrimeDiv,
    a.val = (cartLift c t).hom (⊥ : PrimeSpectrum K) →
    b.val = q'.hom (⊥ : PrimeSpectrum K) →
    r.onField c ((secOver D (Over.mk i)).symm (t ≫ φ)) =
      Scheme.WeilDiv.toPic reg (Finsupp.single a 1 - Finsupp.single b 1)

end SectionConjecture.PicBaseChange

namespace SectionConjecture.SmoothProjCurve

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open SectionConjecture.PicBaseChange

/- The next two declarations repeat private ones of `SectionConjecture.PartI.AbelPoint`. -/

private theorem coheight_eq_one_of_section {K : Type} [Field K] (X : SmoothProjCurve K)
    [IsIntegral X.toOver.left] {p : Sp K ⟶ X.toOver.left}
    (hp : p ≫ X.toOver.hom = 𝟙 _) : Order.coheight (p (⊥ : PrimeSpectrum K)) = 1 := by
  let x := p (⊥ : PrimeSpectrum K)
  have hxcl : IsClosed ({x} : Set X.toOver.left) :=
    (congrArg (fun z : PrimeSpectrum K ↦ IsClosed ({p z} : Set X.toOver.left))
      (Subsingleton.elim _ _)).mp (TauCeti.AlgebraicGeometry.isClosed_singleton_of_section hp)
  have hle : Order.coheight x ≤ 1 := by
    exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim x).trans X.dim_eq_one.le
  refine le_antisymm hle (Order.one_le_iff_ne_zero.mpr fun hzero ↦ ?_)
  have hs : genericPoint X.toOver.left ⤳ x := genericPoint_specializes x
  have hxg : x = genericPoint X.toOver.left :=
    (Specializes.antisymm ((Order.coheight_eq_zero.mp hzero) hs) hs).eq
  have hxy (y : X.toOver.left) : y = x := by
    have h : x ⤳ y := hxg ▸ genericPoint_specializes y
    exact Set.mem_singleton_iff.mp (h.mem_closed hxcl (Set.mem_singleton x))
  exact (not_le_of_gt zero_lt_one) (X.dim_eq_one ▸
    (show topologicalKrullDim X.toOver.left ≤ 0 by
      rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
      exact iSup_le fun y ↦ by rw [hxy y, hzero]; exact le_rfl))

/-- The prime divisor of a rational point of a curve. -/
private noncomputable def rationalDivisor {K : Type} [Field K] (X : SmoothProjCurve K)
    [IsIntegral X.toOver.left] {p : Sp K ⟶ X.toOver.left}
    (hp : p ≫ X.toOver.hom = 𝟙 _) : X.toSFT.X.PrimeDiv :=
  ⟨p (⊥ : PrimeSpectrum K), coheight_eq_one_of_section X hp⟩

end SectionConjecture.SmoothProjCurve

namespace SectionConjecture.PicBaseChange.IsAbelMap

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open SectionConjecture.SmoothProjCurve

variable {k : Type} [Field k] (X : SmoothProjCurve k) {q : star k ⟶ X.toSFT} {D : AGp (Sp k)}
  {M : Lines X.toSFT (PicCore.over D.alg)} {r : RepresentsZero X.toSFT q D M}
  {φ : PicCore.over X.toSFT ⟶ PicCore.over D.alg}

/-- On a curve of positive genus `h¹(X, 𝒪_X) ≠ 0`, an Abel map separates the points with values
in any field `Ω` (J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry*, Springer, 1986,
proof of Proposition 2.3): if `t - q` and `t' - q` are linearly equivalent on `X_Ω`, then
`t - t'` is principal, which forces genus zero unless `t = t'`. -/
theorem injective_comp [IsProper D.alg.π] [GeometricallyConnected D.alg.π]
    (hφ : IsAbelMap r φ) (hg : X.toSFT.X.𝒪.self.h X.toSFT.π 1 ≠ 0) (Ω : Type) [Field Ω] :
    Function.Injective (fun g : Spec (.of Ω) ⟶ X.toOver.left ↦ g ≫ φ.left) := by
  classical
  intro g₁ g₂ h₁₂
  replace h₁₂ : g₁ ≫ φ.left = g₂ ≫ φ.left := h₁₂
  have hw (g : Spec (.of Ω) ⟶ X.toOver.left) : g ≫ φ.left ≫ D.alg.π = g ≫ X.toOver.hom :=
    congrArg (g ≫ ·) (Over.w φ)
  have hπ : g₂ ≫ X.toOver.hom = g₁ ≫ X.toOver.hom := by
    rw [← hw, ← hw, ← Category.assoc, ← h₁₂, Category.assoc]
  let : Algebra k Ω := (Spec.preimage (g₁ ≫ X.toOver.hom)).hom.toAlgebra
  have hσ : (SAV.spec k Ω).hom = g₁ ≫ X.toOver.hom := by
    change Spec.map (CommRingCat.ofHom (Spec.preimage (g₁ ≫ X.toOver.hom)).hom) = _
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  let y : SAV.spec k Ω ⟶ X.toOver := Over.homMk g₁ hσ.symm
  let z : SAV.spec k Ω ⟶ X.toOver := Over.homMk g₂ (hπ.trans hσ.symm)
  suffices hyz' : y = z from congrArg CommaMorphism.left hyz'
  have hyz : y ≫ φ = z ≫ φ := Over.OverMorphism.ext h₁₂
  let Y := X.baseChangeModel Ω
  let i := (SAV.spec k Ω).hom
  let c : SFT.Cart i Y.toSFT X.toSFT := X.toSFT.cart i
  have : IsIntegral Y.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton Y.toOver.hom
  have : AlgebraicGeometry.IsNoetherian Y.toOver.left := Y.toOver.hom.noetherian_dom
  let reg (x : Y.toSFT.X) : IsRegularLocalRing (Y.toSFT.X.Os x) :=
    (Y.toOver.hom.smoothAt x).isRegularLocalRing
  obtain ⟨F, _, _, ζ, hF, hflat, hmono⟩ := Y.exists_curveFunctionField
  obtain ⟨e, t, he, ht, -⟩ := Y.exists_model_places ζ hflat hmono
  have hgF : genus Ω F ≠ 0 := by
    rw [← JacobianGenus.finrank_cohomology_one_eq_genus hF Y ζ ⟨hflat, hmono⟩,
      ← JacobianGenus.h_eq_finrank_cohomology]
    exact (JacobianGenus.h_sftBaseChange X Ω).trans_ne hg
  let Q := rationalDivisor Y (cartBase c q).over
  let P := rationalDivisor Y (cartLift c y).over
  let R := rationalDivisor Y (cartLift c z).over
  have hval (v : SAV.spec k Ω ⟶ X.toOver) :
      r.onField c ((secOver D (Over.mk i)).symm (v ≫ φ)) =
        Scheme.WeilDiv.toPic reg
          (Finsupp.single (rationalDivisor Y (cartLift c v).over) 1 - Finsupp.single Q 1) :=
    hφ c reg v (cartBase c q) (cartBase_hom c q) _ _ rfl rfl
  have hh : r.onField c ((secOver D (Over.mk i)).symm (y ≫ φ)) =
      r.onField c ((secOver D (Over.mk i)).symm (z ≫ φ)) := by rw [hyz]
  rw [hval y, hval z, map_sub, map_sub, sub_left_inj] at hh
  have hdX : Order.krullDim X.toSFT.X = 1 := by
    rw [← Scheme.topologicalKrullDim_eq]
    exact X.dim_eq_one
  have hdY : Order.krullDim Y.toSFT.X ≤ 1 := by
    rw [← Scheme.topologicalKrullDim_eq]
    exact Y.dim_eq_one.le
  have : Algebra.EssFiniteType Ω F := IntermediateField.fg_top_iff.mp hF.fg
  have hF' : TauCeti.IsFunctionField Ω F :=
    TauCeti.isFunctionField_iff_trdeg_eq_one.mpr hF.trdeg_eq_one
  let es := Place.tauCetiEquiv (AlgEquiv.refl : F ≃ₐ[Ω] F)
  let e' := es.symm.trans e
  have he' (T : TauCeti.Place Ω F) : T.degree = Y.toSFT.π.residueDegree (e' T).val := by
    obtain ⟨U, rfl⟩ := es.surjective T
    rw [show e' (es U) = e U from congrArg e (es.symm_apply_apply U)]
    exact (Place.degree_tauCetiEquiv AlgEquiv.refl U).trans (he U)
  have ht' (T : TauCeti.Place Ω F) (f : F) (hf : f ≠ 0) :
      T.ord f = Y.toSFT.X.ord (t f) (e' T).val := by
    obtain ⟨U, rfl⟩ := es.surjective T
    rw [show e' (es U) = e U from congrArg e (es.symm_apply_apply U)]
    exact (Place.ord_tauCetiEquiv AlgEquiv.refl U f).trans (ht U f hf)
  obtain ⟨α, hα, hker, _⟩ := geometric_divisor_classes (s := ⟨i⟩) hF' r hdX c
    reg hdY e' t he' ht'
  let U := e.symm P
  let V := e.symm R
  have hU : e' (es U) = P := (congrArg e (es.symm_apply_apply U)).trans (e.apply_symm_apply P)
  have hV : e' (es V) = R := (congrArg e (es.symm_apply_apply V)).trans (e.apply_symm_apply R)
  have hzero : α (Finsupp.single (es U) 1 - Finsupp.single (es V) 1) = 0 := by
    rw [map_sub, hα, hα, hU, hV]
    exact sub_eq_zero.mpr hh
  obtain ⟨f, hf⟩ := hker _ hzero
  have hVr : V.IsRational := by
    change V.degree = 1
    rw [he, e.apply_symm_apply R]
    exact TauCeti.AlgebraicGeometry.residueDegree_eq_one_of_section (cartLift c z).over _
  have hUV : U = V := by
    refine Place.eq_of_principal_difference hF hgF hVr (u := f) fun T ↦ ?_
    rw [← Place.ord_tauCetiEquiv (AlgEquiv.refl : F ≃ₐ[Ω] F)]
    change (es T).ord (f : F) = _
    rw [← TauCeti.Divisor.coeff_principal hF' f, hf]
    change ((Finsupp.single (es U) 1 - Finsupp.single (es V) 1 : TauCeti.Divisor Ω F)
      (es T)) = _
    simp only [Finsupp.sub_apply, Finsupp.single_apply, es.injective.eq_iff,
      eq_comm (a := U), eq_comm (a := V)]
  have hPR : P = R := (e.apply_symm_apply P).symm.trans
    ((congrArg e hUV).trans (e.apply_symm_apply R))
  have hcent : (cartLift c y).hom (⊥ : PrimeSpectrum Ω) =
      (cartLift c z).hom (⊥ : PrimeSpectrum Ω) := congrArg Subtype.val hPR
  let y' : SAV.spec Ω Ω ⟶ Y.toOver :=
    Over.homMk (cartLift c y).hom (by simpa [SAV.spec] using (cartLift c y).over)
  let z' : SAV.spec Ω Ω ⟶ Y.toOver :=
    Over.homMk (cartLift c z).hom (by simpa [SAV.spec] using (cartLift c z).over)
  have hclosed : IsLocalRing.closedPoint Ω = (⊥ : PrimeSpectrum Ω) := Subsingleton.elim _ _
  have hp : y' = z' := ConstantExtension.eq_of_same_centre (hclosed.symm ▸ hcent)
  apply Over.OverMorphism.ext
  exact (c.pb.lift_fst ..).symm.trans
    ((congrArg (fun p : SAV.spec Ω Ω ⟶ Y.toOver ↦ p.left ≫ c.hom) hp).trans (c.pb.lift_fst ..))

/-- An Abel map sends its base point to the origin. -/
theorem comp_eq_zeroHom (hφ : IsAbelMap r φ) : q.hom ≫ φ.left = D.zeroHom.hom := by
  have : IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  have : AlgebraicGeometry.IsNoetherian X.toOver.left := X.toOver.hom.noetherian_dom
  let reg (z : X.toSFT.X) : IsRegularLocalRing (X.toSFT.X.Os z) :=
    (X.toOver.hom.smoothAt z).isRegularLocalRing
  let c : SFT.Cart (𝟙 (Sp k)) X.toSFT X.toSFT := SFT.Cart.id X.toSFT
  let t : Over.mk (𝟙 (Sp k)) ⟶ PicCore.over X.toSFT := Over.homMk q.hom q.over
  have hl : (cartLift c t).hom = q.hom :=
    c.pb.hom_ext ((c.pb.lift_fst ..).trans (Category.comp_id _).symm)
      ((c.pb.lift_snd ..).trans q.over.symm)
  let Q := rationalDivisor X q.over
  have h := hφ c reg t q (by simp [c]) Q Q (by rw [hl]; rfl) rfl
  rw [sub_self, map_zero, ← map_zero (r.onField c)] at h
  have h' := ((secOver D (Over.mk (𝟙 (Sp k)))).symm_apply_eq).mp (r.onField_injective c h)
  exact (congrArg CommaMorphism.left h').trans (Sec.zero_sec_hom.trans (Category.id_comp _))

end SectionConjecture.PicBaseChange.IsAbelMap

namespace SectionConjecture.JacobianExistence

open AlgebraicGeometry OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.AGp

/-- A homomorphism of group schemes over a field that is a closed immersion does not increase the
dimension: its differential at the origin is injective. -/
theorem dim_le_dim_of_isClosedImmersion {k : Type} [Field k] {C D : AGp (Sp k)} (i : C ⟶ D)
    [IsClosedImmersion i.alg.hom] : C.dim ≤ D.dim := by
  let s : (Sp k).pt k := Sp.pt (.id k)
  have hx : i.alg.hom.pt (0 : C.pt s).val = (0 : D.pt s).val := by
    rw [alg_val, map_zero]
  have hinj := Scheme.Hom.injective_relD i.alg.over hx
    (RingHom.FormallyUnramified.of_surjective (i.alg.hom.stalkMap_surjective _))
  unfold AGp.dim
  rw [(Lie.tanEquiv C s).finrank_eq, (Lie.tanEquiv D s).finrank_eq]
  exact LinearMap.finrank_le_finrank_of_injective hinj

end SectionConjecture.JacobianExistence

namespace SectionConjecture.JacobianData

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.AGp
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open TauCeti.AlgebraicGeometry JacobianExistence PicBaseChange
open scoped CategoryTheory.MonObj

variable {K : Type} [Field K] {X : SmoothProjCurve K} (𝒥 : JacobianData K X)

/-- The Jacobian of `X` has dimension at most `h¹(X, 𝒪_X)`. Over a finite extension with a
point, it is isomorphic to the Albanese variety from `pointed_albanese`, whose dimension is that
of the abelian part `C` of the Picard scheme `D`. The tangent space of `D` at the origin is
`H¹(X, 𝒪_X)` (`PicCore.Tangent`), and `C` is a closed subgroup of `D`. -/
theorem dim_le_h_one : 𝒥.J.dim ≤ ((X.toSFT.X.𝒪.self.h X.toSFT.π 1 : ℕ) : WithBot ℕ∞) := by
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  obtain ⟨L, _, _, -, ⟨p⟩⟩ := exists_finite_point X
  let y₀ := X.sftPointOfSpec L p
  let x₀ : X.Point L := Over.homMk y₀.hom y₀.over
  have : IsProjective (X.sftBaseChange L).π := X.isProjective_sftBaseChange L y₀
  obtain ⟨D, P, hprop, hconn, r⟩ := Picard.exists_rep (X.sftBaseChange L) y₀
  have : IsProper D.alg.π := hprop.isProper
  have : GeometricallyConnected D.alg.π := hconn
  obtain ⟨C, i, hi⟩ := exists_abPart D
  obtain ⟨J', Q, q⟩ := DualTheory.exists_dual hi.ab
  have key : ∀ G : AGp (Sp L), G = J' → ∃ b : X.sftBaseChange L ⟶ G.alg, y₀ ≫ b = G.zeroHom ∧
      ∀ A : AGp (Sp L), A.AbVar → ∀ f : X.sftBaseChange L ⟶ A.alg, y₀ ≫ f = A.zeroHom →
        ∃! ψ : G ⟶ A, b ≫ ψ.alg = f := by
    rintro G rfl
    exact pointed_albanese r hi q
  obtain ⟨b, hb, hu⟩ := key (LogBound.Vertical.model (ofTC (asTC q.right)))
    (AGp.fromCommOver_over J')
  have hA := isAlbanese_of_pointed x₀ (asTC q.right) b hb hu
  have e := (𝒥.isAlbanese L x₀).uniqueUpToIso hA
  have h₁ : 𝒥.J.dim = (asTC q.right).dim := by
    rw [← AbelianVariety.dim_eq_of_iso e, AbelianVariety.baseChange_dim,
      topologicalKrullDim_pullback_Spec_map_of_field]
  have h₂ : (asTC q.right).dim = (J'.dim : WithBot ℕ∞) := q.right.toGood.topologicalKrullDim
  have := hi.closed
  rw [h₁, h₂, DualTheory.dim q, ← JacobianGenus.h_sftBaseChange X L, ← PicCore.Tangent.h r]
  exact_mod_cast dim_le_dim_of_isClosedImmersion i

/-- A Jacobian of positive dimension forces positive genus `h¹(X, 𝒪_X) ≠ 0`. -/
theorem h_one_ne_zero (hg : 0 < 𝒥.J.dim) : X.toSFT.X.𝒪.self.h X.toSFT.π 1 ≠ 0 := by
  intro h0
  have h := hg.trans_le 𝒥.dim_le_h_one
  rw [h0] at h
  exact (lt_irrefl _) (by exact_mod_cast h)

/-- The Abel map of `X_L` based at `x₀` into the Picard scheme factors through the Abel–Jacobi
map `𝒥.abelJacobi L x₀`. The Abel map lands in the abelian part of the Picard scheme, an abelian
variety, and sends `x₀` to the origin, so the Albanese property of `𝒥` applies. -/
theorem exists_comp_eq_isAbelMap (L : Type) [Field L] [Algebra K L] (x₀ : X.Point L) :
    ∃ (D : AGp (Sp L)) (M : Lines (X.sftBaseChange L) (PicCore.over D.alg)),
      IsProjective D.alg.π ∧ GeometricallyConnected D.alg.π ∧
      ∃ (r : RepresentsZero (X.sftBaseChange L) ⟨x₀.left, Over.w x₀⟩ D M)
        (φ : PicCore.over (X.sftBaseChange L) ⟶ PicCore.over D.alg)
        (ψ : (𝒥.J.baseChange L).toOver.left ⟶ D.alg.X),
        IsAbelMap r φ ∧ (𝒥.abelJacobi L x₀).left ≫ ψ = φ.left := by
  have : IsIntegral X.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  let y₀ : star L ⟶ X.sftBaseChange L := ⟨x₀.left, Over.w x₀⟩
  obtain ⟨D, M, hprop, hconn, r, φ, hφ⟩ := X.exists_picardAbel_sftBaseChange L y₀
  have : IsProper D.alg.π := hprop.isProper
  have : GeometricallyConnected D.alg.π := hconn
  obtain ⟨C, i, hi⟩ := exists_abPart D
  have := hi.closed
  let Y := X.baseChangeModel L
  have : IsIntegral Y.toOver.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton Y.toOver.hom
  have : IsReduced (X.sftBaseChange L).X := inferInstanceAs (IsReduced Y.toOver.left)
  let φs : X.sftBaseChange L ⟶ D.alg := ⟨φ.left, Over.w φ⟩
  obtain ⟨φ', hφ'⟩ := SFT.exists_lift_of_reduced φs i.alg (by
    rintro _ ⟨x, rfl⟩
    exact hi.surj.surj _)
  have hφ'' : φ'.hom ≫ i.alg.hom = φ.left := congrArg SFT.Hom.hom hφ'
  have h0 : y₀.hom ≫ φ.left = D.zeroHom.hom := IsAbelMap.comp_eq_zeroHom Y hφ
  have h0' : y₀.hom ≫ φ'.hom = C.zeroHom.hom := by
    apply (cancel_mono i.alg.hom).mp
    rw [Category.assoc, hφ'', h0]
    have h := congrArg Sec.hom (map_zero (Sec.map i (s := 𝟙 (Sp L))))
    rw [Sec.map_hom, Sec.zero_sec_hom, Sec.zero_sec_hom, Category.id_comp,
      Category.id_comp] at h
    exact h.symm
  let a : X.baseChange L ⟶ (asTC hi.ab).toOver := Over.homMk φ'.hom φ'.over
  have ha : x₀ ≫ a = η[(asTC hi.ab).toOver] := Over.OverMorphism.ext h0'
  let h := (𝒥.isAlbanese L x₀).lift a ha
  have hfac : (𝒥.abelJacobi L x₀).left ≫ (AbelianVariety.Hom.toOverHom h).left = φ'.hom :=
    congrArg CommaMorphism.left ((𝒥.isAlbanese L x₀).fac a ha)
  refine ⟨D, M, hprop, hconn, r, φ,
    (AbelianVariety.Hom.toOverHom h).left ≫ i.alg.hom, hφ, ?_⟩
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f ↦ f ≫ i.alg.hom) hfac).trans hφ'')

end SectionConjecture.JacobianData
