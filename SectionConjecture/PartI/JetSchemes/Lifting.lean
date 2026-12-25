import SectionConjecture.PartI.JetSchemes.SpecialFibre
import SectionConjecture.PartI.JetSchemes.RelativeWitt
import SectionConjecture.Standard.InfinitesimalLifting.Pushout

local notation "𝔽ₐ(" q ")" => AlgebraicClosure (ZMod q)

noncomputable section
namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory Limits
variable (p : ℕ) [Fact p.Prime] {O : Type} [CommRing O]

/-- The residue field acts on Witt vectors modulo p over any algebra over it. -/
def wittModBase (R : Type) [CommRing R] [Algebra 𝔽ₐ(p) R] : 𝔽ₐ(p) →+* wittMod p R :=
  (wittModMap p (algebraMap 𝔽ₐ(p) R)).comp (wittModEquiv p 𝔽ₐ(p)).symm.toRingHom

/-- The structure map through the Witt lift factors through the residue field modulo p. -/
theorem wittModBase_comp (θ : O →+* WittVector p 𝔽ₐ(p)) (R : Type) [CommRing R] [Algebra 𝔽ₐ(p) R] :
    (wittModBase p R).comp (WittVector.constantCoeff.comp θ) =
      (wittModMk p R).comp (wittBase p θ R) := by
  apply RingHom.ext
  intro a
  let w := WittVector.truncate 2 (θ a)
  have he : WittVector.constantCoeff (θ a) = wittModEquiv p 𝔽ₐ(p) (wittModMk p 𝔽ₐ(p) w) :=
    (wittModRed_mk p 𝔽ₐ(p) w).symm
  change wittModMap p _ ((wittModEquiv p 𝔽ₐ(p)).symm (WittVector.constantCoeff (θ a))) = _
  rw [he, RingEquiv.symm_apply_apply, wittModMap_mk,
    show w = WittVector.truncate 2 (θ a) from rfl, truncatedWittMap_truncate]
  rfl

/-- Change of coefficients is linear over the residue field. -/
theorem wittModMap_comp_base {R S : Type} [CommRing R] [CommRing S] [Algebra 𝔽ₐ(p) R]
    [Algebra 𝔽ₐ(p) S] (f : R →ₐ[𝔽ₐ(p)] S) :
    (wittModMap p f.toRingHom).comp (wittModBase p R) = wittModBase p S := by
  have hc : f.toRingHom.comp (algebraMap 𝔽ₐ(p) R) = algebraMap 𝔽ₐ(p) S := RingHom.ext f.commutes
  rw [wittModBase, ← RingHom.comp_assoc, wittModMap_comp, hc]
  rfl

/-- Reduction preserves the residue field action. -/
theorem wittModRed_comp_base (R : Type) [CommRing R] [Algebra 𝔽ₐ(p) R] [CharP R p] :
    (wittModRed p R).comp (wittModBase p R) = algebraMap 𝔽ₐ(p) R := by
  rw [wittModBase, ← RingHom.comp_assoc, wittModRed_map]
  apply RingHom.ext
  intro a
  exact congrArg (algebraMap 𝔽ₐ(p) R) ((wittModEquiv p 𝔽ₐ(p)).apply_symm_apply a)

end SectionConjecture.LocalCover
end

/-!
# Lifting a point of the special fibre from a jet over a cover

A Witt lift over S whose first coordinate is defined over R gives a point
over the pullback ring R ×[S] W₂(S), by the pushout along Spec S → Spec W₂(S).
Reduction of this ring modulo p then supplies a point of the special fibre.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace SectionConjecture.LocalCover

noncomputable section
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O]
  {R S T U : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]


namespace RelWitt

variable (p) (i : R →+* S) [CharP S p]

/-- Gluing a Witt point and its reduction viewed over a smaller ring. -/
theorem pushout :
    IsPushout (Spec.map (CommRingCat.ofHom i)) (Spec.map (CommRingCat.ofHom (wittZero p S)))
      (Spec.map (CommRingCat.ofHom (fst p i))) (Spec.map (CommRingCat.ofHom (snd p i))) :=
  Standard.isPushout_specMap_of_ringPullback _ _ _ _ (compat p i) (isPullback p i)
    (fun s ↦ ⟨truncatedTeichmuller p S s, wittZero_apply p _⟩)
    (fun _ _ ↦ wittZero_mul_eq_zero p (CharP.cast_eq_zero S p))

end RelWitt

namespace JetScheme

open RelWitt
variable {θ : O →+* WittVector p 𝔽ₐ(p)} {𝒵 : Over (Spec (.of O))} (J : JetScheme p θ 𝒵)
  [Algebra 𝔽ₐ(p) R] [Algebra 𝔽ₐ(p) S]
  (i : R →ₐ[𝔽ₐ(p)] S) (x : SAV.spec 𝔽ₐ(p) R ⟶ jetSpecialFibre p θ 𝒵) (b : SAV.spec 𝔽ₐ(p) S ⟶ J.sch)
  (hb : b ≫ J.specialReduction = SAV.specMap i ≫ x)

local notation "π" => pullback.fst 𝒵.hom
  (Spec.map (CommRingCat.ofHom (WittVector.constantCoeff.comp θ)))

include hb in
/-- The jet and the point on the base curve agree on the reduction. -/
theorem compat_relLift :
    Spec.map (CommRingCat.ofHom i.toRingHom) ≫ x.left ≫ π =
      Spec.map (CommRingCat.ofHom (wittZero p S)) ≫ (J.equiv S b).left := by
  erw [← J.reduction_apply, ← J.specialReduction_fst,
    ← Category.assoc b.left, ← Over.comp_left, hb, Over.comp_left, Category.assoc]
  rfl

variable [CharP S p]

/-- A point of the model on the pullback ring. -/
def relLift : Spec (.of (ring p i.toRingHom)) ⟶ 𝒵.left :=
  (RelWitt.pushout p i.toRingHom).desc (x.left ≫ π) (J.equiv S b).left (J.compat_relLift i x b hb)

/-- Restriction to the smaller ring recovers the original point. -/
theorem relLift_fst :
    Spec.map (CommRingCat.ofHom (fst p i.toRingHom)) ≫ J.relLift i x b hb = x.left ≫ π :=
  (RelWitt.pushout p i.toRingHom).inl_desc _ _ _

/-- Restriction to Witt vectors recovers the given jet. -/
theorem relLift_snd :
    Spec.map (CommRingCat.ofHom (snd p i.toRingHom)) ≫ J.relLift i x b hb = (J.equiv S b).left :=
  (RelWitt.pushout p i.toRingHom).inr_desc _ _ _

/-- The lift respects the structure map of the model. -/
theorem relLift_comp_hom :
    J.relLift i x b hb ≫ 𝒵.hom =
      Spec.map (CommRingCat.ofHom ((diag p i.toRingHom).comp (wittBase p θ R))) := by
  apply (RelWitt.pushout p i.toRingHom).hom_ext
  · erw [← Category.assoc, relLift_fst, Category.assoc, pullback.condition, ← Category.assoc]
    change (x.left ≫ (jetSpecialFibre p θ 𝒵).hom) ≫ _ = _
    rw [Over.w]
    change Spec.map (CommRingCat.ofHom (algebraMap 𝔽ₐ(p) R)) ≫ _ = _
    have h : (algebraMap 𝔽ₐ(p) R).comp (WittVector.constantCoeff.comp θ) =
        (fst p i.toRingHom).comp ((diag p i.toRingHom).comp (wittBase p θ R)) := by
      change _ = (wittZero p R).comp (wittBase p θ R)
      ext a
      simp [wittBase, WittVector.coeff_truncate, WittVector.map_coeff]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, h]
  · rw [← Category.assoc, relLift_snd, Over.w]
    change Spec.map (CommRingCat.ofHom (wittBase p θ S)) = _
    have h : wittBase p θ S =
        (snd p i.toRingHom).comp ((diag p i.toRingHom).comp (wittBase p θ R)) := by
      apply RingHom.ext
      intro a
      change wittBase p θ S a = truncatedWittMap p i.toRingHom (wittBase p θ R a)
      apply TruncatedWittVector.ext
      intro l
      rw [truncatedWittMap_coeff]
      simp only [wittBase, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

/-- The induced point of the special fibre over relative Witt vectors modulo p. -/
def relLiftMod : Spec (.of (modP p i.toRingHom)) ⟶ (jetSpecialFibre p θ 𝒵).left :=
  pullback.lift (f := 𝒵.hom) (g := Spec.map (CommRingCat.ofHom (WittVector.constantCoeff.comp θ)))
    (Spec.map (CommRingCat.ofHom (RelWitt.mk p i.toRingHom)) ≫ J.relLift i x b hb)
    (Spec.map (CommRingCat.ofHom ((diagMod p i.toRingHom).comp (wittModBase p R)))) (by
      rw [Category.assoc, relLift_comp_hom, ← Spec.map_comp, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, RingHom.comp_assoc,
        wittModBase_comp]
      rfl)

/-- The induced point reduces to the original point of the special fibre. -/
theorem relLiftMod_red [CharP R p] :
    Spec.map (CommRingCat.ofHom (red p i.toRingHom)) ≫ J.relLiftMod i x b hb = x.left := by
  apply pullback.hom_ext (f := 𝒵.hom)
    (g := Spec.map (CommRingCat.ofHom (WittVector.constantCoeff.comp θ)))
  · erw [Category.assoc, relLiftMod, pullback.lift_fst, ← Category.assoc, ← Spec.map_comp]
    exact J.relLift_fst i x b hb
  · erw [Category.assoc, relLiftMod, pullback.lift_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← RingHom.comp_assoc, red_diagMod, wittModRed_comp_base]
    exact (Over.w x).symm

variable [Algebra 𝔽ₐ(p) T] [Algebra 𝔽ₐ(p) U] [CharP U p]
  (j : T →ₐ[𝔽ₐ(p)] U) (y : SAV.spec 𝔽ₐ(p) T ⟶ jetSpecialFibre p θ 𝒵) (c : SAV.spec 𝔽ₐ(p) U ⟶ J.sch)
  (hc : c ≫ J.specialReduction = SAV.specMap j ≫ y) (f : R →ₐ[𝔽ₐ(p)] T) (g : S →ₐ[𝔽ₐ(p)] U)
  (h : g.toRingHom.comp i.toRingHom = j.toRingHom.comp f.toRingHom)
  (hy : SAV.specMap f ≫ x = y) (hbc : SAV.specMap g ≫ b = c)

set_option maxHeartbeats 400000 in
include hy hbc in
/-- The lift is natural for compatible changes of both coefficient rings. -/
theorem relLift_natural :
    Spec.map (CommRingCat.ofHom (RelWitt.map p i.toRingHom j.toRingHom
      f.toRingHom g.toRingHom h)) ≫ J.relLift i x b hb = J.relLift j y c hc := by
  apply (RelWitt.pushout p j.toRingHom).hom_ext
  · rw [relLift_fst, ← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (fst p i.toRingHom) ≫ CommRingCat.ofHom f.toRingHom) ≫ _ = _
    rw [Spec.map_comp, Category.assoc, relLift_fst]
    have he := congrArg (fun z : SAV.spec 𝔽ₐ(p) T ⟶
      jetSpecialFibre p θ 𝒵 ↦ z.left ≫ π) hy
    dsimp only [Over.comp_left] at he
    erw [Category.assoc] at he
    exact he
  · rw [relLift_snd, ← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (snd p i.toRingHom) ≫
      CommRingCat.ofHom (truncatedWittMap p g.toRingHom)) ≫ _ = _
    rw [Spec.map_comp, Category.assoc, relLift_snd, ← hbc]
    exact (congrArg Over.Hom.left (J.equiv_naturality g b)).symm

set_option maxHeartbeats 400000 in
include hy hbc in
/-- Naturality on reducing the relative lift modulo p. -/
theorem relLiftMod_natural :
    Spec.map (CommRingCat.ofHom (mapMod p i.toRingHom j.toRingHom
      f.toRingHom g.toRingHom h)) ≫ J.relLiftMod i x b hb = J.relLiftMod j y c hc := by
  apply pullback.hom_ext (f := 𝒵.hom)
    (g := Spec.map (CommRingCat.ofHom (WittVector.constantCoeff.comp θ)))
  · erw [Category.assoc, relLiftMod, relLiftMod, pullback.lift_fst, pullback.lift_fst,
      ← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (RelWitt.map p i.toRingHom j.toRingHom
      f.toRingHom g.toRingHom h) ≫ CommRingCat.ofHom (RelWitt.mk p j.toRingHom)) ≫ _ = _
    rw [Spec.map_comp, Category.assoc, J.relLift_natural i x b hb j y c hc f g h hy hbc]
  · erw [Category.assoc, relLiftMod, relLiftMod, pullback.lift_snd, pullback.lift_snd,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← RingHom.comp_assoc, mapMod_diagMod,
      RingHom.comp_assoc, wittModMap_comp_base]

end JetScheme
end
end SectionConjecture.LocalCover
