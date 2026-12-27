import SectionConjecture.LogBound.AbelianPanel.RelativeForms

/-!
# Pullback of a relative one-form with zero boundary component

A change of base preserves the zero boundary component. On a field fibre
the class pulled back from the marked pair agrees with the class on the
cone of the formal difference of the two sections.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Cell Geo Cx

namespace SectionConjecture.LogBound.AbelianPanel

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar

section

variable {S T : Scheme.{0}} {u : S ⟶ T} {P : (SFT S)ᵒᵖ ⥤ Cx.{0}} {Q : (SFT T)ᵒᵖ ⥤ Cx.{0}}
    {A X : Cell (SFT S)} {B Y : Cell (SFT T)} {f : A ⟶ X} {g : B ⟶ Y}
    {i : Along A B u} {j : Along X Y u}

/-- The zero second component in the cone complex is preserved by base change. -/
lemma pull_relativeClass (α : NatX Q ((SFT.baseChangeFunctor u).op ⋙ P))
    (e : i.Comm j f g) [Subsingleton ((B.coh Q).E 1)]
    {x : (Y.coh Q).E 1} (hx : (Y.coh Q).Cycle x) :
    ((Along.cone f g i j e).pull α).H 1 (relativeClass Q g x) =
      relativeClass P f ((j.pull α).f 1 x) := by
  apply (iso_qiso (cohConeIso P f) 1).1
  rw [relativeClass, relativeClass, square_H_apply (Along.pull_cone α e),
    iso_inv_hom_H_apply, iso_inv_hom_H_apply, Cx.Hom.H_cl _ (relativeClass_cycle Q g hx)]
  apply congrArg
  apply fiber.ext
  · rfl
  · rw [fiber.snd_map, fiber.snd_mk, fiber.snd_mk, map_zero]

end

section

variable {K L : Type} [CommRing K] [CommRing L] {σ : K →+* L}
    {A X : Cell (SchFT L)} {B Y : Cell (SchFT K)} {f : A ⟶ X} {g : B ⟶ Y}
    {i : Along A B (Sp.map σ)} {j : Along X Y (Sp.map σ)}

/-- Pullback of the naive de Rham class along a square of attaching maps. -/
lemma pullN_relativeClass (e : i.Comm j f g) [Subsingleton ((B.coh (NΓ K)).E 1)]
    {x : (Y.coh (NΓ K)).E 1} (hx : (Y.coh (NΓ K)).Cycle x) :
    (Along.cone f g i j e).pullN 1 (intoN _ (relativeClass (NΓ K) g x)) =
      intoN _ (relativeClass (NΓ L) f ((j.pull (NΓbase σ)).f 1 x)) := by
  rw [intoN_pull, pull_relativeClass _ e hx]

end

section

variable {K L : Type} [CommRing K] [CommRing L] {σ : K →+* L}
    {X : SchFT L} {Y : SchFT K} {A : Cell (SchFT L)} {B : Cell (SchFT K)}
    {f : A ⟶ single X} {g : B ⟶ single Y} {i : Along A B (Sp.map σ)}

/-- Single-cell coordinates of a global one-form under pullback. -/
lemma pull_single_cochain (v : X.X ⟶ Y.X) (hv : v ≫ Y.π = X.π ≫ Sp.map σ)
    (x : ((NΓ K).obj (op Y)).E 1) :
    ((Along.single _ v hv).pull (NΓbase σ)).f 1 ((cohSingleIso (NΓ K) Y).inv.f 1 x) =
      (cohSingleIso (NΓ L) X).inv.f 1 ((Along.pullObj (NΓbase σ) v hv).f 1 x) := by
  apply (iso_bijective (cohSingleIso (NΓ L) X) 1).1
  rw [iso_inv_hom_apply, square_f_apply (Along.pull_single (NΓbase σ) v hv),
    iso_inv_hom_apply]

/-- Compute the new representative under base change of a single scheme. -/
lemma pullN_relative_single (v : X.X ⟶ Y.X) (hv : v ≫ Y.π = X.π ≫ Sp.map σ)
    (e : i.Comm (Along.single _ v hv) f g) [Subsingleton ((B.coh (NΓ K)).E 1)]
    {x : ((NΓ K).obj (op Y)).E 1} (hx : ((NΓ K).obj (op Y)).Cycle x) :
    (Along.cone f g i (Along.single _ v hv) e).pullN 1
        (intoN _ (relativeClass (NΓ K) g ((cohSingleIso (NΓ K) Y).inv.f 1 x))) =
      intoN _ (relativeClass (NΓ L) f ((cohSingleIso (NΓ L) X).inv.f 1
        ((Along.pullObj (NΓbase σ) v hv).f 1 x))) := by
  rw [pullN_relativeClass e (hx.map (cohSingleIso (NΓ K) Y).inv), pull_single_cochain]

end

section

variable {K : Type} [Field K] {X D : SchFT K} {A : Cell (SchFT K)}
    {f : A ⟶ single X} {g : D ⟶ X} {i : A ⟶ single D}

/-- Compare with the class of a form on a marked pair. The upper map is arbitrary
as long as the square commutes, including the difference of the two inclusions. -/
lemma pullD_pairForm_zero (e : i ≫ singleMap g = f ≫ 𝟙 _)
    {x : ((NΓ K).obj (op X)).E 1} (hx : PairFormCycle g x 0) :
    pullD 1 (coneMap f (singleMap g) i (𝟙 _) e) (pairForm g 1 x 0) =
      (cone f).fromN 1 (intoN _ (relativeClass (NΓ K) f
        ((cohSingleIso (NΓ K) X).inv.f 1 x))) := by
  rw [intoN, ← fromForms_eq, pairForm, pullD_fromForms]
  apply congrArg
  apply (iso_qiso (cohConeIso (NΓ K) f) 1).1
  rw [relativeClass, iso_inv_hom_H_apply, square_H_apply (cohConeIso_naturality _ _ _ _ _ _),
    cohPairIso, Iso.trans_inv, Cx.comp_H, AddMonoidHom.comp_apply, iso_inv_hom_H_apply,
    Cx.Hom.H_cl _ hx.cycle_mk, Cx.Hom.H_cl _ (hx.cycle_mk.map _)]
  apply congrArg
  apply fiber.ext
  · rw [fiber.fst_map, fiber.mapIso_inv, fiber.fst_map, fiber.fst_mk, fiber.fst_mk, pull_id]
    rfl
  · rw [fiber.snd_map, fiber.mapIso_inv, fiber.snd_map, fiber.snd_mk, fiber.snd_mk,
      map_zero, map_zero]

/-- A logarithmic one-form with zero boundary component lies in the first
Hodge step after pulling back from the pair. -/
lemma relativeClass_mem_FD (e : i ≫ singleMap g = f ≫ 𝟙 _)
    {x : ((NΓ K).obj (op X)).E 1} (hx : PairFormCycle g x 0) (h : X.ExtendsLog x) :
    (cone f).fromN 1 (intoN _ (relativeClass (NΓ K) f
      ((cohSingleIso (NΓ K) X).inv.f 1 x))) ∈ (cone f).FD 1 1 := by
  have := Geo.LogGammaInj.assembled
  rw [← pullD_pairForm_zero e hx]
  exact pullD_mem_FD _ (pairForm_mem_FD h hx)

/-- For a projective target and étale markers the zero component lift of
every closed global one-form belongs to the first Hodge step. -/
lemma projective_relativeClass_mem_FD [IsProjective X.π] [Etale D.π]
    (s : K →+* ℂ) (e : i ≫ singleMap g = f ≫ 𝟙 _)
    {x : ((NΓ K).obj (op X)).E 1} (hx : ((NΓ K).obj (op X)).Cycle x) :
    (cone f).fromN 1 (intoN _ (relativeClass (NΓ K) f
      ((cohSingleIso (NΓ K) X).inv.f 1 x))) ∈ (cone f).FD 1 1 := by
  have := Geo.Extraction.assembled
  exact relativeClass_mem_FD e (pairFormCycle_one g hx) (SFT.extendsLog_of_projective s X x)

end

section

variable {R A K : Type} [CommRing R] [CommRing A] [Field K]
    {σ : R →+* A} {τ : A →+* K} {ρ : R →+* K}
    {X : SchFT K} {Y : SchFT A} {Z : SchFT R}
    {U : Cell (SchFT K)} {V : Cell (SchFT A)}
    {f : U ⟶ single X} {g : V ⟶ single Y} {i : Along U V (Sp.map τ)}

/-- Pulling a cochain first to the family, then to a fibre agrees with
pullback under the composite map of bases. -/
lemma pull_form_comp (v : X.X ⟶ Y.X) (hv : v ≫ Y.π = X.π ≫ Sp.map τ)
    (w : Y.X ⟶ Z.X) (hw : w ≫ Z.π = Y.π ≫ Sp.map σ) (hc : τ.comp σ = ρ)
    (h : (v ≫ w) ≫ Z.π = X.π ≫ Sp.map ρ) (x : ((NΓ R).obj (op Z)).E 1) :
    ((Along.single _ v hv).pull (NΓbase τ)).f 1
        (((Along.single _ w hw).pull (NΓbase σ)).f 1 ((cohSingleIso (NΓ R) Z).inv.f 1 x)) =
      (cohSingleIso (NΓ K) X).inv.f 1 ((Along.pullObj (NΓbase ρ) (v ≫ w) h).f 1 x) := by
  subst ρ
  have e := Along.pull_comp' (Along.single _ v hv) (Along.single _ w hw) _
    (Sp.map_comp τ σ).symm (NΓbase τ) (NΓbase σ) (NΓbase (τ.comp σ)) (naiveBase_comp _ σ τ)
  rw [Along.single_comp'] at e
  rw [← pull_single_cochain _ h, e]
  rfl

/-- Specializing the relative lift of a ground form in two stages
recovers a single pullback on the field fibre. -/
lemma pullN_relative_comp (v : X.X ⟶ Y.X) (hv : v ≫ Y.π = X.π ≫ Sp.map τ)
    (w : Y.X ⟶ Z.X) (hw : w ≫ Z.π = Y.π ≫ Sp.map σ) (hc : τ.comp σ = ρ)
    (h : (v ≫ w) ≫ Z.π = X.π ≫ Sp.map ρ)
    (e : i.Comm (Along.single _ v hv) f g) [Subsingleton ((V.coh (NΓ A)).E 1)]
    {x : ((NΓ R).obj (op Z)).E 1} (hx : ((NΓ R).obj (op Z)).Cycle x) :
    (Along.cone f g i (Along.single _ v hv) e).pullN 1
        (intoN _ (relativeClass (NΓ A) g
          (((Along.single _ w hw).pull (NΓbase σ)).f 1 ((cohSingleIso (NΓ R) Z).inv.f 1 x)))) =
      intoN _ (relativeClass (NΓ K) f ((cohSingleIso (NΓ K) X).inv.f 1
        ((Along.pullObj (NΓbase ρ) (v ≫ w) h).f 1 x))) := by
  rw [pullN_relativeClass e ((hx.map (cohSingleIso (NΓ R) Z).inv).map
    ((Along.single _ w hw).pull (NΓbase σ))), pull_form_comp v hv w hw hc h]

end

end SectionConjecture.LogBound.AbelianPanel
