import SectionConjecture.LogBound.AbelianPanel.Frame
import OAI.NumberTheory.Transcendence.MixedTate.AV.XDeRham

/-!
# Relative classes of closed one-forms

A form on the target of the attaching map has a canonical lift as a
cochain with zero component on the boundary. For the two-section cell
the cocycle condition on that component is automatic.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Cell Geo Cx

namespace SectionConjecture.LogBound.AbelianPanel

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar

section

variable {C : Type*} [Category* C] (P : Cᵒᵖ ⥤ Cx.{0}) {X Y : Cell C} (f : X ⟶ Y)

/-- Cohomology class of the cochain with zero component on the source. -/
def relativeClass (x : (Y.coh P).E 1) : ((cone f).coh P).H 1 :=
  (cohConeIso P f).inv.H 1 ((fiber (pull P f)).cl (fiber.mk x 0))

lemma relativeClass_cycle [Subsingleton ((X.coh P).E 1)]
    {x : (Y.coh P).E 1} (hx : (Y.coh P).Cycle x) :
    (fiber (pull P f)).Cycle (fiber.mk x 0) :=
  (fiber.cycle_mk ..).mpr ⟨hx, Subsingleton.elim ..⟩

lemma restrict_relativeClass [Subsingleton ((X.coh P).E 1)]
    {x : (Y.coh P).E 1} (hx : (Y.coh P).Cycle x) :
    (pull P (inCone f)).H 1 (relativeClass P f x) = (Y.coh P).cl x := by
  rw [relativeClass, ← cohConeIso_π P f, Cx.Hom.comp_H, AddMonoidHom.comp_apply,
    iso_inv_hom_H_apply, Cx.Hom.H_cl _ (relativeClass_cycle P f hx)]
  rfl

end

variable {A B : Type} [CommRing A] [CommRing B]
    {X : Cell (SchFT A)} {Y : Cell (SchFT B)} {σ : A →+* B}

/-- Take a class of global forms into naive de Rham cohomology. -/
def intoN (X : Cell (SchFT A)) (z : (X.coh (NΓ A)).H 1) : X.HN 1 :=
  (X.cohNat (Ninto A)).H 1 z

lemma intoN_pull (u : Along Y X (Sp.map σ)) (z : (X.coh (NΓ A)).H 1) :
    u.pullN 1 (intoN X z) = intoN Y ((u.pull (NΓbase σ)).H 1 z) :=
  by
    rw [Along.pullN_apply, intoN, intoN, ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
      ← Cx.Hom.comp_H, ← Cx.Hom.comp_H, Along.pull_pre, Along.pull_post, Ninto_base]

lemma intoN_restrict {Z : Cell (SchFT A)} (u : Z ⟶ X) (z : (X.coh (NΓ A)).H 1) :
    pullN 1 u (intoN X z) = intoN Z ((pull (NΓ A) u).H 1 z) :=
  Cx.square_H_apply (cohNat_naturality (Ninto A) u) z

lemma point_degree_one (A : Type) [CommRing A] :
    Subsingleton (((single (SFT.base (Sp A))).coh (NΓ A)).E 1) := by
  let X := SFT.base (Sp A)
  have : Etale X.π := by change Etale (𝟙 _); infer_instance
  have := NΓ_subsingleton_high X (i := 1) (fun _ => by simp [X.π.rdim_of_etale])
  let e := cohSingleIso (NΓ A) X
  exact Function.Injective.subsingleton (f := e.hom.f 1)
    (Function.LeftInverse.injective (g := e.inv.f 1) (by intro x; simp))

end SectionConjecture.LogBound.AbelianPanel
