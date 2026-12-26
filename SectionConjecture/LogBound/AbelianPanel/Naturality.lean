import SectionConjecture.LogBound.AbelianPanel.Invariant
import SectionConjecture.LogBound.AbelianPanel.Calibration
import SectionConjecture.LogBound.AbelianPanel.Transport
import SectionConjecture.LogBound.AbelianPanel.FormTransport

/-!
# Naturality of the relative invariant class
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence Cell Cx Module Geo
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems

namespace SectionConjecture.LogBound.AbelianPanel

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms

section

variable {C : Type*} [Category* C] {P : Cᵒᵖ ⥤ Cx.{0}}
    {A X B Y : Cell C} {f : A ⟶ X} {g : B ⟶ Y} {i : A ⟶ B} {j : X ⟶ Y}

/-- A commutative square preserves the zero boundary component of a form. -/
lemma relativeClass_square (e : i ≫ g = f ≫ j) [Subsingleton ((B.coh P).E 1)]
    {w : (Y.coh P).E 1} (hw : (Y.coh P).Cycle w) :
    (pull P (coneMap f g i j e)).H 1 (relativeClass P g w) =
      relativeClass P f ((pull P j).f 1 w) := by
  apply (iso_qiso (cohConeIso P f) 1).1
  rw [relativeClass, relativeClass, square_H_apply (cohConeIso_naturality _ _ _ _ _ e),
    iso_inv_hom_H_apply, iso_inv_hom_H_apply, Cx.Hom.H_cl _ (relativeClass_cycle P g hw)]
  apply congrArg
  apply fiber.ext
  · rfl
  · rw [fiber.snd_map, fiber.snd_mk, fiber.snd_mk, map_zero]

end

variable {H : Hall} {T G : AGp (Sp H.E)} (p : T ⟶ G) (φ : Dual H.E G.ratLie)

lemma pull_invariantCochain :
    (pull (NΓ H.E) (singleMap p.alg)).f 1 (invariantCochain φ) =
      invariantCochain (φ.comp (p.d _)) := by
  apply (iso_bijective (cohSingleIso (NΓ H.E) T.alg) 1).1
  have e := cohSingleIso_naturality (NΓ H.E) p.alg
  rw [Cx.comp_eq, Cx.comp_eq] at e
  rw [invariantCochain, invariantCochain, square_f_apply e, iso_inv_hom_apply,
    iso_inv_hom_apply, AGp.map_invariantForm]

private lemma pull_hall_cochain :
    (pull (NΓ H.A) (singleMap (p.alg.baseChange (toE H)))).f 1
        (((Along.singleCart (G.alg.cart (toE H))).pull (NΓbase (algebraMap H.E H.A))).f 1
          (invariantCochain φ)) =
      ((Along.singleCart (T.alg.cart (toE H))).pull (NΓbase (algebraMap H.E H.A))).f 1
        (invariantCochain (φ.comp (p.d _))) := by
  have h := Along.comm_singleCart (SFT.comm_baseChange p.alg (toE H))
  rw [square_f_apply (h.pull (P := NΓ H.A) (Q := NΓ H.E)
    (NΓbase (algebraMap H.E H.A))), pull_invariantCochain]

/-- Relative invariant classes pull back by the dual differential. -/
lemma pull_relativeInvariant (Z : T.pt (Sp.pt (algebraMap H.E H.A))) :
    pullN 1 (onSections (section_zero p) (section_map p Z)) (relativeInvariant φ (p.pt _ Z)) =
      relativeInvariant (φ.comp (p.d _)) Z := by
  have := point_degree_one H.A
  let q := (Along.singleCart (G.alg.cart (toE H))).pull (NΓbase (algebraMap H.E H.A))
  have e := difference_square (section_zero p) (section_map p Z)
  rw [relativeInvariant, relativeInvariant, intoN_restrict, onSections,
    relativeClass_square e ((invariantCochain_cycle φ).map q), pull_hall_cochain]

end SectionConjecture.LogBound.AbelianPanel
