import SectionConjecture.LogBound.AbelianPanel.RelativeForms

/-!
# Relative invariant forms on the auxiliary group
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Cell Module Geo
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems

namespace SectionConjecture.LogBound.AbelianPanel

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms

variable {H : Hall} {G : AGp (Sp H.E)} (ℓ : Dual H.E G.ratLie)

/-- An invariant differential as a cochain over the field of definition. -/
def invariantCochain : ((single G.alg).coh (NΓ H.E)).E 1 :=
  (cohSingleIso (NΓ H.E) G.alg).inv.f 1 (G.invariantForm ℓ)

lemma invariantCochain_cycle :
    ((single G.alg).coh (NΓ H.E)).Cycle (invariantCochain ℓ) :=
  (G.cycle_invariantForm ℓ).map _

/-- Naive class of the invariant form before pullback to the Hall. -/
def invariantN : (single G.alg).HN 1 :=
  intoN _ (((single G.alg).coh (NΓ H.E)).cl (invariantCochain ℓ))

lemma fromN_invariantN :
    (single G.alg).fromN 1 (invariantN ℓ) = G.invariantD ℓ := by
  rw [invariantN, intoN, ← fromForms_eq, AGp.invariantD_apply, SFT.formsD_eq,
    Cx.Hom.H_cl _ (G.cycle_invariantForm ℓ)]
  rfl

variable (Y : G.pt (Sp.pt (algebraMap H.E H.A)))

/-- Take the zero boundary component on the auxiliary group. -/
def relativeInvariant : (relative Y).HN 1 :=
  intoN _ (relativeClass (NΓ H.A) (difference (sectionOf G 0) (sectionOf G Y))
    (((Along.singleCart (G.alg.cart (toE H))).pull (NΓbase (algebraMap H.E H.A))).f 1
      (invariantCochain ℓ)))

lemma restrict_relativeInvariant :
    restrictN (sectionOf G 0) (sectionOf G Y) (relativeInvariant ℓ Y) =
      (Along.singleCart (G.alg.cart (Sp.map (algebraMap H.E H.A)))).pullN 1 (invariantN ℓ) := by
  have := point_degree_one H.A
  let p := (Along.singleCart (G.alg.cart (toE H))).pull (NΓbase (algebraMap H.E H.A))
  change pullN 1 (inCone (difference (sectionOf G 0) (sectionOf G Y))) _ = _
  rw [relativeInvariant, intoN_restrict, invariantN, intoN_pull,
    Cx.Hom.H_cl _ (invariantCochain_cycle ℓ), restrict_relativeClass _ _ ((invariantCochain_cycle ℓ).map p)]

end SectionConjecture.LogBound.AbelianPanel
