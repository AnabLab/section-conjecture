import SectionConjecture.PartI.InertiaModel
import SectionConjecture.Standard.EtaleInertia

/-!
# Extending pointed geometric covers at good reduction

A finite Galois `p`-cover of the geometric generic fibre extends to a finite étale cover
of the smooth proper model over the inertia ring when `p` differs from the residue
characteristic. We specify the cover by the stabilizer of a lift of the geometric generic
point. This is the specialization input for draft §5 (`splitglobal.tex` l.103–108).
-/

noncomputable section

namespace SectionConjecture.Standard

open TauCeti AlgebraicGeometry CategoryTheory
open scoped Pointwise

variable {K F : Type} [Field K] [Field F] [Algebra K F]

section InertiaModel

open CategoryTheory.Limits
open scoped GeometricTower

variable {X : SmoothProjCurve K} (W : ValuationSubring (Kbar K F))
  (𝒳 : X.GoodModel (W.comap (algebraMap K (Kbar K F))))

local notation "E" => GeometricTower.base K F
local notation "O₀" => W.comap (algebraMap K (Kbar K F))
local notation "I" => Subgroup.map (Subgroup.subtype (ValuationSubring.decompositionSubgroup K W))
  (ValuationSubring.inertiaSubgroup K W)

/-- The valuation ring of the inertia field in draft §5 (`splitglobal.tex` l.103–108),
viewed as the subring of `W` fixed by inertia. -/
def inertiaRing : Subring W :=
  (IntermediateField.fixedField I).toSubalgebra.toSubring.comap W.subtype

/-- The map from the valuation ring of `K` to the inertia ring in draft §5
(`splitglobal.tex` l.103–108). Inertia fixes the constants in `K`. -/
def inertiaRingMap : O₀ →+* inertiaRing W :=
  (inertiaModelRingMap W).codRestrict (inertiaRing W) fun a =>
    (IntermediateField.fixedField I).algebraMap_mem (a : K)

/-- The map of spectra for the base change in draft §5 (`splitglobal.tex` l.103–108). -/
abbrev inertiaBaseMap : Spec (.of (inertiaRing W)) ⟶ Spec (.of O₀) :=
  Spec.map (CommRingCat.ofHom (inertiaRingMap W))

/-- The good model after base change to the inertia ring in draft §5
(`splitglobal.tex` l.103–108). -/
abbrev strictInertiaModel (𝒳 : X.GoodModel (W.comap (algebraMap K (Kbar K F)))) : Scheme.{0} :=
  pullback 𝒳.sch.hom (inertiaBaseMap W)

/-- The structure morphism of the model over the inertia ring in draft §5
(`splitglobal.tex` l.103–108). -/
abbrev strictInertiaModelProj : strictInertiaModel W 𝒳 ⟶ Spec (.of (inertiaRing W)) :=
  pullback.snd 𝒳.sch.hom (inertiaBaseMap W)

/-- Properness of the model in draft §5 (`splitglobal.tex` l.103–108) survives base change. -/
theorem isProper_strictInertiaModelProj : IsProper (strictInertiaModelProj W 𝒳) := inferInstance

/-- The inclusion of the inertia ring into `W` induces the projection from the model
over the geometric constants in draft §5 (`splitglobal.tex` l.103–108). -/
def inertiaModelToStrict : (inertiaModel W 𝒳).left ⟶ strictInertiaModel W 𝒳 :=
  pullback.lift (pullback.fst 𝒳.sch.hom (Spec.map (CommRingCat.ofHom (inertiaModelRingMap W))))
    ((inertiaModel W 𝒳).hom ≫ Spec.map (CommRingCat.ofHom (inertiaRing W).subtype)) (by
      rw [Category.assoc, inertiaBaseMap, ← Spec.map_comp]
      exact pullback.condition)

variable (ηX : SAV.spec K F ⟶ X.toOver)

/-- The geometric point of the model over the inertia ring induced by the generic point
`ηX` in draft §5 (`splitglobal.tex` l.103–108). -/
def strictInertiaModelPoint : Spec (.of (Ω F)) ⟶ strictInertiaModel W 𝒳 :=
  Spec.map (CommRingCat.ofHom (algebraMap E (Ω F))) ≫
    inertiaModelGenericPoint W 𝒳 ηX ≫ inertiaModelToStrict W 𝒳

/-- The point in draft §5 (`splitglobal.tex` l.103–108) lies over the inclusion of the
inertia ring into `Ω F` through `W`. -/
theorem strictInertiaModelPoint_proj :
    strictInertiaModelPoint W 𝒳 ηX ≫ strictInertiaModelProj W 𝒳 = Spec.map (CommRingCat.ofHom
      ((algebraMap (Kbar K F) (Ω F)).comp (W.subtype.comp (inertiaRing W).subtype))) := by
  rw [strictInertiaModelPoint, strictInertiaModelProj, Category.assoc, Category.assoc,
    inertiaModelToStrict, pullback.lift_snd, inertiaModelGenericPoint_snd_assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  rfl

end InertiaModel

/-- **Standard result.** Prime-to-residue-characteristic specialization for pointed Galois
covers (draft §5, `splitglobal.tex` l.103–108, needs further decomposition).

The flat monomorphism `ηX` identifies `F` with the function field of `X`. The geometric
function field is `F K̄` by `GeometricTower.base_eq_adjoin`. For a normal proper curve,
killing horizontal inertia gives the arithmetic fundamental group `Pi1 K F` (A. Grothendieck,
*SGA 1*, Exp. V, Prop. 8.2). The geometric exact sequence identifies `(pi1Res K F).ker` with
`π₁(X_{K̄})`. Thus `U` determines a connected finite étale Galois cover of `X_{K̄}` with
finite `p`-group of deck transformations.

For nontrivial `W`, the ring `W ∩ K` is a number field DVR and `inertiaRing W` is its strict
henselization inside `W`. Restriction to the closed fibre gives an equivalence on finite
étale covers of the proper model (*SGA 1*, Exp. X, Thm. 2.1 and the Stacks Project,
Lemma 58.9.1, Tag 0BQC). Smoothness and geometric connectedness of the fibres give the
specialization isomorphism on prime-to-residue-characteristic quotients (*SGA 1*, Exp. X,
Thm. 3.8 and Cor. 3.9, see also the Stacks Project, §58.30, Tag 0BUQ, proof of
Theorem 58.30.3, point (1)). Hence the finite quotient by `U` comes from the closed fibre,
and the equivalence lifts its cover to the model. For trivial `W` the model is already
`X_{K̄}` up to the generic fibre isomorphism.

The pullback to `X_{K̄}` identifies the lifts of the geometric generic point equivariantly
for `Gal(Ω F / F K̄)`. The identity coset has stabilizer `U`, giving the equivalence below.

Searched this project, Mathlib, TauCeti, openai/math, `pi1` and the other dependencies.
`pi1` supplies finite étale fibre functors and openai/math has étale cohomology comparison
results. No proof of prime-to-residue-characteristic specialization for covers was found. -/
theorem exists_finiteEtaleModel_of_geometric_p_cover [NumberField K]
    (hF : IsCurveFunctionField K F) (p : ℕ) [Fact p.Prime] (X : SmoothProjCurve K)
    (ηX : SAV.spec K F ⟶ X.toOver) (hflat : Flat ηX.left) (hmono : Mono ηX.left)
    (W : ValuationSubring (Kbar K F)) (hW : ringChar (IsLocalRing.ResidueField W) ≠ p)
    (𝒳 : X.GoodModel (W.comap (algebraMap K (Kbar K F))))
    (U : OpenNormalSubgroup (pi1Res K F).ker)
    (hU : IsPGroup p ((pi1Res K F).ker ⧸ U.toSubgroup)) :
    ∃ (Y : Scheme.{0}) (q : Y ⟶ strictInertiaModel W 𝒳) (_ : IsFinite q) (_ : Etale q)
        (y : Spec (.of (Ω F)) ⟶ Y), y ≫ q = strictInertiaModelPoint W 𝒳 ηX ∧
      ∀ (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ (pi1Res K F).ker),
        galSpec σ ≫ y = y ↔ (⟨(σ : Pi1 K F), hσ⟩ : (pi1Res K F).ker) ∈ U.toSubgroup := by
  sorry

end SectionConjecture.Standard
