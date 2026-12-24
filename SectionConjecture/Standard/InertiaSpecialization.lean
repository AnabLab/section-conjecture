import SectionConjecture.PartI.ArithmeticGroups
import SectionConjecture.AbelianVarieties.GoodReduction

/-!
# Specialization of the geometric pro-`p` fundamental group over inertia

For `outerGK_inertia` (draft §5, splitglobal.tex l.103–108, "Outside `S` this outer action is
unramified by prime-to-residue-characteristic specialization [SGA 1, Exp. X]").

Let `W` be a place of `K̄` with residue characteristic `ℓ ≠ p`, at which the curve `X` with
function field `F` has a smooth proper model `𝒳`. The preimage in `π₁(X)` of the inertia group
`I_W ≤ G_K` (`inertiaPreimage`) is `π₁(X_{K^{sh}})`, where `K^{sh} = K̄^{I_W}` is the fraction
field of the strict henselization of `W ∩ K`. Specialization maps it to `π₁(𝒳_{s̄})`, and on
maximal pro-`p` quotients the specialization map `Δ_X = π₁(X_{K̄}) → π₁(𝒳_{s̄})` is an
isomorphism. The composite is a retraction of `inertiaPreimage` onto `Δ`.

Searched Mathlib, TauCeti and openai/math: none has étale fundamental groups of schemes, the
specialization map, or the Galois description of `π₁` of a model.
-/

noncomputable section

namespace SectionConjecture.Standard

open TauCeti AlgebraicGeometry CategoryTheory

variable {K F : Type} [Field K] [Field F] [Algebra K F]

variable (K F) in
/-- The preimage in `π₁(X)` of the inertia group of the place `W` of `K̄`: the arithmetic
fundamental group of `X` over the fixed field of the inertia group. -/
def inertiaPreimage (W : ValuationSubring (Kbar K F)) : Subgroup (Pi1 K F) :=
  ((ValuationSubring.inertiaSubgroup K W).map (W.decompositionSubgroup K).subtype).comap
    (pi1Res K F)

theorem ker_pi1Res_le_inertiaPreimage (W : ValuationSubring (Kbar K F)) :
    (pi1Res K F).ker ≤ inertiaPreimage K F W := fun x hx => by
  rw [inertiaPreimage, Subgroup.mem_comap, MonoidHom.mem_ker.mp hx]
  exact one_mem _

/-- **Standard result.** The geometric pro-`p` fundamental group retracts from the
fundamental group over the strict henselization, at a place of good reduction of residue
characteristic `ℓ ≠ p`. With `𝒳` a smooth proper model of `X` over `O = W ∩ K` and
`K^{sh} = K̄^{I_W}`, the retraction is the composite
`π₁(X_{K^{sh}}) → π₁(𝒳_{O^{sh}}) ≅ π₁(𝒳_{s̄}) → π₁(𝒳_{s̄})^{(p)} ≅ Δ`:
* A. Grothendieck, *SGA 1*, Exp. X, Thm 2.1 and Cor 2.2: for `𝒳` proper over a complete
  local ring with algebraically closed residue field, `π₁(𝒳_{s̄}) → π₁(𝒳)` is an isomorphism
  (pass from `O^{sh}` to its completion, which has the same Galois theory);
* *SGA 1*, Exp. X, Thm 3.8 and Cor 3.9: for `𝒳` proper and smooth with geometrically connected
  fibres, the specialization map `π₁(X_{K̄}) → π₁(𝒳_{s̄})` is surjective and an isomorphism on
  maximal prime-to-`ℓ` quotients, hence on maximal pro-`p` quotients;
* *SGA 1*, Exp. V, Prop. 8.2: `π₁` of the normal scheme `X_{K^{sh}}` is the Galois group of
  the maximal unramified extension of its function field `F K^{sh}`, here `inertiaPreimage`.

On `Δ_X` the retraction is the quotient map `Δ_X → Δ`. Here `X` is a model of `F`, with `ηX`
the inclusion of its generic point. When `W` is the trivial valuation the inertia group is
trivial and the retraction is `geomProPMk`. -/
theorem exists_retraction_inertiaPreimage [NumberField K] (hF : IsCurveFunctionField K F)
    (p : ℕ) [Fact p.Prime] (X : SmoothProjCurve K) (ηX : SAV.spec K F ⟶ X.toOver)
    (hflat : Flat ηX.left) (hmono : Mono ηX.left) (W : ValuationSubring (Kbar K F))
    (hW : ringChar (IsLocalRing.ResidueField W) ≠ p)
    (hgood : X.HasGoodReduction (W.comap (algebraMap K (Kbar K F)))) :
    ∃ r : inertiaPreimage K F W →* GeomProP K F p, Continuous r ∧
      ∀ d : (pi1Res K F).ker,
        r (Subgroup.inclusion (ker_pi1Res_le_inertiaPreimage W) d) = geomProPMk K F p d := by
  sorry

end SectionConjecture.Standard
