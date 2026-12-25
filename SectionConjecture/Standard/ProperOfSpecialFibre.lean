import SectionConjecture.Standard.EulerSpecialFibre
import SectionConjecture.Standard.ProperOverDVR
import SectionConjecture.Standard.RelativePicFunctor
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler

/-!
# Two facts about schemes over a discrete valuation ring (N3, N4 of the split of S1)

* N3 `isProper_of_isProper_specialFibre`: a separated scheme of finite type with a section and
  geometrically connected fibres is proper if its special fibre is. In the split of S1 (#1977) it
  makes the relative `Pic⁰` of the normal model an abelian scheme, once its special fibre is
  `∏ J(C_i)`.
* N4 `euler_specialFibre_eq`: the Euler characteristic of `𝒪` is the same on the two fibres of a
  proper flat scheme. In the split of S1 it gives `h¹(𝒪) = g` on the special fibre of the normal
  model; it also gives #1031 part 3.
-/

noncomputable section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- **Standard result.** (N3 of the split of S1, #1977.) Let `R` be a discrete valuation ring and
`𝒳` a separated scheme of finite type over `R` with geometrically connected fibres and a section
`s`. If the special fibre, base changed along some `φ : R → κ` to a field with `ker φ` the maximal
ideal, is proper, then `𝒳` is proper over `R`.

Proof in the literature. Over the completion `R̂`, the special fibre is open and closed in itself
and proper, so it is the closed fibre of an open and closed subscheme `𝒴 ⊆ 𝒳_{R̂}` proper over `R̂`:
A. Grothendieck, J. Dieudonné, EGA III, Proposition 5.5.1 and Corollaire 5.5.2. `𝒴` contains the
section, so it meets the connected generic fibre in a nonempty open and closed subset, hence
contains it, and `𝒴 = 𝒳_{R̂}`. Properness descends along the faithfully flat `R → R̂` (EGA IV,
Proposition 2.7.1), and along the field extension `κ(𝔪) → κ` for the special fibre. T. Dupuy,
J. Rabinoff, arXiv:1705.03034, §1, use this argument for `Pic⁰` of a curve of compact type.

The proof here is `SpecialFibre.isProper_of_isProper_specialFibre` (`ProperOverDVR.lean`). It
obtains `𝒴` from Chow's lemma and the theorem on formal functions for projective schemes, both from
openai/math (`SpecialFibre.isProper_of_section`, `ProperOverHenselian.lean`). -/
theorem isProper_of_isProper_specialFibre (𝒳 : SFT (Spec (.of R))) (s : SFT.base _ ⟶ 𝒳)
    [GeometricallyConnected 𝒳.π] {κ : Type} [Field κ] (φ : R →+* κ)
    (hφ : RingHom.ker φ = IsLocalRing.maximalIdeal R)
    (h : IsProper (𝒳.baseChange (Spec.map (CommRingCat.ofHom φ))).π) : IsProper 𝒳.π :=
  SpecialFibre.isProper_of_isProper_specialFibre 𝒳.π s.hom s.over φ hφ h

/-- **Standard result.** (N4 of the split of S1, #1977; #1031 part 3.) Let `R` be a discrete
valuation ring with fraction field `K` and `𝒳` a proper flat scheme over `R`. Then the Euler
characteristic of the structure sheaf is the same on the special fibre, base changed along some
`φ : R → κ` to a field with `ker φ` the maximal ideal, and on the generic fibre.

The Stacks Project, Lemma 36.32.2 (Tag 0B9T): for a flat proper morphism of finite presentation
the Euler characteristic of a flat finitely presented module is locally constant on the base,
and `Spec R` is connected; the Euler characteristic does not change under field extension
(Tag 02KH).

openai/math proves this constancy for line bundles on a preconnected locally noetherian base
(`locallyNoetherian_properFlat_fiberEuler_eq_of_preconnected`, in
`AbelianModuli/HilbertConstruction/LocallyNoetherian/FiberEuler.lean`), applicable with `L = 𝒪`.
What remains is the comparison of its `fiberEulerCharacteristic` at the two points of `Spec R`
with `ModSh.euler` of `RingSh.free` on the fibres over `κ(𝔪)` and `K`, and the change of field
`κ(𝔪) → κ` (`FunctionFieldBSD/CoherentSheaves/FiberBC.lean`). -/
theorem euler_specialFibre_eq {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    (𝒳 : SFT (Spec (.of R))) [IsProper 𝒳.π] [Flat 𝒳.π] {κ : Type} [Field κ] (φ : R →+* κ)
    (hφ : RingHom.ker φ = IsLocalRing.maximalIdeal R) :
    (RingSh.free (𝒳.baseChange (Spec.map (CommRingCat.ofHom φ))).X.𝒪 Unit).euler
        (𝒳.baseChange (Spec.map (CommRingCat.ofHom φ))).π =
      (RingSh.free (𝒳.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))).X.𝒪 Unit).euler
        (𝒳.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))).π :=
  EulerSpecialFibre.euler_eq 𝒳 φ hφ

end SectionConjecture.Standard
