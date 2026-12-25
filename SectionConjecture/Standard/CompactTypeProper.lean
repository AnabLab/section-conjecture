import SectionConjecture.Standard.RelativePicFunctor
import SectionConjecture.Foundations.CompactTypeCurve

/-!
# `Pic⁰` of a curve with special fibre of compact type is proper

(C) of the split of S1 (#1977), agreed with the representability work of #1937: given a
representing object `𝒥` of the rigidified relative `Pic⁰` of a proper flat curve `𝒳` over a
discrete valuation ring, smooth with geometrically connected fibres, `𝒥` is proper as soon as
the geometric special fibre of `𝒳` is of compact type. The existence of `𝒥`, its smoothness and
the connectedness of its fibres are the subject of #1937; this file adds only the compact-type
part.
-/

noncomputable section

namespace SectionConjecture.RelPic

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence

/-- **Standard result.** Let `R` be a discrete valuation ring, `𝒳` a proper flat scheme over
`R` with geometrically connected fibres and a section `s`, and `(𝒥, P)` a representing object
of its rigidified relative `Pic⁰` (`RelPic.RepresentsZero`), with `𝒥` smooth over `R` with
geometrically connected fibres. If the geometric special fibre of `𝒳`, its base change along
`φ : R → κ` with `κ` algebraically closed and `ker φ` the maximal ideal, is of compact type,
then `𝒥` is proper over `R`, hence an abelian scheme.

T. Dupuy, J. Rabinoff, arXiv:1705.03034, §1, deduce this from S. Bosch, W. Lütkebohmert,
M. Raynaud, *Néron Models*, Springer, 1990, §9.4, Theorem 1 (p. 259), §9.2, Example 8, and
A. Grothendieck, J. Dieudonné, EGA III, 5.5.2:
* the geometric special fibre of `𝒥` represents `Pic⁰` of the geometric special fibre `X₀` of
  `𝒳` (`RelPic.RepresentsZero.baseChange`), and `Pic⁰` of a curve of compact type is the product
  of the Jacobians of its components (BLR §9.2, Example 8), so it is proper;
* a smooth separated group scheme of finite type over `R` with connected fibres and proper
  special fibre is proper: over the completion `R̂`, the union of the connected components of
  `𝒥_{R̂}` that meet the special fibre is proper (EGA III 5.5.2), and it is all of `𝒥_{R̂}`
  since the fibres are connected and the unit section meets both; properness descends along
  `R → R̂`.

Searched Mathlib, TauCeti and openai/math: none represents `Pic⁰` of a singular curve. TauCeti
has numerical Picard groups of special fibres (`Curves/StableReduction/Picard`), without
representing objects.

This needs further decomposition: (1) the geometric special fibre of `𝒥` is proper, from
`RelPic.RepresentsZero.baseChange` and the decomposition of `Pic⁰` of a curve of compact type
((ii) of the split of S1); (2) properness from the special fibre (EGA III 5.5.2). -/
theorem RepresentsZero.isProper_of_compactType {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {𝒳 : SFT (Spec (.of R))} [IsProper 𝒳.π] [Flat 𝒳.π]
    [GeometricallyConnected 𝒳.π] {s : SFT.base _ ⟶ 𝒳} {𝒥 : AGp (Spec (.of R))}
    {P : Lines 𝒳 («over» 𝒥.alg)} (r : RepresentsZero 𝒳 s 𝒥 P) [Smooth 𝒥.alg.π]
    [GeometricallyConnected 𝒥.alg.π] {κ : Type} [Field κ] [IsAlgClosed κ] (φ : R →+* κ)
    (hφ : RingHom.ker φ = IsLocalRing.maximalIdeal R)
    (h : SchFT.CompactType (𝒳.baseChange (Spec.map (CommRingCat.ofHom φ)))) :
    IsProper 𝒥.alg.π := by
  sorry

end SectionConjecture.RelPic
