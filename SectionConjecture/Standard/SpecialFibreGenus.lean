import SectionConjecture.PartI.SpecialFibreValuation
import SectionConjecture.PartI.SpecialFibreGenus
import SectionConjecture.PartI.MetroResidueDisk

/-!
# The special fibre of a good model has the genus of the generic fibre (#1031, part 3)

The hypothesis `hgenus` of D3 (`exists_residueCurves_kummer`, `PartI/MetroDisks.lean`) and of D4,
for the good models of `X` and of the étale covers `Y_n` (step (b) and (c) of #1977). Parts 1
and 2 of #1031 are `SmoothProjCurve.GoodModel.baseChange` and `exists_isSpecialFibreValuation`.

Searched Mathlib, TauCeti and openai/math. None of them has the constancy of the Euler
characteristic, or of the genus, in flat proper families over a valuation ring. openai/math's
coherent cohomology (`FunctionFieldBSD/CoherentSheaves`) works over curves over finite fields.
-/

noncomputable section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory IsLocalRing

variable {p : ℕ} [Fact p.Prime]

/-- **Standard result.** (#1031, part 3; the hypothesis `hgenus` of D3 and D4.) Let `𝒳` be a good
model over `𝒪_{ℂ_p}` (smooth, proper, with geometrically connected fibres) of a curve `X` over
`ℂ_p` with function field `F` (through the flat monomorphism `η : Spec F → X`). Let `O_Y` be the
valuation of the generic point of the special fibre (`GoodModel.IsSpecialFibreValuation`). Then the
function field `κ(O_Y)` of the special fibre, over `κ = 𝒪_{ℂ_p}/𝔪`, has the genus of `F`.

Proof in the literature. `𝒳 → Spec 𝒪_{ℂ_p}` is flat, proper and of finite presentation, so the
Euler characteristic of `𝒪_𝒳` on the fibres is locally constant on the base, which is connected:
The Stacks Project, Lemma 36.32.2 (Tag 0B9T), applied to the structure sheaf. Both fibres are
smooth and geometrically connected, so `h⁰(𝒪) = 1` on both, and `h¹(𝒪)` agrees on the two fibres.
Both fibres are smooth, so the arithmetic genus is the genus of the function field, and both
genera are stable under extension of the base field to `ℂ_p` and to `κ`. (A descent of the model
to a discrete valuation ring would not follow from finite presentation, since `𝒪_{ℂ_p}` contains
elements transcendental over `ℚ_p`; riccardobrasca, review of #2146.) -/
theorem genus_residueField_eq_of_isSpecialFibreValuation {F : Type} [Field F]
    [Algebra ℂ_[p] F] (hF : TauCeti.IsFunctionField ℂ_[p] F) {X : SmoothProjCurve ℂ_[p]}
    (𝒳 : X.GoodModel (PadicComplexInt p)) (ηX : SAV.spec ℂ_[p] F ⟶ X.toOver)
    (hηX : Flat ηX.left ∧ Mono ηX.left) (OY : OverInt p F)
    (hY : 𝒳.IsSpecialFibreValuation ηX OY)
    (hF0 : TauCeti.IsFunctionField (κ p) (ResidueField OY.1)) :
    TauCeti.genus (κ p) (ResidueField OY.1) = TauCeti.genus ℂ_[p] F :=
  hY.genus_eq hF hηX hF0

end SectionConjecture.Standard
