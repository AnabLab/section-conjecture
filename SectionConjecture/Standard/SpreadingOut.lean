import SectionConjecture.AbelianVarieties.GoodReduction
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Good reduction outside a finite set of primes

Item #1029 of the Theorem 5.1 work list (#557), item 11 of the assembly sketch (#719). The
finite set `S` of §5 contains the residue characteristics of the places of bad reduction of `X`.
That there are finitely many is spreading out:
`SmoothProjCurve.exists_finset_hasGoodReduction`.
-/

namespace SectionConjecture.Standard

/-- **Standard result.** A smooth projective curve `X` over a number field `K` has good reduction
at all places outside a finite set of residue characteristics: there is a finite set `T` of
natural numbers such that `X` has a smooth proper model over every valuation subring `O` of `K`
whose residue characteristic is not in `T`. This includes `O = K`, with residue characteristic
`0`.

Proof sketch. `X` is of finite presentation over `K`, so it descends to a scheme `𝒳` of finite
presentation over `𝓞_K[1/t]` for some integer `t ≠ 0` (A. Grothendieck, *EGA IV*, 8.8.2).
After enlarging `t`, `𝒳` is proper (8.10.5) and smooth (17.7.8), its fibres are geometrically
connected (*EGA IV₃*, 12.2.4; B. Poonen, *Rational points on varieties*, §3.2 and App. C), and
its generic fibre is `X`. Take `T` to be the prime factors of `t`. A valuation subring `O` of `K`
with residue characteristic not in `T` contains `𝓞_K[1/t]`, and `𝒳 ×_{𝓞_K[1/t]} O` is a smooth
proper model over `O`.

openai/math proves this as `smooth_proper_geometricallyIrreducible_has_coefficient_model` in
the namespace `OAI.ArithmeticGeometry.Models.SpreadingOut.GeometricProper.Construction`: a
smooth proper geometrically irreducible model over `𝓞_K[1/t]`. Importing it would add 112
modules that are not in the cache. -/
theorem _root_.SectionConjecture.SmoothProjCurve.exists_finset_hasGoodReduction {K : Type}
    [Field K] [NumberField K] (X : SmoothProjCurve K) :
    ∃ T : Finset ℕ, ∀ O : ValuationSubring K,
      ringChar (IsLocalRing.ResidueField O) ∉ T → X.HasGoodReduction O := by
  sorry

end SectionConjecture.Standard
