import SectionConjecture.Standard.GeodesicOptimal
import SectionConjecture.LogBound.Extension.Models
import OAI.NumberTheory.Transcendence.MixedTate.AV.XExponential

/-! # Weak complex Ax for abelian varieties -/

set_option autoImplicit false

open SAV AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence

namespace SectionConjecture.Standard

open AV
open LogBound.Vertical (model points)

local notation "complexBase" => LogBound.Vertical.base ℂ ℂ

/-- **Standard result.** Weak complex Ax for abelian varieties, parametrized corollary of
Habegger–Pila, *O-minimality and certain atypical intersections*, Ann. Sci. Éc. Norm.
Supér. (4) 49 (2016), Theorem 5.3, after Ax, *Some topics in differential algebraic
geometry I*, Amer. J. Math. 94 (1972), Corollary 1.

A holomorphic parametrization of full rank at one point gives a local holomorphic graph
of dimension `finrank ℂ V` by the inverse function theorem. If it lies in a translate of
`U`, the dimension of the smallest abelian coset containing its exponential image exceeds that of
the Zariski closure by at most `finrank ℂ U - finrank ℂ V`. The identity theorem on the
connected domain gives the same Zariski closure after shrinking to the germ.

Searched Mathlib, TauCeti, OAI (ZilberPink and Transcendence) and the indexed Lean
sources of AxiomMath, PaperLib and Anthropic's fermats-last-theorem. OAI constructs
the exponential and its charts. No proof of the abelian Ax inequality was found.
This needs further decomposition. -/
theorem weak_complex_ax (P : AbVar ℂ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {Ω : Set V} (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    {x : V} (hx : x ∈ Ω) (u : V → (model P).Lie complexBase)
    (hu : DifferentiableOn ℂ u Ω) (hi : Function.Injective (fderiv ℂ u x))
    (U : Submodule ℂ ((model P).Lie complexBase)) (hU : ∀ t ∈ Ω, u t - u x ∈ U)
    (W : Set P.sch.left)
    (hW : W = closure ((fun t => image ((points P ℂ).symm
      ((model P).exp complexBase (u t)))) '' Ω))
    (z : P.Point ℂ) (B : AV.Subvariety P) (hB : IsGeodesicClosure W z B) :
    B.dim + (finrank ℂ V : WithBot ℕ∞) ≤
      topologicalKrullDim W + (finrank ℂ U : WithBot ℕ∞) := by
  sorry

end SectionConjecture.Standard
