import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.Semicontinuity.Defs

/-!
# Semicontinuity of the dimension of the fibres of a proper morphism

For a proper morphism `f : X → Y`, the dimension of the fibre `X_y` is an upper semicontinuous
function of `y ∈ Y`: the fibre over a point has at least the dimension of the fibre over any of
its generizations.
-/

universe u

open AlgebraicGeometry

namespace SectionConjecture.Standard

/-- **Standard result.** For a proper morphism of schemes `f : X → Y`, the dimension of the fibre
`X_y` is an upper semicontinuous function of `y ∈ Y` (an empty fibre has dimension `⊥`).

The Stacks project, Lemma 37.30.5 (Tag 0D4I). A. Grothendieck, J. Dieudonné, EGA IV₃,
Corollaire 13.1.5, for `f` locally of finite type and closed: for every `n`, the set of `y` with
`dim f⁻¹(y) ≥ n` is the image of the set of `x` with `dim_x f⁻¹(f(x)) ≥ n`, which is closed by
Chevalley's theorem (EGA IV₃, Théorème 13.1.3).

Searched for a Lean proof in Mathlib, TauCeti, openai/math and this project: none of them has the
semicontinuity of the fibre dimension. TauCeti has relative dimension (`RelativeDimensionLE`,
`PureRelativeDimension`) and the invariance of the dimension under extension of the base field
(`TauCeti.AlgebraicGeometry.topologicalKrullDim_pullback_Spec_map_of_field`); openai/math has the
local constancy of the fibre dimension only for abelian schemes (`isLocallyConstant_fiberKrullDim`
in `OAI/ArithmeticGeometry/OrdinaryLocus/Openness/FiberDimension.lean`). This project's
`Standard/FiberDimension.lean` states the case of varieties over a field as goals
(`Standard.exists_isOpen_topologicalKrullDim_fiber_le`, Hartshorne, Exercise II.3.22), which does
not cover a base such as an arbitrary scheme over a discrete valuation ring. -/
theorem upperSemicontinuous_topologicalKrullDim_fiber {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsProper f] : UpperSemicontinuous fun y : Y ↦ topologicalKrullDim (f.fiber y) := by
  sorry

end SectionConjecture.Standard
