import SectionConjecture.AbelianVarieties.Points
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Coordinates of the local group logarithm

For an affine chart at zero and a regular function `a`, read the tangent vector
`log(y)` against `da` by taking the limit of
`(a([n!]y) - a(0)) / n!`. The factorial kills every finite component
and tends to zero in the p-adic field. The limit is imposed only on the tail
on which all multiples lie in the chosen affine chart.
-/

open SAV Filter Topology
namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {G : AbVar k}
variable {L : Type} [Field L] [Algebra k L]

namespace OriginChart

/-- Evaluation at the origin followed by extension of scalars. -/
def atZero (C : OriginChart G) (L : Type) [Field L] [Algebra k L] : C.R →ₐ[k] L :=
  (Algebra.ofId k L).comp C.origin

@[simp] theorem point_atZero (C : OriginChart G) :
    C.toChart.point (C.atZero L) = 0 := by
  unfold atZero
  rw [← Chart.map_point, C.point_origin, map_zero]

variable [TopologicalSpace L]

/-- Graph of the abelian logarithm in the coordinates of the cotangent space.
No logarithm function or assertion of transcendence is built into a variety. -/
def HasLog (C : OriginChart G) (y : G.Point L) (z : C.R → L) : Prop :=
  ∃ u : ℕ → (C.R →ₐ[k] L),
    (∀ᶠ n in atTop, C.toChart.point (u n) = n.factorial • y) ∧
    ∀ a : C.R,
      Tendsto (fun n => u n a) atTop (𝓝 (C.atZero L a)) ∧
      Tendsto (fun n => (u n a - C.atZero L a) / (n.factorial : L)) atTop (𝓝 (z a))

variable {C : OriginChart G} {y : G.Point L} {z z' : C.R → L}

/-- The chart lifts only have to give the same multiples eventually. -/
theorem HasLog.unique [T2Space L] (h : C.HasLog y z) (h' : C.HasLog y z') : z = z' := by
  obtain ⟨u, hu, hz⟩ := h
  obtain ⟨v, hv, hz'⟩ := h'
  funext a
  refine tendsto_nhds_unique_of_eventuallyEq (hz a).2 (hz' a).2 ?_
  filter_upwards [hu, hv] with n hn hn'
  rw [C.toChart.point_injective (hn.trans hn'.symm)]

/-- The origin has zero logarithm in every chart. -/
theorem hasLog_zero (C : OriginChart G) : C.HasLog (0 : G.Point L) 0 := by
  refine ⟨fun _ => C.atZero L, ?_, fun a => ⟨tendsto_const_nhds, ?_⟩⟩
  · exact Eventually.of_forall fun _ => by simp
  · simp only [sub_self, zero_div, Pi.zero_apply]
    exact tendsto_const_nhds

end OriginChart

/-- The field of the point and its logarithm in Theorem 1.2 (`thm:as6`).
We use all affine regular functions, so no generating set or tangent basis is fixed. -/
def jointField {R S : Type} [CommRing R] [Algebra k R] (f : R →ₐ[k] L) (z : S → L) :
    IntermediateField k L :=
  IntermediateField.adjoin k (Set.range f ∪ Set.range z)

end

end SectionConjecture.AV
