import SectionConjecture.LogBound.PlaneAnchor.SliceSweep
import SectionConjecture.LogBound.PlaneAnchor.CutCollars
import SectionConjecture.LogBound.PlaneAnchor.PinchedFibre

/-!
# The two maps into the closed probe

Use the actual slice inclusions, retaining the parameter at either end.
The sweep on the exterior joins the smooth inclusion to the composite
of the pinch with the central inclusion.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product

open Set Smoothing.Necks
open scoped unitInterval

variable {S G E X O Y Z : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [TopologicalSpace O]
    [TopologicalSpace Y] [TopologicalSpace Z]
    {F : Pencil S G} {A : E → Chart S G} {U K V : Set (S × G × ℂ)} {r : ℝ}
    {u v : E → ℂ} {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F A U K r u v}
    {P : H.Product π j V O} {i : C(Y, X)} {i₀ : C(Z, X)} (base : ∀ z, π (j z) = z.val.1)

include base in
/-- The chart and exterior descriptions agree on the base over the entire fibre. -/
theorem Slice.projects {b : ↥V} (D : P.Slice b i) (y : Y) : π (i y) = b.val := by
  by_cases hy : y ∈ Set.range D.old
  · obtain ⟨o, rfl⟩ := hy
    rw [D.eq, P.base]
  rw [D.range, mem_compl_iff, not_not, mem_iUnion] at hy
  obtain ⟨e, x, _, rfl⟩ := hy
  rw [D.inc, base]
  rfl

variable (a : C(I, ↥V))

/-- Inclusion into the family pulled back along the given segment. -/
def Slice.into {t : I} (D : P.Slice (a t) i) :
    C(Y, {q : X × I // π q.1 = (a q.2).val}) :=
  ⟨fun y => ⟨(i y, t), D.projects base y⟩, (i.continuous.prodMk continuous_const).subtype_mk _⟩

variable [TopologicalSpace E]
    {node : C(E, Z)} {cone : C(E × I × Circle, Z)} {neck : C(E × I × Circle, Y)}
    {t : I}

/-- These are the two endpoint equalities of the exterior in the probe. -/
theorem sweep_pinch (D₀ : P.Slice (a 0) i₀) (D : P.Slice (a 1) i)
    (c : Pinch D₀.old D.old cone neck node t) (rev : C(I, I)) (h₀ : rev 0 = 1)
    (h₁ : rev 1 = 0) (o : O) :
    P.sweep a rev (0, o) = D.into base a (D.old o) ∧
    P.sweep a rev (1, o) = (D₀.into base a).comp c.f (D.old o) := by
  have h := P.sweep_endpoints a rev D D₀ c.f c.outside h₀ h₁ o
  exact ⟨Subtype.ext h.1, Subtype.ext h.2⟩

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product
