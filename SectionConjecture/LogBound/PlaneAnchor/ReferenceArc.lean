import SectionConjecture.LogBound.PlaneAnchor.ArcEndpoints

/-!
# Read the exterior arc a second time in the reference pencil

For trperiod, Lemma `lem:gen`, C2.12–15. The right discs and the
subdivision already chosen by `paired_chain` give a period block in the
reference pencil. Both period blocks use the very same primitives there.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc.Chain

open scoped unitInterval

variable {S G J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Node.Pencil S G} {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {p : S} {g : G} {γ : I → ℂ × ℂ}
    (H : Chain F.equation B (fun y => y.2.2) (p, g, 0) (p, 0, 0) γ)

/-- Repeat the right disc at each vertex and keep the original cuts. -/
def referenceChain : Chain F.equation B (fun y => y.2.2) (p, 0, 0) (p, 0, 0) γ where
  pair t := ⟨(H.pair t).proj, (H.pair t).right, (H.pair t).right⟩
  n := H.n
  cut := H.cut
  centre := H.centre
  start := H.start
  finish := H.finish
  mono := H.mono
  inside j t ht := ⟨(H.inside j t ht).2, (H.inside j t ht).2⟩

namespace PairedVertices

variable {H} {a b : Endpoint F p g} (R : H.PairedVertices a b)

include R in
theorem reference_vertices :
    H.referenceChain.Vertices (p, 0, 0) (H.second a.reference b.reference) :=
  ⟨R.reference.analytic, R.reference.initial, R.reference.fibre⟩

/-- The block on the reference side has the same size and orientation. -/
def referenceBlock : PeriodBlock J (p, (0 : G), (0 : ℂ)) (fun y => y.2.2) (p, (0 : G), (0 : ℂ)) :=
  H.referenceChain.periodBlock (v' := H.second a.reference b.reference)
    R.reference_vertices (fun _ _ => rfl)

/-- Even away from the chosen base point the reference functions agree. -/
theorem total_reference (j : J) (z : S × G × ℂ) :
    R.block.total j z = R.referenceBlock.total j z := rfl

end PairedVertices
end SectionConjecture.LogBound.PlaneAnchor.Arc.Chain
