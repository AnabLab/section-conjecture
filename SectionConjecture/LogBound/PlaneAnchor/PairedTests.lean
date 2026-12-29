import SectionConjecture.LogBound.PlaneAnchor.ComponentChords
import SectionConjecture.LogBound.PlaneAnchor.ExteriorBlocks
import SectionConjecture.LogBound.PlaneAnchor.ExteriorTests

/-!
# The moving and reference tests of a single subdivided path

For trperiod, Lemma `lem:gen`, C2.12–15. For component loops the same
analytic section is used at both ends. For the open legs read the two
endpoint sections on the actual rims, in the direction of the path.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product

open Filter Topology
open scoped unitInterval

variable {S G E B X O : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [TopologicalSpace O]
    {F : Pencil S G} {C : Option E → Chart S G} {U K V : Set (S × G × ℂ)}
    {r : ℝ} {u v : Option E → ℂ} {π : X → S × G × ℂ} {j : C(F.locus U, X)}
    {H : Cuts F C U K r u v} (P : H.Product π j V O)
    {p : S} {g : G} {N : (E ⊕ B ⊕ E) → (S × G × ℂ) × ℂ × ℂ → ℂ}
    (hj : IsOpenEmbedding j) (base : ∀ z, π (j z) = z.val.1)
    (D : Arc.Subdivision F N p g) (δ : C(I, O))

include hj base

section Moving

variable (h : (p, g, (0 : ℂ)) ∈ V)
    (central : ∀ t, P.AtPoint ⟨(p, g, 0), h⟩ (δ t) (D.γ t))

include central

/-- A closed component block evaluated in the moving family. -/
theorem moving_closed (closed : δ 0 = δ 1) (same : D.a = D.b) :
    ∀ᶠ s in 𝓝 (⟨(p, g, 0), h⟩ : ↥V), P.ClosedTest N D.paired.block s δ := by
  refine P.component_rows hj base δ central D.chain D.paired.moving D.paired.agree closed ?_
  rw [(D.chain.first_ends D.a D.b).1, (D.chain.first_ends D.a D.b).2, same]

/-- A leg joins the two sections used by its moving vertices. -/
theorem moving_leg (ends : ∀ᶠ s in 𝓝 (⟨(p, g, 0), h⟩ : ↥V),
    P.AtPoint s (δ 0) (D.a.moving s.val) ∧ P.AtPoint s (δ 1) (D.b.moving s.val)) :
    ∀ᶠ s in 𝓝 (⟨(p, g, 0), h⟩ : ↥V), P.LegTest N D.paired.block s δ := by
  refine P.seam_legs hj base δ central D.chain D.paired.moving D.paired.agree ?_
  rw [(D.chain.first_ends D.a D.b).1, (D.chain.first_ends D.a D.b).2]
  exact ends

end Moving

section Reference

variable (h : (p, (0 : G), (0 : ℂ)) ∈ V)
    (central : ∀ t, P.AtPoint ⟨(p, 0, 0), h⟩ (δ t) (D.γ t))

include central

/-- Read the very same loop in the right discs of the paired subdivision. -/
theorem reference_closed (closed : δ 0 = δ 1) (same : D.a = D.b) :
    ∀ᶠ s in 𝓝 (⟨(p, 0, 0), h⟩ : ↥V), P.ClosedTest N D.paired.referenceBlock s δ := by
  refine P.component_rows hj base δ central D.chain.referenceChain
    (b' := D.chain.second D.a.reference D.b.reference)
    D.paired.reference_vertices (fun _ _ => rfl) closed ?_
  change D.chain.second D.a.reference D.b.reference 0 =
    D.chain.second D.a.reference D.b.reference (Fin.last D.chain.n)
  rw [(D.chain.second_ends D.a D.b).1, (D.chain.second_ends D.a D.b).2, same]

/-- The reference leg starts and ends on the corresponding reference rims. -/
theorem reference_leg (ends : ∀ᶠ s in 𝓝 (⟨(p, 0, 0), h⟩ : ↥V),
    P.AtPoint s (δ 0) (D.a.reference s.val) ∧ P.AtPoint s (δ 1) (D.b.reference s.val)) :
    ∀ᶠ s in 𝓝 (⟨(p, 0, 0), h⟩ : ↥V), P.LegTest N D.paired.referenceBlock s δ := by
  refine P.seam_legs hj base δ central D.chain.referenceChain
    (b' := D.chain.second D.a.reference D.b.reference)
    D.paired.reference_vertices (fun _ _ => rfl) ?_
  change ∀ᶠ s in 𝓝 (⟨(p, 0, 0), h⟩ : ↥V),
    P.AtPoint s (δ 0) (D.chain.second D.a.reference D.b.reference 0 s.val) ∧
    P.AtPoint s (δ 1) (D.chain.second D.a.reference D.b.reference (Fin.last D.chain.n) s.val)
  rw [(D.chain.second_ends D.a D.b).1, (D.chain.second_ends D.a D.b).2]
  exact ends

end Reference
end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product
