import SectionConjecture.LogBound.PlaneAnchor.MatchNecks
import SectionConjecture.LogBound.PlaneAnchor.ReferenceArc

/-!
# Subdivide the component and graph arcs once

For trperiod, Lemma `lem:gen`, C2.12–15. Each of the three types of
exterior legs is specified by one central path, two endpoint sections
and the paired subdivision obtained from `Arc.paired_chain`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open scoped unitInterval

variable {S G E B : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {p : S} {g : G} {A A₀ : Option E → Node.Chart S G} {u v c : Option E → ℂ}
    {N : (E ⊕ B ⊕ E) → (S × G × ℂ) × ℂ × ℂ → ℂ} {join : E → Prop}
    {F : Node.Pencil S G}

/-- Keep the cuts and vertices for the subsequent realization on each sheet. -/
structure Arc.Subdivision (F : Node.Pencil S G)
    (N : (E ⊕ B ⊕ E) → (S × G × ℂ) × ℂ × ℂ → ℂ) (p : S) (g : G) where
  γ : I → ℂ × ℂ
  a : Arc.Endpoint F p g
  b : Arc.Endpoint F p g
  chain : Arc.Chain F.equation N (fun y => y.2.2) (p, g, 0) (p, 0, 0) γ
  paired : chain.PairedVertices a b

namespace Node.NeckBlocks

variable (D : NeckBlocks A A₀ p g N u v c)
    (comp : B → Arc.Subdivision F N p g) (curve : E → Arc.Subdivision F N p g)
    (line : ∀ i, join i → Arc.Subdivision F N p g)

/-- The three exterior blocks use the same central primitives. The
two appearances of the tree crossing use the same logarithm. -/
theorem match_arcs :
    (D.cycles (fun i => (comp i).paired.block) (fun i => (curve i).paired.block)
      (fun i h => (line i h).paired.block)).SamePieces
    (D.atZero.cycles (fun i => (comp i).paired.referenceBlock)
      (fun i => (curve i).paired.referenceBlock)
      (fun i h => (line i h).paired.referenceBlock)) :=
  D.same_pieces _ _ _ _ _ _ (fun i j => (comp i).paired.total_reference j _)
    (fun i j => (curve i).paired.total_reference j _)
    (fun i h j => (line i h).paired.total_reference j _)

end Node.NeckBlocks
end SectionConjecture.LogBound.PlaneAnchor
