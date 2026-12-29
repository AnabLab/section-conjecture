import SectionConjecture.LogBound.PlaneAnchor.NeckBlocks
import SectionConjecture.LogBound.PlaneAnchor.MatchingRows

/-!
# Reuse the same reference readings on both sides of the pencil

For trperiod, Lemma `lem:gen`, C2.12–15 the finite part of a crossing
uses the logarithm chosen simultaneously in the two charts. After
this choice only the three exterior comparisons remain.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.NeckBlocks

variable {S G E B : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {p : S} {g : G} {A A₀ : Option E → Chart S G} {u v c : Option E → ℂ}
    {N : (E ⊕ B ⊕ E) → (S × G × ℂ) × ℂ × ℂ → ℂ} {join : E → Prop}
    (D : NeckBlocks A A₀ p g N u v c)

/-- Use the reference reading itself as the moving one at zero. -/
def atZero : NeckBlocks A₀ A₀ p 0 N u v c :=
  ⟨D.reference, D.reference, fun _ _ => ⟨rfl, rfl⟩⟩

/-- The two neck entries now coincide without any more logarithm choices. -/
theorem same_pieces
    (comp : B → ArcBlock E B p g) (curve : E → ArcBlock E B p g)
    (line : ∀ i, join i → ArcBlock E B p g)
    (comp₀ : B → ArcBlock E B p 0) (curve₀ : E → ArcBlock E B p 0)
    (line₀ : ∀ i, join i → ArcBlock E B p 0)
    (hc : ∀ i j, (comp i).total j (p, 0, 0) = (comp₀ i).total j (p, 0, 0))
    (hh : ∀ i j, (curve i).total j (p, 0, 0) = (curve₀ i).total j (p, 0, 0))
    (hl : ∀ i h j, (line i h).total j (p, 0, 0) = (line₀ i h).total j (p, 0, 0)) :
    (D.cycles comp curve line).SamePieces (D.atZero.cycles comp₀ curve₀ line₀) := by
  refine ⟨fun i j => ?_, hc, fun i j => ?_, hh, hl⟩
  · exact ((D.moving (some i)).waist_total (D.reference (some i))
      (fun j => (D.agree _ j).2) j _).trans
      ((D.reference (some i)).waist_total (D.reference (some i)) (fun _ => rfl) j _).symm
  · exact (D.crossing comp curve line i j).trans
      (D.atZero.crossing comp₀ curve₀ line₀ i j).symm

end SectionConjecture.LogBound.PlaneAnchor.Node.NeckBlocks
