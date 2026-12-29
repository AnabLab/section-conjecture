import SectionConjecture.LogBound.PlaneAnchor.CycleBlocks
import SectionConjecture.LogBound.PlaneAnchor.FaceValues

/-!
# Exact columns from the cut values of a primitive

The same function on the regular locus reads each exterior chord and both
seam points. Its two limits at a node can be different.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {w : X → ℂ} {q : Z} {G B J : Type} {join : G → Prop}

/-- For an Arc.Chain.periodBlock take the reference vertices at q. Each
reference term then reduces directly to the corresponding chart value. -/
def PeriodBlock.ExactArc (D : PeriodBlock J x w q) (j : J)
    (H : ℂ × ℂ → ℂ) (a b : ℂ × ℂ) : Prop :=
  ∃ v : Fin (D.size + 1) → ℂ × ℂ, v 0 = a ∧ v (Fin.last D.size) = b ∧
    ∀ i : Fin D.size, D.reference j i q = H (v i.succ) - H (v i.castSucc)

/-- On a literal column there is no extra incidence cochain. The jump is
the value on the lower branch minus the value on the upper branch. The
crossing hypothesis is the conclusion of ReadingWindow.exact_cut after
identifying the reference entry with the split finite part. -/
def CycleBlocks.exact_of_arcs [DecidablePred join] (D : CycleBlocks B join x w q)
    (j : G ⊕ B ⊕ G) (δ : Option G → ℂ) (H : ℂ × ℂ → ℂ)
    (lo hi : Option G → ℂ × ℂ) (U V : Option G → ℂ → ℂ)
    (jump : ∀ e, δ e = U e 0 - V e 0)
    (cross : ∀ e, (D.crossing e).total j q =
      (U e 0 - H (lo e)) + (H (hi e) - V e 0))
    (curve : ∀ i, (D.curve i).ExactArc j H (hi (some i))
      (if join i then hi none else lo (some i)))
    (line : ∀ i h, (D.line i h).ExactArc j H (lo none) (lo (some i)))
    (component : ∀ b, ∃ a, (D.component b).ExactArc j H a a) :
    D.Exact j δ := by
  have total {E : PeriodBlock (G ⊕ B ⊕ G) x w q} {a b : ℂ × ℂ}
      (h : E.ExactArc j H a b) : E.total j q = H b - H a := by
    obtain ⟨v, hs, ht, step⟩ := h
    change (∑ i, E.reference j i q) = _
    rw [Node.sum_primitive (fun i => H (v i)) (fun i => E.reference j i q) step, hs, ht]
  refine ⟨fun e => H (lo e), fun e => H (hi e), ?_, ?_, ?_,
    fun i h => total (line i h), ?_⟩
  · intro e
    rw [cross, jump]
    abel
  · intro i h
    simpa only [ite_eq_right h] using total (curve i)
  · intro i h
    simpa only [ite_eq_left h] using total (curve i)
  · intro b
    obtain ⟨a, ha⟩ := component b
    simpa only [sub_self] using total ha

end SectionConjecture.LogBound.PlaneAnchor
