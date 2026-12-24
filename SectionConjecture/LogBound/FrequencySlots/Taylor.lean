import SectionConjecture.LogBound.FrequencySlots.Fourier

/-!
# Keeping the passive slot through the Taylor transport

Section 21 (`sec:fivechecks`). The Taylor index is distinct
from the retained frequency register. This calculation includes
the two truncated products and the additive change of center.
-/

namespace SectionConjecture.LogBound.FrequencySlots

noncomputable section
open Matrix Equiv OAI.Analysis.Fourier
open OAI.NumberTheory.Transcendence PadicSchanuel Polylogarithm FourierFrames
open OAI.LinearAlgebra.Matrix (translateJet truncatedMul)
open scoped Kronecker Classical

variable {L M R : Type} [DecidableEq R]
    {e : M ≃ R × L}

/-- Truncation extracts the same coefficient on every diagonal
block and only zero coefficients off the diagonal. -/
theorem Blocks.truncate {a : Matrix L L (PowerSeries ℂ)} {b : Matrix M M (PowerSeries ℂ)}
    (h : Blocks e b a) (D : ℕ) :
    Blocks (step e D) (truncatedMul D b) (truncatedMul D a) := by
  rintro i j ⟨x,y⟩ ⟨z,t⟩
  simp only [truncatedMul, MumfordTate.L.conv, Matrix.of_apply, step, Equiv.coe_fn_symm_mk]
  rw [h i j y t]
  by_cases hij : i = j <;> simp [hij]

variable [Fintype L] [Fintype M] [Fintype R] [DecidableEq L] [DecidableEq M]
    {N : ℕ} [NeZero N] {s : Shape} {c : s.Code} {i : s.Q}
    {p : GL s.Wire (ZMod N) →* Perm M} {q : GL s.Wire (ZMod N) →* Perm L}
    (h : ∀ u j x, p u (e.symm (j, x)) = e.symm (j, q u x))

include h

/-- The two frames are blockwise related even though the active
and enlarged registers have different dimensions. -/
theorem transition (D : ℕ) (ζ : ℂ) (a b : EndpointSeries s c i N) :
    Blocks (Blocks.step e D) (transitionMatrix D p ζ a b) (transitionMatrix D q ζ a b) := by
  unfold transitionMatrix frameMatrix frameMatrixInv translateJet
  apply Blocks.mul
  · apply Blocks.mul
    · apply Blocks.truncate
      exact Blocks.mul (characters (fun _ => h _) _ _) (characters (fun _ => h _) _ _)
    · exact Blocks.one.tensor _
  · apply Blocks.truncate
    exact Blocks.mul (characters (fun _ => h _) _ _) (characters (fun _ => h _) _ _)

/-- Apply the block calculation to the actual invertible
transport, using primitivity to identify the matrix. -/
theorem transport (D : ℕ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (a b : EndpointRoots s c i N) :
    Blocks (Blocks.step e D) (rootTransport D p ζ a b).val (rootTransport D q ζ a b).val := by
  rw [rootTransport_val _ _ hζ, rootTransport_val _ _ hζ]
  exact transition h _ _ _ _

end
end SectionConjecture.LogBound.FrequencySlots
