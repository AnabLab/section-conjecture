import SectionConjecture.LogBound.Coding.OutputTape

/-!
# Deleting displacements in the ambient jet algebra

Pocode 148–193. To set a coordinate to one, first move its
centre to one and then annihilate its displacement. The other
coordinates retain their full jets.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Coding.OutputJets

noncomputable section

open Equations.Jet MvPolynomial
open scoped Classical

variable {S : Type} (d : ℕ) (s : Set S)

/-- Replace designated entries of an input tuple by one. -/
def reset (z : S → ℂ) (i : S) : ℂ := if i ∈ s then 1 else z i

/-- Displacements of the entries which are retained. -/
def kept (i : S) : Ambient.Space ℂ S d :=
  if i ∈ s then 0 else Ambient.delta ℂ S d i

theorem kept_mem (i : S) : kept d s i ∈ Ambient.origin ℂ S d := by
  unfold kept
  split
  · exact Ideal.zero_mem _
  · exact Ambient.member _ _ _ _

/-- The induced endomorphism of the truncated Taylor ring. -/
def project : Ambient.Space ℂ S d →ₐ[ℂ] Ambient.Space ℂ S d :=
  Ideal.Quotient.liftₐ _ (aeval (kept d s))
    (vanish _ (Ambient.nilpotent ℂ S d) (kept_mem d s))

theorem project_delta (i : S) :
    project d s (Ambient.delta ℂ S d i) = kept d s i := by
  change aeval (kept d s) (X i : MvPolynomial S ℂ) = _
  rw [aeval_X]

theorem project_coord (z : S → ℂ) (i : S) :
    project d s (Ambient.coord d (reset s z) i) =
      if i ∈ s then 1 else Ambient.coord d z i := by
  rw [Ambient.coord, map_add, project_delta, AlgHom.commutes]
  by_cases h : i ∈ s <;> simp [kept, reset, Ambient.coord, h]

end
end SectionConjecture.LogBound.Coding.OutputJets
