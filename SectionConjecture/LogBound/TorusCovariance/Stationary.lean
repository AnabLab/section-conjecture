import SectionConjecture.LogBound.TorusCovariance.Leg

/-!
# One common stationary choice at an ordered step

Appendix `sec:junction`. The two prescribed endpoint markings can
differ even on coordinates whose values do not move.
-/

namespace SectionConjecture.LogBound.TorusCovariance

noncomputable section

open OAI.LinearAlgebra.Matrix (permuteJets)
open OAI.Analysis.Fourier OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm FourierFrames Matrix
open Equiv (Perm)
open PowerSeries

variable {s : Shape} {n : ℕ} [NeZero n]
  {m : Type} [Fintype m] [DecidableEq m]
  (p : GL s.Wire (ZMod n) →* Perm m)

open TorusActions
open OAI.NumberTheory.Transcendence.PolyAction


variable {y z : s.Q → ℂˣ} {i : s.Q}

/-- Auxiliary markings that use one stationary choice for a step. -/
structure Route (n : ℕ) (i : s.Q) (y z : s.Q → ℂˣ) where
  left : Endpoint n y
  right : Endpoint n z
  gen : left.ζ = right.ζ
  fixed : ∀ j, j ≠ i → left.r j = right.r j

namespace Route

variable (A B : Route n i y z)

/-- If only one variable changes in value, a stationary choice is
always possible, irrespective of the prescribed endpoint roots. -/
def arrange (a : Endpoint n y) (b : Endpoint n z) (h : ∀ j, j ≠ i → y j = z j) :
    Route n i y z where
  left := a
  right :=
    { ζ := a.ζ
      primitive := a.primitive
      r := fun j => if j = i then b.r j else a.r j
      power := by
        intro j
        split
        · exact b.power j
        · exact (a.power j).trans (h j ‹_›) }
  gen := rfl
  fixed j hj := by simp [hj]

omit [NeZero n] in
/-- Compare any two stationary choices as a single ordered step. -/
theorem step :
    Vertex.Step ⟨y, A.left, B.left⟩ ⟨z, A.right, B.right⟩ i :=
  ⟨A.gen, B.gen, A.fixed, B.fixed⟩

end Route

end
end SectionConjecture.LogBound.TorusCovariance
