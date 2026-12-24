import SectionConjecture.LogBound.TorusCovariance.Read

/-!
# The unchanged roots in an ordered transport

The off-axis compatibility in the scalar path of `sec:last5` is
forced by equality of the two lists of roots.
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


/-- Two sets of marked roots at one vertex of an ordered scalar path. -/
structure Vertex (s : Shape) (n : ℕ) where
  y : s.Q → ℂˣ
  first : Endpoint n y
  second : Endpoint n y

namespace Vertex

variable (x z : Vertex s n)

/-- Change of the common generator at this vertex. -/
def χ := x.first.ratio x.second

/-- Offsets for all roots in the first generator. -/
def offsets := x.first.offsets x.second

/-- The full endpoint change, acting on the finite labels at every order. -/
def move (D : ℕ) := shift p D x.χ x.offsets

/-- In an ordered step the generator is fixed along either path and
the two lists of variable roots are unchanged off the moving coordinate. -/
structure Step (i : s.Q) : Prop where
  gen₁ : x.first.ζ = z.first.ζ
  gen₂ : x.second.ζ = z.second.ζ
  fixed₁ : ∀ j, j ≠ i → x.first.r j = z.first.r j
  fixed₂ : ∀ j, j ≠ i → x.second.r j = z.second.r j

variable {x z} {i : s.Q}

/-- The relative Tate factor agrees across the two ends. -/
theorem Step.generator (h : x.Step z i) : x.χ = z.χ := by
  apply Units.ext
  apply x.first.faithful
  rw [χ, ← Endpoint.generator, h.gen₁, h.gen₂, χ, ← Endpoint.generator]

/-- The exponents of the unchanged roots agree before the two changes
are applied. -/
theorem Step.off (h : x.Step z i) (j : s.Q) (hj : j ≠ i) :
    x.offsets j = z.offsets j := by
  apply x.first.faithful
  apply mul_left_cancel (a := x.first.r j)
  rw [offsets, ← Endpoint.root, h.gen₁, h.fixed₁ j hj, h.fixed₂ j hj, offsets,
    ← Endpoint.root]

end Vertex

end
end SectionConjecture.LogBound.TorusCovariance
