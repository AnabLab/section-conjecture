import SectionConjecture.LogBound.TorusCovariance.Roots

/-!
# The path action on the same wire as the transport

Addendum `prop:L202` (2), with the variable roots of `FourierFrames.Mark`.
-/

namespace SectionConjecture.LogBound.TorusCovariance

noncomputable section

open OAI.LinearAlgebra.Matrix (permuteJets)
open OAI.Analysis.Fourier OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm FourierFrames Matrix
open Equiv (Perm)
open PowerSeries

variable {s : Shape} {c : s.Code} {i : s.Q} {n : ℕ} [NeZero n]
  {m : Type} [Fintype m] [DecidableEq m]
  (p : GL s.Wire (ZMod n) →* Perm m)
  {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n)

open TorusActions
variable {ζ' : ℂ} {χ : (ZMod n)ˣ} {d : s.Q → ZMod n}
  {a a' : EndpointRoots s c i n} (h : Mark ζ ζ' χ d a a')

/-- Polynomial variables of the entire wire. -/
def block (x : s.Wire → ZMod n) : s.Pin → ZMod n := x ∘ Sum.inr ∘ Sum.inr

/-- Read the polynomial part of the same general linear element
that produces the label permutation in the gate. -/
theorem input (x : s.Wire → ZMod n) :
    block ((normalized s χ d).val *ᵥ x) =
      Endpoint.change s (original hζ h.old) (changed hζ h) (block x) := by
  rw [column, block, TorusActions.project, Endpoint.change, ratio_eq, offsets_eq]
  rfl

/-- In these marked path variables, this is the exact formal
substitution, including its Tate factor. -/
theorem path {r : ℕ} (e : s.Y ≃ Fin r) (x : s.Wire → ZMod n) :
    read s e (block ((normalized s χ d).val *ᵥ x)) =
      χ.val ^ s.D • MvPolynomial.aeval
        ((Endpoint.onPath s e (original hζ h.old)).coords
          (Endpoint.onPath s e (changed hζ h))) (read s e (block x)) := by
  rw [input hζ h, Endpoint.same, ratio_eq]

omit [NeZero n] in
/-- The degree-zero input indexed by j transforms solely by the
Tate factor for its index, for arbitrary values on the rest of the wire. -/
theorem scalar (x : s.Wire → ZMod n) (j : s.S) :
    ((normalized s χ d).val *ᵥ x) (.inr (.inl j)) =
      χ.val ^ s.index j * x (.inr (.inl j)) := by
  rw [column]
  exact (congrFun (input_eq s χ d x) (.inl j)).trans (TorusActions.scalar s χ d _ _)

end
end SectionConjecture.LogBound.TorusCovariance
