import SectionConjecture.LogBound.TerminalFrames.Pair
import SectionConjecture.LogBound.IntegralFrames.Dyadic

/-!
# The integral expansion of the two terminal steps

Lemma 21.5 (`lem:fixD`), first paragraph. Use the original
additive coordinates on the pinned matrices. The step with
the second code cancels at the matrix level.
-/

namespace SectionConjecture.LogBound.TerminalFrames

noncomputable section

open OAI.LinearAlgebra.Matrix (permuteJets)
open OAI.Analysis.Fourier OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm FourierFrames Matrix
open TorusActions TorusCovariance

variable {S : Shape} {k : ℕ}
    {L : Type} [Fintype L] [DecidableEq L]
    (p : GL S.Wire (ZMod (2 ^ k)) →* Equiv.Perm L)
    {x z : S.Q → ℂˣ} {i : S.Q}
    (c : S.Code) (D : ℕ)
open LocalWeights LocalWeights.UltrametricAbsoluteValue
open LocalTaylor IntegralFrames
open scoped Classical
variable [UltrametricAbsoluteValue ℂ] (c' : S.Code) (E : ℕ)
  (A A' : Route (2 ^ k) i x z) (B : Route (2 ^ k) i z z)
  (b : Endpoint (2 ^ k) z)

/-- Convert the pinned order `second mode, first mode, label`
to `label, second mode, first mode`. -/
def slots (A : Matrix (Fin E × Fin D × L) (Fin E × Fin D × L) ℂ) :
    Matrix (L × Fin E × Fin D) (L × Fin E × Fin D) ℂ :=
  let f := fun u : L × Fin E × Fin D => (u.2.1, u.2.2, u.1)
  A.submatrix f f

/-- The two terminal gates together, and their inverse, have
a collected expansion over the returns for the first code. -/
theorem expansion (h₂ : ν (2 : ℂ) = 1) (hx : Small ν c i x)
    (hz : Small ν c i z) (hz' : Small ν c' i z)
    (ha : (x i).val = 2) (hb : (z i).val = 1) :
    let g := pair p c D c' E A A' B b ν
    Collected (IntegralFrames.action p c i) (slots D E g.val) ∧
      Collected (IntegralFrames.action p c i) (slots D E g⁻¹.val) := by
  have hv : Radicals.Tame (2 ^ k) ν := Or.inr ⟨ultrametric, tame k h₂⟩
  have hl := settled ν c i A.left hv hx
  have hr := settled ν c i A.right hv hz
  rw [← A.gen] at hr
  have hleft : (actual ν c i A.left).r i ^ (2 ^ k) = 2 := by
    change (A.left.r i).val ^ (2 ^ k) = 2
    rw [← Units.val_pow_eq_pow_val, A.left.power, ha]
  have hright : (actual ν c i A.right).r i ^ (2 ^ k) = 1 := by
    change (A.right.r i).val ^ (2 ^ k) = 1
    rw [← Units.val_pow_eq_pow_val, A.right.power, hb]
  dsimp only
  rw [cancel p c D c' E A A' B b hv hx hz hz', ← map_inv]
  exact dyadic p h₂ (IsPrimitiveRoot.coe_units_iff.mpr A.left.primitive)
    hl hr hleft hright D (Fin E)

end
end SectionConjecture.LogBound.TerminalFrames
