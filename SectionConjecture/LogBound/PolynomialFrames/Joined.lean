import SectionConjecture.LogBound.PolynomialFrames.Larger
import SectionConjecture.LogBound.PolynomialFrames.Wire

/-!
# Identify the combined scalar columns

Section 18 (`sec:code4`) and Addendum `prop:L202` (2). Use
the actual indexing of the duplicate D columns. The same vector
carries both scalar lists.
-/

namespace SectionConjecture.LogBound.PolynomialFrames

noncomputable section

open OAI.NumberTheory.Transcendence PolyAction MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

variable {A I : Type} [CommRing A] [Fintype I] [DecidableEq I]
  (s : Shape) (h : 1 < s.D) (y : s.Y)

open Matrix TorusActions PolynomialCopies

variable {J : Type} {d n : ℕ} (E : J ≃ I × s.Pin)
  (x : s.S → ZMod n) (D : J → ZMod n) (z : s.O → Mon s.Q d → ZMod n)

/-- Place all ordinary inputs in the enlarged shape at once. -/
def joined : (model s h y I).Wire → ZMod n :=
  entries s h y x (part s E D) (pad s z)

/-- These columns lie in the original register as soon as the
padded degree is strictly larger than the degree cutoff. -/
theorem inside (hd : d < s.R) :
    Inside s h y I (joined s h y E x D z) :=
  ⟨x, part s E D, pad s z, trimmed s z hd, rfl⟩

/-- Recover every original entry from an equality in the larger shape. -/
theorem reflect (hd : d ≤ s.R)
    {x' : s.S → ZMod n} {D' : J → ZMod n} {z' : s.O → Mon s.Q d → ZMod n}
    (he : joined s h y E x D z = joined s h y E x' D' z') :
    x = x' ∧ D = D' ∧ z = z' := by
  have hi : inputs s h y x (part s E D) = inputs s h y x' (part s E D') :=
    funext fun j => congrFun he (.inr j)
  obtain ⟨hx, hD⟩ := (identify s h y x (part s E D)).mp hi
  refine ⟨hx, parts s E (congrFun hD), ?_⟩
  have ho : pad s z = pad s z' := funext fun j => congrFun he (.inl j)
  funext o
  have he' : fromCoeffs (z o) = fromCoeffs (z' o) := by
    rw [← padded s z hd, ho, padded s z' hd]
  rw [← coeffVec_fromCoeffs (z o), he', coeffVec_fromCoeffs]

variable [NeZero n] {K : Type} [Field K] {q : s.Q → Kˣ} (a b : Endpoint n q)

omit [Fintype I] [DecidableEq I] in
/-- The automorphism used for all D entries, with the offset
of the original polynomial family. -/
theorem partwise :
    pins s (part s E D) (a.ratio b) (a.offsets b) =
      part s E (copies s E a b D) := by
  funext i
  rw [copies, onParts_apply]
  rfl

/-- Exact covariance on the original columns under the change of
roots. In particular the two output slots do not mix. -/
theorem columns (hd : d ≤ s.R) :
    wire (model s h y I) (a.ratio b) (a.offsets b) (joined s h y E x D z) =
      joined s h y E (factors s x (a.ratio b)) (copies s E a b D)
        (fun o => column (a.ratio b) d (a.offsets b) (z o)) := by
  rw [joined, complete, compatible s _ _ _ hd, partwise]
  rfl

end
end SectionConjecture.LogBound.PolynomialFrames
