import SectionConjecture.LogBound.TorusActions.Projection
import SectionConjecture.LogBound.TorusActions.Entries
import SectionConjecture.LogBound.TorusActions.Choice

/-!
# Reconcile all the D blocks

Apply Addendum `prop:L202` (2) to the common scalar action on the
full list of duplicate coefficients in `lem:coefs`.
-/

namespace SectionConjecture.LogBound.TorusActions

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm

variable {K : Type} [Field K] {n : ℕ} [NeZero n] {I J : Type} (s : Shape)
  (E : J ≃ I × s.Pin)

open MvPolynomial PathCoordinates

variable {h : ℕ} (e : s.Y ≃ Fin h)
  {y : s.Q → Kˣ} (a b c : Endpoint n y)

/-- The coefficient list of all D blocks, with the shifts supplied
by one pair of torus markings. -/
def copies : AddAut (J → ZMod n) := onParts s E (Endpoint.change s a b)

/-- The path-side polynomial formula, read separately on every
copy, determines the full torus transformation. -/
theorem determines {x z : J → ZMod n}
    (he : ∀ i, read s e (part s E z i) =
      (a.ratio b).val ^ s.D •
        aeval ((Endpoint.onPath s e a).coords (Endpoint.onPath s e b))
          (read s e (part s E x i))) :
    copies s E a b x = z := by
  apply parts s E
  intro i
  apply read_injective s e
  rw [copies, onParts_apply, Endpoint.same, he]

/-- The full change factors through any internal marking, without
a compatibility condition on the intermediate variable roots. -/
theorem factor (x : J → ZMod n) :
    copies s E b c (copies s E a b x) = copies s E a c x := by
  apply parts s E
  intro i
  rw [copies, onParts_apply, copies, onParts_apply, copies, onParts_apply]
  exact Endpoint.twice s (Fintype.equivFin _) a b c _

/-- Changing the field of realization does not change any coefficient
of the transformation. -/
theorem image {L : Type} [Field L] (f : K →+* L) :
    copies s E (a.image f) (b.image f) = copies s E a b := by
  unfold copies Endpoint.change
  rw [Endpoint.image_ratio, Endpoint.image_offsets]

end
end SectionConjecture.LogBound.TorusActions
