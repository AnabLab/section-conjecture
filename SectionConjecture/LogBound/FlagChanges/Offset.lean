import SectionConjecture.LogBound.Markings.Levels
import SectionConjecture.LogBound.ShortTranslations.Frame

/-!
# From a marked short torsion point to every admissible offset

Proposition 12.1, (12.4) and Addendum Proposition `prop:L202`.
-/

namespace SectionConjecture.LogBound.FlagChanges

noncomputable section

open Marking ShortTranslations

variable {h d b m N : ℕ} {A : Type} [AddCommGroup A]

/-- Both the full-band translation and the short torsion difference
are obtained by reducing a single displacement in the common basis.
The order of the terms is common minus split. -/
def Offset (B : Basis h N A) (common split : A) (c : Fin h → ZMod (2 ^ b)) : Prop :=
  ∃ v : Fin h → ℤ, c = reduce (2 ^ b) v ∧ common = split + B.map (reduce N v)

/-- Uniqueness of the short torsion label forces agreement to
any depth supplied by N, for *every* compatible displacement.
The band itself may be longer than the supplied digits. -/
theorem agreement {B : Basis h N A} {common split : A} {c : Fin h → ZMod (2 ^ b)}
    (hc : Offset B common split c) {ν : Request h d}
    (he : common = split + B.map (reduce N fun i => ν.exp i)) (hm : 2 ^ m ∣ N) :
    Agrees m ν c := by
  obtain ⟨v, rfl, hv⟩ := hc
  have h := B.inj (add_left_cancel (hv.symm.trans he))
  intro i
  have hi : ((v i - ν.exp i : ℤ) : ZMod N) = 0 := by
    rw [Int.cast_sub, sub_eq_zero]
    exact congrFun h i
  obtain ⟨q, hq⟩ := dvd_trans (show (↑(2 ^ m : ℕ) : ℤ) ∣ N from Int.natCast_dvd_natCast.mpr hm)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi)
  refine ⟨(q : ZMod (2 ^ b)), ?_⟩
  change _ = (v i : ZMod (2 ^ b)) - ν.exp i
  rw [nsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul, ← hq, Int.cast_sub, Int.cast_natCast]

end
end SectionConjecture.LogBound.FlagChanges
