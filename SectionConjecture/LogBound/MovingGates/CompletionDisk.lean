import SectionConjecture.LogBound.MovingGates.LocalDisk

/-!
# Complete the small coordinates at the chosen embedding

Proof-ArcField §1. A coordinate approximated by the original
field can be used directly as a digit target after completion.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Ground.Rule

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds

variable {F : Type} [Field F] [NumberField F] {φ : F →+* qbar}
  {v : Emb qbar} {p : Nat.Primes} {b : ℕ} (U : Rule φ v p b)

theorem small_of_closure {x : closureAt v.base}
    (hx : x ∈ closure (Set.range (v.hom.comp φ))) (h : ‖x‖ < v.abv (φ U.t) ^ b) :
    ∃ y : Small φ v U.t b, y.val.val = algebraMap _ (completedAt v.base) x := by
  refine U.small_of_mem ?_ ((norm_algebraMap' (completedAt v.base) x).trans_lt h)
  refine map_mem_closure (continuous_algebraMap (closureAt v.base) (completedAt v.base)) hx ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨t, rfl⟩

end
end SectionConjecture.LogBound.MovingGates.Radial.Ground.Rule
