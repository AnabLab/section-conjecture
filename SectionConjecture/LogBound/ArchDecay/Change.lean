import SectionConjecture.LogBound.Construction.Programs

/-!
# Tail control after an identification of presents

Lemma 22.1 (`lem:compile5`) and §23.7. To use the
estimates for the forward list in both directions, identify
the presents while preserving volume differences. There
is no need to identify the individual volumes.
-/

namespace SectionConjecture.LogBound.ArchDecay

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel Schanuel.ShiftedLattice
open Flags Volume Construction
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

variable {n : ℕ} {P C : Operands.{1} n} {D : Decay}

/-- Translating the second point gives the entire call function. -/
theorem calls (c : Present P C) (i : Fin n) (x y : P.X i) :
    call (c.e i x) (c.e i y) = call x y := by
  funext q
  rw [call_eq_gap, call_eq_gap, gap, gap, ← c.translates, ← OrderIso.map_sup, c.volume]

/-- Pass the directed bounds in both orders to the operands
used for the integration. -/
theorem change (c : Present P C) (h : P.Controlled D ∧ P.reverse.Controlled D) :
    C.Controlled D ∧ C.reverse.Controlled D := by
  have he (i : Fin n) (x y : P.X i) :
      tail (c.e i x) (c.e i y) = tail x y := by
    funext q
    simp only [tail, calls c]
  constructor
  · intro i M hM
    rw [← c.scale, ← c.first, ← c.second, he]
    exact h.1 i M hM
  · intro i M hM
    change tail (C.y i) (C.x i) (C.R * M) / C.R ≤ D.bound M
    rw [← c.scale, ← c.first, ← c.second, he]
    exact h.2 i M hM

end
end SectionConjecture.LogBound.ArchDecay
