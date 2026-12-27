import SectionConjecture.LogBound.PriceChange.TerminalModes
import SectionConjecture.LogBound.PriceChange.TransportGate
import SectionConjecture.LogBound.ArchDecay.Composite

/-!
# Rate bounds of the scheduled terminal gate

Trmean 111–131, trchoice 100–117 and Addendum (W5). The terminal gate of a fixed tag
list inserts an idle Taylor slot for each step and changes register order around it.
Both are free for the operator norm bounds of `ArchDecay.Within`, so the gate and its
inverse have the sum of the individual rate bounds.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT
open HodgeBounds.DiagramBounds PriceBounds ScalarSteps
open scoped Matrix.Norms.L2Operator

namespace Physical

variable {ι : Type} {W : Env ι} {M Q T V Y : ThermalReg W.thermalScale}

/-- Changing register order around a gate keeps both of its rate bounds. -/
theorem perm_within (ρ : ∀ i, T i ≃ V i) {g : V ⇝ V} {a : ℝ} (h : ArchDecay.Within g a) :
    ArchDecay.Within (MatrixIso.perm (X := T) ρ ⨟ g ⨟ invG (MatrixIso.perm (X := T) ρ)) a := by
  have key (i : ι) (A : Matrix (V i) (V i) ℂ) :
      ‖(ρ i).symm.pmat ℂ * A * (ρ i).pmat ℂ‖ ≤ ‖A‖ := by
    have e := Equiv.reindex_pmat (R := ℂ) (ρ i).symm (ρ i).symm A
    rw [Equiv.symm_symm] at e
    rw [← e, Matrix.l2_opNorm_reindex]
  refine ⟨fun ε hε => (h.1 ε hε).mono fun i hi => (key i (g.mat i)).trans hi,
    fun ε hε => (h.2 ε hε).mono fun i hi => ?_⟩
  change ‖(ρ i).symm.pmat ℂ * (g.back i * (ρ i).pmat ℂ)‖ ≤ _
  rw [← Matrix.mul_assoc]
  exact (key i (g.back i)).trans hi

/-- Both factors of `follow` insert an idle register and change register order, so the
earlier product and the new step add their rate bounds. -/
theorem follow_within {g : Q ◇ Y ⇝ Q ◇ Y} {h : M ◇ Y ⇝ M ◇ Y} {a b : ℝ}
    (hg : ArchDecay.Within g a) (hh : ArchDecay.Within h b) :
    ArchDecay.Within (follow g h) (a + b) := by
  obtain ⟨ρ, hs⟩ : ∃ ρ,
      ScalarSteps.slotOrder (W := W) (A := M) (Y := Q) (Q := Y) = MatrixIso.perm ρ :=
    ⟨_, by rw [ScalarSteps.slotOrder, MatrixIso.perm_swapG, MatrixIso.perm_idG,
      MatrixIso.perm_par, MatrixIso.perm_assocG, MatrixIso.perm_seq]⟩
  rw [follow, hs, MatrixIso.perm_assocG]
  exact (perm_within _ (interposed_within M hg)).seq (perm_within _ (interposed_within Q hh))

end Physical

namespace Schedule

variable {k : ℝ} (c : GateScale k) {L : ℕ} (orders : SharedOrders k L) (r : ℕ)
    (Y : ThermalReg c.pod.W.thermalScale) {E : Type} {m : ℕ}

local notation "H₀" n:max => Safe.post (transportModes c orders r n)

/-- The actual terminal gate and its inverse have the sum of the individual
rate bounds. Idle Taylor slots and changes of register order are free. -/
theorem gate_within (g : E → (H₀ 0 ◇ Y ⇝ H₀ 0 ◇ Y))
    (t : Fin (m + 1) → E) (fee : Fin (m + 1) → ℝ)
    (step : ∀ j, ArchDecay.Within (W := c.pod.W) (g (t j)) (fee j)) :
  ArchDecay.Within (W := c.pod.W) (gate c orders r Y g t) (∑ j, fee j) := by
  induction m with
  | zero =>
    rw [gate, Fin.sum_univ_one]
    exact step 0
  | succ m ih =>
    rw [gate, Fin.sum_univ_succ, add_comm (fee 0)]
    exact Physical.follow_within (ih (Fin.tail t) (Fin.tail fee) fun j => step j.succ) (step 0)

end Schedule

end
end SectionConjecture.LogBound.PriceChange.TerminalBudget
