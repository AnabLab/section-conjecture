import SectionConjecture.LogBound.TargetAccuracy.Length
import SectionConjecture.LogBound.TargetAccuracy.Payment

/-!
# Exact targets at the price of the realization error

Appendix A (`eq:realucal`) and the error accounting in §23.8.
The geometric column in Lemma 17.1 is fixed before choosing
finite representatives. Correct their lengths in the lattice
of the program. Keep both compiled operands and the whole
list of private phase tests unchanged.
-/

namespace SectionConjecture.LogBound.TargetAccuracy

noncomputable section
open Flags Volume OperandTests Construction
open OAI.NumberTheory.Transcendence.Schanuel
open CAT ShiftedLattice
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

variable {n d : ℕ} {C : ComplexList d} {w : UnitAddTorus (Fin d)}
    {Q : Operands.{1} n} {σ β ρ : ℝ}

variable [∀ i, CAT.Space (Q.X i)]

/-- Transfer to the exact length, moving only the first operand
of the realized pair. The intermediate point moves by at most
the same amount. Each private phase test still applies. -/
theorem replace (a b t : OperandTests.Points Q)
    (hb : 0 ≤ β) (hr : 0 ≤ ρ) (hs : β + ρ ≤ σ)
    (h₁ : a.Close b β) (h₂ : b.Targets t C w σ)
    (D : Fin n → ℝ) (hD : ∀ i, 0 ≤ D i)
    (he : ∑ i, |dist (t.x i) (t.y i) ^ 2 - D i ^ 2| ≤ n * (ρ * Q.R) ^ 2) :
    ∃ b' t' : OperandTests.Points Q, a.Close b' σ ∧ b'.Targets t' C w σ ∧
      (∀ i, dist (t'.x i) (t'.y i) = D i) ∧
      (∀ i, dist (b.x i) (b'.x i) ≤ dist (t.x i) (t'.x i)) ∧
      t.Close t' ρ := by
  choose z hz hc using fun i => adjust (t.x i) (t.y i) (D i) (hD i)
  choose m hm hv using fun i => through (b.x i) (z i)
    (dist_nonneg (x := t.x i) (y := z i)) (dist_nonneg (x := b.x i) (y := t.x i))
    ((dist_triangle (b.x i) (t.x i) (z i)).trans (add_comm _ _).le)
  have hR := Q.positive
  have hcost : ∑ i, dist (t.x i) (z i) ^ 2 ≤ n * (ρ * Q.R) ^ 2 :=
    (Finset.sum_le_sum fun i _ => hc i).trans he
  refine ⟨⟨m, b.y⟩, ⟨z, t.y⟩, ⟨?_, ?_⟩, ⟨?_, h₂.2⟩, hz, hm, hcost, ?_⟩
  · refine pay Q.pos (mul_nonneg hb hR.le) (mul_nonneg hr hR.le)
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hs hR.le)
      (fun _ => dist_nonneg) ?_ h₁.1 hcost
    intro i
    exact (dist_triangle _ (b.x i) _).trans (add_le_add le_rfl (hm i))
  · have hbs := (le_add_of_nonneg_right hr).trans hs
    exact h₁.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hb hR.le)
        (mul_le_mul_of_nonneg_right hbs hR.le) 2) (by positivity))
  · exact inherit_test h₂.1 (fun _ => div_nonneg dist_nonneg hR.le)
      (fun i => div_le_div_of_nonneg_right (hv i) hR.le)
  · change ∑ i, dist (t.y i) (t.y i) ^ 2 ≤ n * (ρ * Q.R) ^ 2
    simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    positivity

end
end SectionConjecture.LogBound.TargetAccuracy
