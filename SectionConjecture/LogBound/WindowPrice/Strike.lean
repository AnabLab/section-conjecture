import SectionConjecture.LogBound.Output.Limits

/-!
# Implement the threshold on the actual scored family

In (22.1) `eq:sign5` the second operand and the second bound both
move by the negative of the requested threshold. The leaf gates,
window projections and sources stay fixed. The charge in (22.2)
`eq:tworows` counts the original number of row blocks.
-/

open Matrix

namespace SectionConjecture.LogBound.WindowPrice

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open OAI.Analysis Filter Topology
open scoped Classical

open Output Output.Family Scored

variable {ι α : Type} {W : Env ι} {R : Reg ι} {u v : Term α}

/-- Place the threshold in all second-operand leaf scores and in its
own fill score, independently of the last gates. -/
def strike (S : Family W R u v) (q : ℝ) : Family W R u (v.bump (-q)) where
  bank := S.bank
  T i := {
    V := (S.T i).V
    P := (S.T i).P
    floor := fun b => if b then (S.T i).floor true + -q else (S.T i).floor false }
  mild := S.mild

/-- Moving the strikes does not change the number of rational equations. -/
theorem card_eq (v : Term α) (s : ℝ) :
    Fintype.card (Pivot.Branch.compile (v.bump s)).E =
      Fintype.card (Pivot.Branch.compile v).E := by
  induction v with
  | leaf => rfl
  | sup u v hu hv =>
    change Fintype.card ((Pivot.Branch.compile (u.bump s)).E ⊕
        (Pivot.Branch.compile (v.bump s)).E) =
      Fintype.card ((Pivot.Branch.compile u).E ⊕ (Pivot.Branch.compile v).E)
    rw [Fintype.card_sum, Fintype.card_sum, hu, hv]
  | inf u v hu hv =>
    change Fintype.card (Option ((Pivot.Branch.compile (u.bump s)).E ⊕
        (Pivot.Branch.compile (v.bump s)).E)) =
      Fintype.card (Option ((Pivot.Branch.compile u).E ⊕ (Pivot.Branch.compile v).E))
    rw [Fintype.card_option, Fintype.card_option, Fintype.card_sum, Fintype.card_sum, hu, hv]

/-- The coefficient of the score difference in (22.2) is fixed across strikes. -/
theorem weight_bump (u v : Term α) (s p : ℝ) :
    weight u (v.bump s) p = weight u v p := by
  simp only [weight, Stack.Window.Rows, Fintype.card_sum, Fintype.card_option, card_eq]

variable (S : Family W R u v) (q : ℝ)

/-- All leaf occurrences still see the same atoms. -/
theorem strike_series : (strike S q).series = S.series := rfl

/-- The first fill is unchanged. -/
theorem strike_first : (strike S q).base false = S.base false := rfl

variable [Presentation.Sound]

/-- The second expression carries the threshold once, including through
arbitrary joins and meets. -/
theorem strike_operand :
    ((strike S q).series.nested (v.bump (-q))).lat =
      shift (S.series.nested v).lat (-q) := by
  rw [strike_series, Pivot.Series.eval, Pivot.Series.eval]
  exact Term.interp_bump _ _ _ (fun _ _ => shift_inf ..) (fun _ _ => shift_sup ..)
    (fun _ _ => (shift_shift ..).symm)

/-- The independently generated second fill acquires exactly the same shift. -/
theorem strike_second :
    ((strike S q).base true).lat = shift (S.base true).lat (-q) := by
  rw [Family.base, Family.base, Rep.push_lat, Rep.push_lat, Lat.shift_eq, Lat.push_push]
  apply Lat.push_congr
  exact Eventually.of_forall fun i => (dilation_comp ..).symm

end
end SectionConjecture.LogBound.WindowPrice
