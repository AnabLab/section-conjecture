import SectionConjecture.LogBound.PriceChange.TerminalPieces
import SectionConjecture.LogBound.PriceChange.ScheduledFare
import SectionConjecture.LogBound.PriceChange.RampBudget
import SectionConjecture.LogBound.PriceChange.CommonPayments
import SectionConjecture.LogBound.CostedLists.PacketRates

/-!
# The price of the issued terminal page on the arc

Trchoice 61–107, trcal 194–258. Work on the issued labels, before a
path or a port is chosen. Only the first step uses the ramp. Every other
step can use a pole on the deep coordinate and one on time.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.PriceChange.TerminalBudget

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Groups
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds PriceBounds ScalarSteps
open PadicSchanuel FourierFrames Polylogarithm TorusActions TorusCovariance
open CostedLists

variable {Y K : Type} [Field K] [NumberField K] {e : Y → ℕ+}
    {k : ℝ} {N r i extra : ℕ} (orders : SharedOrders k N)

private theorem tail_price (b : GrowthBudget K e)
    (w : Fin extra → GrowthBudget K e) (h : ∀ j, w j ≤ b) :
    (List.ofFn w).foldr GrowthBudget.merge 0 ≤ b.dilate extra := by
  induction extra with
  | zero =>
    rw [List.ofFn_zero, List.foldr_nil]
    exact (b.dilate 0).nonneg
  | succ n ih =>
    have hd : b.dilate (n + 1) = b.merge (b.dilate n) := by
      rw [Nat.add_comm n 1, GrowthBudget.dilate_add, GrowthBudget.dilate_one]
    rw [List.ofFn_succ, List.foldr_cons, hd]
    exact GrowthBudget.merge_mono (h 0) (ih _ fun j => h j.succ)

/-- The price bound on the issued page, with the given pure-step
budget paid exactly once per remaining coordinate. -/
theorem Schedule.fromPieces_le {X : Type} [Fintype X] [DecidableEq X]
    (r i : ℕ) (u : Fin (extra + 1) → Piece K e (Fin (Calendar.width orders r i) × X))
    {R Q : GrowthBudget K e} (first : (u 0).cost ≤ R)
    (rest : ∀ j : Fin extra, (u j.succ).cost ≤ Q) :
    (Schedule.fromPieces orders r i u).cost ≤ sharedFare extra R Q := by
  rw [Schedule.fromPieces_cost, List.ofFn_succ, List.foldr_cons]
  exact GrowthBudget.merge_mono first (tail_price Q _ rest)

variable [Fintype Y] [DecidableEq Y] {S : Y → ℝ}

private theorem piece_cap (hk : 2 ≤ k) (hi : orders.start ≤ i) (hS : 0 ≤ S)
    (x y : Y) (u : GrowthBudget K e)
    (hm : u.m ≤ axes e x y (1 + 3 * Calendar.width orders r i)) :
    tick i * (5 * u.pit S) ≤ signal k r * (60 * (S x + S y) / k ^ 9) := by
  have hp := (ramp_common (u := fun _ : Unit => (1 : Air Y K Unit))
    (Calendar.width orders r i) x y (fun _ => u)
    (fun _ => hm) (fun _ => u.carries_one)).2 S hS
  rw [Finset.sup_const Finset.univ_nonempty] at hp
  exact ramp_cap x y orders hk hi hS hp

/-- Substitute the three actual depths of the leading chart into the
terminal test for its own schedule. The common chart uses zero. -/
theorem sharedFare_pit {rt : PacketRates} {g Cr : ℝ}
    (paid : rt.Paid k g) (hCr : 1 ≤ Cr) (copies : rt.Covers k ((extra : ℝ) * Cr))
    (hk : 2 ≤ k) (hi : orders.start ≤ i) (hS : 0 ≤ S) (x y t : Y)
    (hx : S x ≤ rt.ceiling * k) (hy : S y ≤ rt.ceiling * k) (ht : S t ≤ rt.ceiling * k)
    (R Q : GrowthBudget K e)
    (hr : R.m ≤ axes e x y (1 + 3 * Calendar.width orders r i))
    (hq : Q.m ≤ axes e x t (1 + 3 * Calendar.width orders r i)) :
    tick i * (5 * (sharedFare extra R Q).pit S) ≤ signal k r * 1 := by
  have cap := terminal_charge_le (zero_lt_two.trans_le hk) (Nat.cast_nonneg extra) hx hy ht
    (R₀ := 1) (by rw [mul_one]; exact (paid.copies hCr copies).2.2)
  apply le_trans _ (mul_le_mul_of_nonneg_left cap (signal_pos (one_lt_two.trans_le hk) r).le)
  have a := piece_cap orders hk hi hS x y R hr
  have b := mul_le_mul_of_nonneg_left (piece_cap orders hk hi hS x t Q hq)
    (Nat.cast_nonneg extra : (0 : ℝ) ≤ _)
  rw [sharedFare, GrowthBudget.pit_merge, GrowthBudget.pit_dilate]
  linarith only [a, b]

end SectionConjecture.LogBound.PriceChange.TerminalBudget
