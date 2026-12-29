import SectionConjecture.LogBound.BoundaryCosts.Book
import SectionConjecture.LogBound.PassiveWindows.Batch

/-!
# Measuring the tests selected by the pre-rotation book

The paired disk and the source program use different divisors. Only the auxiliary
comparison uses the disk divisor. Keep the actual source points, prices and order.
-/

namespace SectionConjecture.LogBound.PassiveWindows

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks
open Schanuel.Pairing WindowErrors FinitePanels Volume OperandTests
open scoped Classical

local instance : InterpolationSystem := recovery.sky

attribute [local instance] Arch.nonzero
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

/-- The panel divides by the signal of the paired disk divided by √2.
At the native exponent of §§19 and 21 this is twice the measured divisor
(`blueprint/Proof-NativePanel.md`, §1). -/
theorem panel_native {r : Regime} {k : ℝ} {d P m : ℕ} (a : ProductDisks.Chart r k P d)
    (h : a.R = signal k (m + 3)) :
    2 * signal k m = a.panel.R := by
  change _ = a.R / √2
  rw [h, signal_succ, signal_succ, signal_succ,
    mul_div_cancel_left₀ _ (by positivity : (√2 : ℝ) ≠ 0), ← mul_assoc,
    Real.mul_self_sqrt (by norm_num)]

private theorem rms_half {n : ℕ} (f : Fin n → ℝ) :
    Flags.rms (fun i => f i / 2) = Flags.rms f / 2 := by
  have h : Flags.meanSq (fun i => f i / 2) = Flags.meanSq f / 4 := by
    unfold Flags.meanSq
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  unfold Flags.rms
  rw [h, Real.sqrt_div (Flags.meanSq_nonneg f),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

private theorem rms_div_double {n : ℕ} (x D : Fin n → ℝ) (R : ℝ) :
    Flags.rms ((fun i => x i / (2 * R)) - fun i => D i / 2) =
      Flags.rms ((fun i => x i / R) - D) / 2 := by
  rw [← rms_half]
  congr 1
  funext i
  simp only [Pi.sub_apply]
  rw [sub_div, div_div, mul_comm R 2]

variable {α : Type} {u v : Term α} {d n : ℕ} {r : Regime} {k : ℝ}
    {q : ProductDisks.Grouped r k d} [NeZero q.P]
    {p : ∀ j, Factors (q.v j)} (a : ∀ j, Terms u v (p j))
    (e : Fin n ≃ Fin q.n) {R : ℝ} (hn : 0 < n) (hr : 0 < R)
    (b : ∀ j, Hall (q.v j).F.C ((q.v j).Y ◇ (p j).q.reg))

/-- The measured source distance when the native panel divides by twice the source signal.
The window error is charged twice, and the other errors are already in source units.
See `blueprint/Proof-NativePanel.md` §2 and manuscript §§21 and 23.8. -/
theorem close_native {δ η β ρ : ℝ} (z : UnitAddTorus (Fin d)) (D : Fin n → ℝ)
    (hδ : 0 ≤ δ) (hR : ∀ j, 2 * R = (q.v j).panel.R)
    (hc : ∑ j, ((p j).program.cost z) ^ 2 ≤ q.m * (δ * R) ^ 2)
    (hp : Flags.rms (q.read z) < η)
    (hs : Flags.rms (fun i => let j := (q.order (e i)).1
      dist (p j).b (b j) / R) ≤ β)
    (hd : Flags.rms ((fun i => let j := (q.order (e i)).1
      (a j).geometric (b j) / R) - D) ≤ ρ) :
    Flags.rms ((endpoints a e hn hr).distances - D) < δ + 2 * η + (β + ρ) := by
  have hr₂ : 0 < 2 * R := by positivity
  have hcost : ∑ j, ((p j).program.cost z) ^ 2 ≤ q.m * (δ / 2 * (2 * R)) ^ 2 := by
    rwa [show δ / 2 * (2 * R) = δ * R by ring]
  have hs₂ : Flags.rms (fun i => let j := (q.order (e i)).1
      dist (p j).b (b j) / (2 * R)) ≤ β / 2 := by
    have he := rms_div_double (fun i => let j := (q.order (e i)).1
      dist (p j).b (b j)) (0 : Fin n → ℝ) R
    simp only [Pi.zero_apply, zero_div, show (fun _ : Fin n => (0 : ℝ)) = 0 from rfl,
      sub_zero] at he
    rw [he]
    exact div_le_div_of_nonneg_right hs (by norm_num)
  have hd₂ : Flags.rms ((fun i => let j := (q.order (e i)).1
      (a j).geometric (b j) / (2 * R)) - fun i => D i / 2) ≤ ρ / 2 := by
    rw [rms_div_double]
    exact div_le_div_of_nonneg_right hd (by norm_num)
  have h := close a e hn hr₂ b z (fun i => D i / 2) (div_nonneg hδ (by norm_num))
    hR hcost hp hs₂ hd₂
  let x (i : Fin n) := dist ((endpoints a e hn hr).x i) ((endpoints a e hn hr).y i)
  change Flags.rms ((fun i => x i / (2 * R)) - fun i => D i / 2) <
    δ / 2 + η + (β / 2 + ρ / 2) at h
  rw [rms_div_double] at h
  change Flags.rms ((fun i => x i / R) - D) < _
  linarith only [h]

section Tests

variable {h D m : ℕ} (Q : Request h D × Test → Grouped r k d)
    {η : ℝ} (hη : 0 < η) (he : r.ε ≤ Book.accuracy (η / 2) (5 * Request.count h D))
    (i : Request h D × Test) [NeZero (Q i).P]
    {p : ∀ j, Factors ((Q i).v j)} (a : ∀ j, Terms u v (p j))
    (e : Fin n ≃ Fin (Q i).n) (hn : 0 < n) (hr : 0 < R)
    (b : ∀ j, Hall ((Q i).v j).F.C (((Q i).v j).Y ◇ (p j).q.reg))

/-- The good phase of this one book pays the whole phase contribution `η` at
every request and test. Both the endpoints and the remaining three estimates
use the original source divisor, as required in `Measures.of_sources`
(trchoice 425–442 and `blueprint/Proof-NativePanel.md` §§1–3). -/
theorem close_ofTests {δ β ρ ε : ℝ} (z : UnitAddTorus (Fin d)) (x : Fin n → ℝ)
    (hz : (Book.ofTests Q hη he).list.Good z)
    (hR : R = signal k m) (hv : ∀ j, ((Q i).v j).R = signal k (m + 3))
    (hδ : 0 ≤ δ) (hw : δ + η + (β + ρ) ≤ ε)
    (hc : ∑ j, ((p j).program.cost z) ^ 2 ≤ (Q i).m * (δ * R) ^ 2)
    (hs : Flags.rms (fun l => let j := ((Q i).order (e l)).1
      dist (p j).b (b j) / R) ≤ β)
    (hd : Flags.rms ((fun l => let j := ((Q i).order (e l)).1
      (a j).geometric (b j) / R) - x) ≤ ρ) :
    Flags.rms ((endpoints a e hn hr).distances - x) ≤ ε := by
  have hp := (Book.ofTests_good Q hη he z).mp hz i
  have hdiv (j) : 2 * R = ((Q i).v j).panel.R := by
    rw [hR]
    exact panel_native _ (hv j)
  have hc' := close_native a e hn hr b z x hδ hdiv hc hp hs hd
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hc'
  exact hc'.le.trans hw

end Tests

end
end SectionConjecture.LogBound.PassiveWindows
