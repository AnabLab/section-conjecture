import SectionConjecture.LogBound.InternalSheets.RowControl
import SectionConjecture.LogBound.ArchOutput.Samples

/-!
# Internal limits on the scheduled complex grid

Trmean 239–253, 277–313 and trmark 437–479. Work on the actual
compiled windows at the selected replica. The bank and temperature
vary with the cloud index. The size, gate and score bounds are fixed
in signal units before taking the internal limit.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.WindowPrice

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open Schanuel.ThermalPrice Pivot Filter
open PriceRows MarkedCatalogue InternalSheets
open scoped Classical

variable {α : Type} {u v : Term α}
    {p k D N A : ℝ} {j : ℕ} {hk : 2 ≤ k}

/-- The struck row admits the same uniform estimate as the trace
on the negative sheets. A strike changes the second set of scores. -/
def Reading.HeatedAt [Presentation.Sound] (a : Reading u v p) (hk : 2 ≤ k) (j : ℕ) (D N A q : ℝ) : Prop :=
  ∀ᶠ i in a.W.U, ∃ b : ℕ,
    let d := units hk b j
    let t := A * d.R / d.lam
    (a.W.bell i).t = d.lam ∧ (a.S.bank i).Heated d N ∧
    BankSize k b j D (a.R i) ∧
    Bounds ((strike a.S q).T i) (Real.exp t) (Real.exp t) t

private theorem internal_control {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    {B : Scored.Bank X} {t q : ℝ} (u v : Term α)
    {δ : Branch α} (eq : δ = SignalTerms.scores 1 (-q) (Branch.compile v))
    (T : Stack.Window B t (Branch.compile u) δ) {b : ℕ}
    (z : VolumeData) (hz : z.t = (units hk b j).lam)
    (hB : B.Heated (units hk b j) N) (size : BankSize k b j D X)
    (hD : 8 * D + 2 ≤ N) (hn : (u.size + v.size : ℝ) + 2 ≤ N)
    (hA : 0 ≤ A)
    (bounds : let x := A * (units hk b j).R / (units hk b j).lam
      Bounds T (Real.exp x) (Real.exp x) x) :
    T.internal.Control z (k / 2) (PeriodBounds.signal k j)
      (rowControl N (rowRate (u.size + v.size) A)) := by
  subst δ
  let d := units hk b j
  let n := u.size + v.size
  have h : A ≤ rowRate n A := le_max_left _ _
  have step : A * d.R / d.lam ≤ rowRate n A * d.R / d.lam :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h d.R_pos.le) d.lam_pos.le
  have bound := Real.exp_le_exp.mpr step
  have hF := format_of_heated u v q hB size hD hn
    (show N ^ 2 ≤ rowControl N (rowRate n A) from le_max_left _ _) z hz
  obtain ⟨h₁, h₂⟩ := rowControl_size d N (hA.trans h)
    bounds.nonneg (Real.exp_pos _).le (coef_le_rowRate d u v q A le_rfl) bound bound step
  exact control hF bounds (by rw [hz]; exact h₁) (by rw [hz]; exact h₂)

variable [Presentation.Sound] {a : Reading u v p} {q : ℝ}

/-- Convergence at the very strike applied to the scheduled window. -/
theorem Reading.HeatedAt.converges (h : a.HeatedAt hk j D N A q)
    (hD : 8 * D + 2 ≤ N) (hn : (u.size + v.size : ℝ) + 2 ≤ N) (hA : 0 ≤ A) :
    a.Converges q := by
  refine a.converges_of_control q (k := k / 2) (r := PeriodBounds.signal k j)
    (E := rowControl N (rowRate (u.size + v.size) A)) ?_
  filter_upwards [h] with i hi
  obtain ⟨b, hz, hB, size, bounds⟩ := hi
  exact internal_control u v (FullRows.compile_bump v (-q)) ((strike a.S q).T i)
    (a.W.bell i) hz hB size hD hn hA bounds

/-- On the original sampled trial the same hypotheses give the
complex boundedness field of `ValuedWindow.Rows` at its actual price. -/
theorem Samples.heated {n : ℕ} {c : Fin n → Reading u v p}
    {U : Ultrafilter ℕ} {z : ℕ → Signed.Block n}
    (hs : Samples U c q (fun l => (z l).source))
    (h : ∀ f, (c f).HeatedAt hk j D N A q)
    (hD : 8 * D + 2 ≤ N) (hn : (u.size + v.size : ℝ) + 2 ≤ N) (hA : 0 ≤ A) :
    ∀ f, ValuedWindow.Limited U (fun l => (z l).source.minus f) :=
  ArchOutput.Samples.infinite (b := z) hs (fun f => (h f).converges hD hn hA)

end
end SectionConjecture.LogBound.WindowPrice
