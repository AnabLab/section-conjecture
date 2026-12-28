import SectionConjecture.LogBound.CostedLists.PacketTable
import SectionConjecture.LogBound.PriceChange.ChargedPool
import SectionConjecture.LogBound.PriceChange.ShotAllowance

/-!
# Prepay the moving slope on the clock and on the ordinary axes

Trchoice 34–60. The same component applies with height one at the
algebraic origin, where only the order and the arc truncation vary.
Elsewhere pay at the height of the divided points. The finite family
used in the coefficient comprises the original lifts and seeds.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.CostedLists.PacketTable

open OAI.NumberTheory.Transcendence PeriodBounds Arith HodgeBounds
open VolumeComparison Puiseux MarkedSystems PuiseuxBounds
open CompositeHeights (Airy)
open SeedEstimates.ArchSlice MovingGates

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    (t : PacketTable I J L) (l : L)
    {k d H C A : ℝ} (hk : 1 ≤ k) (hd : 0 ≤ d) (hH : 1 ≤ H)
    (hc : 0 ≤ C) (ha : 0 ≤ A)

section Wires
include hk hd hH hc ha

/-- The coefficient in the finite table is fixed before the levels.
The slope price includes the extra archimedean unit. -/
theorem wire_component (he : C + A + d + 4 ≤ t.cost l) (hp : 2 ≤ t.power l)
    {b : ℝ} (hb : b ≤ A * (1 + Real.log k) ^ 2 +
      (C * (1 + Real.log k) * H + 1 + d + 2 * (1 + Real.log k))) :
    t.rates.Covers k ((b + 1) / H) := by
  set x := 1 + Real.log k
  have hx : 1 ≤ x := le_add_of_nonneg_right (Real.log_nonneg hk)
  have hx₂ : 1 ≤ x ^ 2 := one_le_pow₀ hx
  have h₂ : x ≤ x ^ 2 := le_self_pow₀ hx (by decide)
  have H₀ := zero_lt_one.trans_le hH
  have hA := le_mul_of_one_le_right (mul_nonneg ha (sq_nonneg x)) hH
  have hC := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hc) H₀.le
  have h₁ := one_le_mul_of_one_le_of_one_le hx₂ hH
  have h₃ := le_mul_of_one_le_right hd h₁
  have h₄ := h₂.trans (le_mul_of_one_le_right (sq_nonneg x) hH)
  apply t.component l
  calc
    _ ≤ (C + A + d + 4) * x ^ 2 := by
      rw [div_le_iff₀ H₀]
      linarith only [hb, hA, hC, h₁, h₃, h₄]
    _ ≤ _ := mul_le_mul he (pow_le_pow_right₀ hx hp) (sq_nonneg _) (by linarith)

/-- One allowance for all charts with the indicated bounds, before
choosing a marking or even a place. At H = 1 this pays for the clock. -/
theorem covered_wires (he : C + A + d + 4 ≤ t.cost l) (hp : 2 ≤ t.power l)
    (major arc : Airy qbar)
    (hm : Emb.Budget major.val (C * (1 + Real.log k) * H))
    (hs : Emb.Budget arc.val (A * (1 + Real.log k) ^ 2)) :
    ∃ P : Airy qbar, t.rates.Covers k ((Emb.mean qbar P.val + 1) / H) ∧
      ∀ {X Y : Type} [Fintype Y] (w : Ink X) (U B : Airy qbar) (n : ℕ),
        geo (fun _ : Y => 1) (fun _ => 1) ≤ d → (n : ℝ) ≤ k ^ 2 →
        (∀ v, U v + w.s v ≤ major v) → (∀ v, B v ≤ arc v) →
        ∀ v, newRate Y w U B n v ≤ P v := by
  obtain ⟨P, hP, hall⟩ := Wire.joint_allowance major arc hk hd hm hs
  exact ⟨P, t.wire_component l hk hd hH hc ha he hp hP.cost, hall⟩

end Wires

open OAI.AlgebraicGeometry.ZilberPink Transport Adapter SeedEstimates

include hk hd hc ha in
/-- At the arc, the ink for the scalar pool already majorizes the
original frame on every seed. Add the inverse once at the same
origin. No factor for the height of the moving point occurs here. -/
theorem covered_clock (inv arc : Airy qbar) (p : Pool) {depth R : ℕ}
    (he : C + R + A + d + 4 ≤ t.cost l) (hp : 2 ≤ t.power l)
    (hi : Emb.Budget inv.val C) (hs : Emb.Budget arc.val (A * (1 + Real.log k) ^ 2))
    (paid : p.Charged depth (1 + Real.log k) R) :
    ∃ P : Airy qbar, t.rates.Covers k ((Emb.mean qbar P.val + 1) / 1) ∧
      ∀ {X Y : Type} [Fintype Y] (w : Ink X) (U B : Airy qbar) (n : ℕ),
        geo (fun _ : Y => 1) (fun _ => 1) ≤ d → (n : ℝ) ≤ k ^ 2 →
        (∀ v, U v ≤ inv v) → (∀ v, w.s v ≤ p.w.z v) → (∀ v, B v ≤ arc v) →
        ∀ v, newRate Y w U B n v ≤ P v := by
  have frame : Emb.Budget p.w.s.val (R * (1 + Real.log k)) :=
    ⟨p.w.s.light, p.w.s.nonneg, paid.low⟩
  have main : Emb.Budget (inv + p.w.s).val ((C + R) * (1 + Real.log k) * 1) := by
    refine (hi.add frame).mono ?_
    rw [mul_one, add_mul]
    exact add_le_add (le_mul_of_one_le_right hc paid.budget) le_rfl
  obtain ⟨P, hP, applyAt⟩ := t.covered_wires l hk hd le_rfl (add_nonneg hc (Nat.cast_nonneg R))
    ha he hp (inv + p.w.s) arc main hs
  refine ⟨P, hP, ?_⟩
  intro X Y _ w U B n hgeo hn hu hw hb
  exact applyAt w U B n hgeo hn (fun v =>
    add_le_add (hu v) ((hw v).trans (p.w.zs v))) hb

end SectionConjecture.LogBound.CostedLists.PacketTable
