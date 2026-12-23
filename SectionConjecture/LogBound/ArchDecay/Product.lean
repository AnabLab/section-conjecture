import SectionConjecture.LogBound.ScanReading.Product
import SectionConjecture.LogBound.WireDecay.Chain

/-!
# Complex wire bounds for the clipped readings

Lemma 22.1 (`lem:compile5`). Use the actual template bound
of [S] on each warm active wire. The bank is tensored before
taking the present. Passive registers need no extra charge.
-/

namespace SectionConjecture.LogBound.ArchDecay

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.Window
open Schanuel.Circuit Schanuel.ShiftedLattice Filter
open Circuit.LatticeAction
open WireDecay (Bound decay)
open Volume (Decay)
open scoped Kronecker Classical

variable {ι α : Type} {W : Env ι} {X Y : ThermalReg W.thermalScale}
  [Presentation.Sound] [HasCellAction]

open ScanReading (Product)
variable {a b d : ℝ}

/-- The estimates are in raw units, before division by the
signal scale. Both directions are required. -/
structure Rate (G : Product W X) (d : ℝ) : Prop where
  positive : 0 < d
  inward : Bound d G.x (cellO W X)
  outward : Bound d (cellO W X) G.x

omit [Presentation.Sound] [HasCellAction] in
/-- Increase a distance bound in the exponential estimate.
This also covers coincident endpoints. -/
theorem widen {r : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (h : a ≤ d) :
    2 * a * Real.exp (-r / a) ≤ 2 * d * Real.exp (-r / d) := by
  rcases ha.eq_or_lt with he | hp
  · rw [← he, mul_zero, zero_mul]
    have := he.le.trans h
    positivity
  refine mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num))
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by linarith)
  rw [neg_div, neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left hr hp h)

/-- Use the exact distance formula for a single active slot. -/
theorem active (T : GHZ.System W) (hX : X.Warm) (t : ℝ) (hd : 0 < d)
    (h : X.rate * t ^ 2 ≤ d ^ 2) : Rate (Product.active T hX t) d := by
  have hdist : dist (T.ghz X t t) (T.ghz X 0 0) ≤ d := by
    apply le_of_sq_le_sq _ hd.le
    rw [T.dist_ghz_sq hX le_rfl le_rfl]
    linarith
  refine ⟨hd, ?_, ?_⟩
  · change Bound d (T.ghz X t t) (cellO W X)
    rw [← T.ghz_zero]
    intro r hr
    exact (T.call_decay hX le_rfl le_rfl hr).trans (widen hr dist_nonneg hdist)
  · change Bound d (cellO W X) (T.ghz X t t)
    rw [← T.ghz_zero]
    intro r hr
    exact (T.call_decay hX le_rfl le_rfl hr).trans
      (widen hr dist_nonneg ((dist_comm ..).trans_le hdist))

variable [HasInterchange] {F : Product W X} {G : Product W Y}

/-- Sum the bounds on active slots using the split of the strike. -/
theorem Rate.prod (h : Rate F a) (k : Rate G b) : Rate (F.prod G) (a + b) := by
  have he : cellO W (X ◇ Y) = cellO W X ⊠ cellO W Y := Anchor.base_pair X Y
  refine ⟨add_pos h.positive k.positive, ?_, ?_⟩
  · rw [he]
    exact h.inward.add k.inward h.positive k.positive (call_pack_le _ _ _ _)
  · rw [he]
    exact h.outward.add k.outward h.positive k.positive (call_pack_le _ _ _ _)

/-- The unused frequency register is a tensor at the origin. -/
theorem Rate.passive (h : Rate F d) (Y : ThermalReg W.thermalScale) :
    Rate ((Product.origin W Y).prod F) d := by
  have he : cellO W (Y ◇ X) = cellO W Y ⊠ cellO W X := Anchor.base_pair Y X
  refine ⟨h.positive, ?_, ?_⟩
  · change Bound d (cellO W Y ⊠ F.x) (cellO W (Y ◇ X))
    rw [he, Bound, call_pack_left]
    exact h.inward
  · change Bound d (cellO W (Y ◇ X)) (cellO W Y ⊠ F.x)
    rw [he, Bound, call_pack_left]
    exact h.outward

end
end SectionConjecture.LogBound.ArchDecay
