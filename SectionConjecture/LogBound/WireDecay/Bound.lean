import SectionConjecture.LogBound.WireScan.Product
import SectionConjecture.LogBound.Volume.Tails

/-!
# A common exponential estimate for valued calls

The tail estimate in Lemma 22.1 (`lem:compile5`). The parameter
d is a raw bound before division by the signal scale. The functional
form is preserved under tensor products by splitting each strike
proportionally to the two bounds.
-/

open Matrix

namespace SectionConjecture.LogBound.WireDecay

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Schanuel.Window (belt rack aisle)
open OAI.Analysis
open Volume (Decay)
open Filter ValuedAction WireTensor ValuedReading
open ValuedScan (cutAt scan)
open scoped Classical Kronecker ValuedScan

variable {a b d : ℝ}

section

variable {X Y Z : Type*} [Lattice X] [Book X] [Lattice Y] [Book Y] [Lattice Z] [Book Z]
  {x x' : X} {y y' : Y} {z z' : Z}

/-- A one-sided exponential majorant, with the normalization used
in `Volume.Decay.of_call`. -/
def Bound (d : ℝ) (x y : X) : Prop :=
  ∀ q : ℝ, 0 ≤ q → call x y q ≤ 2 * d * Real.exp (-q / d)

/-- Split the strike so that the two exponentials have the same exponent. -/
theorem Bound.add (h : Bound a x x') (k : Bound b y y') (ha : 0 < a) (hb : 0 < b)
    (hcall : ∀ s t, call z z' (s + t) ≤ call x x' s + call y y' t) :
    Bound (a + b) z z' := by
  intro q hq
  let s := q / (a + b)
  have hs : 0 ≤ s := by unfold s; positivity
  have he : s * a + s * b = q := by
    rw [← mul_add]
    exact div_mul_cancel₀ q (by positivity)
  have H := (hcall (s * a) (s * b)).trans
    (add_le_add (h _ (mul_nonneg hs ha.le)) (k _ (mul_nonneg hs hb.le)))
  rw [he, ← neg_mul, ← neg_mul, mul_div_cancel_right₀ _ ha.ne',
    mul_div_cancel_right₀ _ hb.ne', ← add_mul, ← mul_add] at H
  rw [neg_div]
  exact H

/-- Scaling the raw estimate gives the same tail law at every realization. -/
theorem Bound.controls [Light X] {L C : ℝ} (h : Bound (L * C) x x')
    (hL : 0 < L) (hC : 0 < C) : (Decay.exponential hC).Controls L x x' :=
  Decay.of_call hL hC h

end

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι} {R : Reg ι}
  [ValuedLatticeLaws]

/-- A wire product with a common bound in both directions from the
origin. The constant can be chosen before the windows and markings. -/
structure Rate (F : Product W R) (d : ℝ) : Prop where
  pos : 0 < d
  plays : F.Plays
  outward : Bound d (valuedComponentOrigin W R) (F.point plays)
  inward : Bound d (F.point plays) (valuedComponentOrigin W R)

/-- A passive factor requires no rate condition on its dimension. -/
theorem idle (W : ValuedEnvironment ι) (R : Reg ι) (hd : 0 < d) :
    Rate (Product.origin W R) d := by
  have hb : Bound d (valuedComponentOrigin W R) (valuedComponentOrigin W R) := by
    intro q hq
    rw [call_self_of_nonneg _ hq]
    positivity
  exact ⟨hd, Product.plays_origin W R, hb, hb⟩

end
end SectionConjecture.LogBound.WireDecay
