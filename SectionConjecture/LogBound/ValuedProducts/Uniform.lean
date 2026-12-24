import SectionConjecture.LogBound.ValuedProducts.Padding

/-!
# Decay of the entire padded input

Addendum to Lemma 22.1, W4 and W6.
Common slots contribute zero to the directed call bound.
Thus the full marked placement has the rate of its two heated wires.
-/

namespace SectionConjecture.LogBound.ValuedProducts

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry Schanuel.ShiftedLattice
open OAI.Analysis Filter
open scoped Classical ValuedScan
open PeriodBounds Schanuel.Circuit FlagTests
open ValuedReading ValuedCenter

variable [OperatorBounds] [HasFullValueGroup] {ι : Type} {b : ChargeScale ι}
    {k : DenseValueField} (s : ι → Side) (p : ∀ i, NonarchimedeanPrice ℂ (b.t i))
    {X Y : Safe (b.frost k)}

local notation "C₀" => PriceSystem.frost b k s p
local notation "W₀" => b.envₚ s p


open WireTensor PadicSchanuel.LocalWeights.UltrametricAbsoluteValue

section

variable {η : Type} {V : ValuedEnvironment η} {R : Reg η} (S : Reg η)
    {F F' : Product V R} {d : ℝ}

omit [OperatorBounds] in
private theorem extend [ValuedLatticeLaws] (h : F.Plays) (h' : F'.Plays) (t : ℝ) :
    call ((F.prod (Product.origin V S)).point
        (Product.plays_prod h (Product.plays_origin V S)))
        ((F'.prod (Product.origin V S)).point
        (Product.plays_prod h' (Product.plays_origin V S))) t ≤
      call (F.point h) (F'.point h') t := by
  rw [← liftH_le (H := RealGerm V.U), Component.liftH_call, Component.liftH_call]
  exact Source.call_left F.source F'.source (Source.origin V S) t

omit [OperatorBounds] in
/-- Repetition in the second variable leaves the rate unchanged. -/
theorem unused [ValuedLatticeLaws] (h : WireDecay.Rate F d) :
    WireDecay.Rate (F.prod (Product.origin V S)) d := by
  refine ⟨h.pos, Product.plays_prod h.plays (Product.plays_origin V S), ?_, ?_⟩
  · rw [← WireDecay.origin]
    exact fun t ht =>
      (extend S (Product.plays_origin V R) h.plays t).trans (h.outward t ht)
  · rw [← WireDecay.origin]
    exact fun t ht =>
      (extend S h.plays (Product.plays_origin V R) t).trans (h.inward t ht)

end

variable {d e : ℝ}

/-- Empty slots can be introduced after bounding the heated input. -/
theorem first_rate (w : FlagTemplateLaws C₀) (hx : X.Warm) (t : ℝ)
    (hd : 0 < d) (h : X.rate * t ^ 2 ≤ d ^ 2) (n : ℕ) :
    WireDecay.Rate (bank s p X t n) d := by
  induction n with
  | zero => exact rate s p w hx t hd h
  | succ n ih => exact unused (ampR X n).toReg ih

/-- Uniform even in the depth of the dyadic tree. -/
theorem full_rate (w : FlagTemplateLaws C₀) (hx : X.Warm) (a t : ℝ)
    (hd : 0 < d) (he : 0 < e) (h : X.rate * a ^ 2 ≤ d ^ 2) (g : X.rate * t ^ 2 ≤ e ^ 2)
    (n : ℕ) : WireDecay.Rate (both s p X a t n) (d + e) :=
  (rate s p w hx a hd h).prod (first_rate s p w hx t he g n)

end
end SectionConjecture.LogBound.ValuedProducts
