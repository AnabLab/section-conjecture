import SectionConjecture.LogBound.WireDecay.Bound

/-!
# Exponential estimates for products of wires

The baseline in Lemma 22.1 (`lem:compile5`). Add the estimates
when two inputs can be heated. An unused register on the left
retains the bound with no dependence on its dimension.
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

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
  {R S : Reg ι} [ValuedLatticeLaws]
  {a b d : ℝ}

variable {F F' : Product W R} {G G' : Product W S}

/-- The two directed measurements on a tensor product before
normalizing by the signal size. -/
theorem calls (h : F.Plays) (h' : F'.Plays) (k : G.Plays) (k' : G'.Plays)
    (s t : ℝ) :
    call ((F.prod G).point (Product.plays_prod h k))
        ((F'.prod G').point (Product.plays_prod h' k')) (s + t) ≤
      call (F.point h) (F'.point h') s + call (G.point k) (G'.point k') t := by
  rw [← liftH_le (H := RealGerm W.U), Component.liftH_call,
    liftH_ht W.U (_ + _), map_add, ← liftH_ht W.U, ← liftH_ht W.U,
    Component.liftH_call, Component.liftH_call]
  exact Source.call_le F.source F'.source G.source G'.source s t

/-- The product of the two zero wires is the zero wire on the product. -/
theorem origin (W : ValuedEnvironment ι) (R S : Reg ι) :
    Product.repeatOn R (Product.plays_origin W S) = valuedComponentOrigin W (R.prod S) :=
  Component.ext (Source.prod_origin W R S)

/-- Adding raw bounds for heated slots costs no extra prefactor. -/
theorem Rate.prod (h : Rate F a) (k : Rate G b) :
    Rate (F.prod G) (a + b) := by
  refine ⟨add_pos h.pos k.pos, Product.plays_prod h.plays k.plays, ?_, ?_⟩
  · rw [← origin]
    exact h.outward.add k.outward h.pos k.pos
      (calls (Product.plays_origin W R) h.plays (Product.plays_origin W S) k.plays)
  · rw [← origin]
    exact h.inward.add k.inward h.pos k.pos
      (calls h.plays (Product.plays_origin W R) k.plays (Product.plays_origin W S))

/-- Tensoring with an unused left factor needs no additional bound. -/
theorem repeat_call (R : Reg ι) (k : G.Plays) (k' : G'.Plays) (s : ℝ) :
    call (Product.repeatOn R k) (Product.repeatOn R k') s ≤
      call (G.point k) (G'.point k') s := by
  rw [← liftH_le (H := RealGerm W.U), Component.liftH_call, Component.liftH_call]
  exact Source.call_right (Source.origin W R) G.source G'.source s

/-- A repeated baseline has the original pair of exponential bounds. -/
theorem Rate.repeatOn (h : Rate G d) (R : Reg ι) :
    Rate ((Product.origin W R).prod G) d := by
  refine ⟨h.pos, Product.plays_prod (Product.plays_origin W R) h.plays, ?_, ?_⟩
  · rw [← origin]
    exact fun s hs =>
      (repeat_call R (Product.plays_origin W S) h.plays s).trans (h.outward s hs)
  · rw [← origin]
    exact fun s hs =>
      (repeat_call R h.plays (Product.plays_origin W S) s).trans (h.inward s hs)

end
end SectionConjecture.LogBound.WireDecay
