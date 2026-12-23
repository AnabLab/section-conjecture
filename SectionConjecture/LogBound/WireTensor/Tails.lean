import SectionConjecture.LogBound.WireTensor.Join

/-!
# Directed tails on products of valued generators

[S], Proposition `prop:cloud-templates`, used in Lemma 21.4
(`lem:permfix`) and the scans of §22. The product estimate for
directed calls lets us keep the very same integrable upper bound
when tensoring both alternatives with a common factor.
-/

open Matrix

namespace SectionConjecture.LogBound.WireTensor

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open scoped Classical Kronecker

open Schanuel.ShiftedLattice Filter

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
  {R S : Reg ι}

namespace Source

variable [ValuedLatticeLaws] (p p' : Source W R) (q q' : Source W S)

/-- Directed call at the sum of two strikes. -/
theorem call_le (s t : ℝ) :
    call (p.prod q).rep.lat (p'.prod q').rep.lat (s + t) ≤
      call p.rep.lat p'.rep.lat s + call q.rep.lat q'.rep.lat t := by
  have h := vol_mono (join_le p p' q q' (-s) (-t))
  rw [volume_prod, join_lat, join_lat] at h
  simp only [call_eq_gap, gap, neg_add]
  rw [volume_prod p q, sub_add_sub_comm]
  exact sub_le_sub h le_rfl

/-- With a fixed second factor the first bound is unchanged. -/
theorem call_left (s : ℝ) :
    call (p.prod q).rep.lat (p'.prod q).rep.lat s ≤ call p.rep.lat p'.rep.lat s := by
  simpa only [add_zero, call_zero, gap_self] using call_le p p' q q s 0

/-- With a fixed first factor the second bound is unchanged. -/
theorem call_right (s : ℝ) :
    call (p.prod q).rep.lat (p.prod q').rep.lat s ≤ call q.rep.lat q'.rep.lat s := by
  simpa only [zero_add, call_zero, gap_self] using call_le p p q q' 0 s

variable {p p' q q'}

/-- Inserting a common factor on the right preserves integrability. -/
theorem thin_left (h : Thin p.rep.lat p'.rep.lat) (q : Source W S) :
    Thin (p.prod q).rep.lat (p'.prod q).rep.lat := by
  obtain ⟨f, hf, hb⟩ := h
  exact ⟨f, hf, fun s hs => (call_left p p' q s).trans (hb s hs)⟩

/-- Inserting a common factor on the left preserves integrability. -/
theorem thin_right (p : Source W R) (h : Thin q.rep.lat q'.rep.lat) :
    Thin (p.prod q).rep.lat (p.prod q').rep.lat := by
  obtain ⟨f, hf, hb⟩ := h
  exact ⟨f, hf, fun s hs => (call_right p q q' s).trans (hb s hs)⟩

/-- Membership in the same component is preserved by tensoring. -/
theorem same (h : Same p.rep.lat p'.rep.lat) (j : Same q.rep.lat q'.rep.lat) :
    Same (p.prod q).rep.lat (p'.prod q').rep.lat := by
  have a : Same (p.prod q).rep.lat (p'.prod q).rep.lat :=
    ⟨thin_left h.1 q, thin_left h.2 q⟩
  exact a.trans ⟨thin_right p' j.1, thin_right p' j.2⟩

/-- Two generators in their respective origin components give a
generator in the product origin component. -/
theorem same_origin (h : Same (originₚ W R) p.rep.lat) (k : Same (originₚ W S) q.rep.lat) :
    Same (originₚ W (R.prod S)) (p.prod q).rep.lat := by
  rw [← prod_origin]
  exact same (p := origin W R) (q := origin W S) h k

end Source

end
end SectionConjecture.LogBound.WireTensor
