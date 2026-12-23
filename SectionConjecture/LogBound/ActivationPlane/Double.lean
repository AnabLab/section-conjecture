import SectionConjecture.LogBound.ActivationPlane.Distance

/-!
# Saturation of the double real edge

[A, §F.8], Appendix A, §23.8. The square of the real
activation has the full two-coordinate cost. It is pure,
which will let us use one direction of order rigidity on
the simultaneous minimizers.
-/

namespace SectionConjecture.LogBound.ActivationPlane

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds CuspComparison LimitStates Schanuel.MovingFlags
open Schanuel.Circuit Schanuel.CAT
open Filter Topology Arena
open scoped Alphabet

local instance : FullBandLaws := FullBandLaws.holds
local instance : FullBand.Core := FullBand.Core.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U}
variable {t : Therm}
variable {m : ∀ i, Meter (B.arena i)}

open FullBand
variable {u z w : ComplexBand B t Unit}

/-- The three numerical properties of the two-coordinate
edge. Purity at the lower endpoint will be needed separately. -/
structure Double (u z : ComplexBand B t Unit) : Prop where
  le : u ≤ z
  length : z.length - u.length = algebraMap ℝ _ (2 * t.width)
  sq : u.sq z = algebraMap ℝ _ (2 * t.width ^ 2)

/-- The square of one real edge has two equal contributions. -/
theorem doubled {a b : FullBand B t Unit} (h : Activation.Edge a b) :
    Double a.toComplex b.toComplex := by
  rw [toComplex_eq, toComplex_eq]
  constructor
  · rw [reindex_le_reindex, le_iff, D_pile]
    simp only [le_iff.mp h.le, Finset.sum_const_zero]
  · rw [length_reindex, length_reindex, length_pile, length_pile, ← Finset.sum_sub_distrib]
    simp [h.length, two_mul]
  · rw [sq_reindex, sq_pile]
    simp [h.sq, two_mul]

/-- Finiteness in the direction where a length upper bound
is available. -/
theorem finite (h : u ≤ z) {c : ℝ} (hc : z.length - u.length ≤ algebraMap ℝ _ c) :
    u.Local z :=
  ⟨c, by rwa [le_iff.mp h, zero_add, D_of_le h]⟩

/-- The chord bound limits the square to twice the one-coordinate
cost. -/
theorem upper (h : u ≤ z) (hc : z.length - u.length ≤ algebraMap ℝ _ (2 * t.width)) :
    u.sq z ≤ algebraMap ℝ _ (2 * t.width ^ 2) := by
  have ht : 0 ≤ algebraMap ℝ (Ht B.U) t.width := by
    simpa using (algebraMap_strictMono (Ht B.U)).monotone t.width_nonneg
  refine (sq_le_of_le h).trans ((mul_le_mul_of_nonneg_left hc ht).trans_eq ?_)
  rw [← map_mul]
  congr 1
  ring

/-- Equality along the double edge forces purity. -/
theorem Double.pure (h : Double u z) (hu : u.Pure) : z.Pure := by
  have ht : u.Saturated z := by
    apply Saturated.of_sq_ge h.le (finite h.le h.length.le)
    rw [h.length, h.sq, ← map_mul, show t.width * (2 * t.width) = 2 * t.width ^ 2 by ring]
  exact ht.pure_iff.mp hu

/-- To identify a candidate bounded by the full length,
purity on the reference side alone suffices. -/
theorem Double.identify (h : Double u z) (hu : u.Pure) (hw : u ≤ w)
    (hl : w.length - u.length ≤ algebraMap ℝ _ (2 * t.width))
    (eq : z.full.sq w.full = 0) : z = w := by
  have hp := h.pure hu default
  have h₀ := hu default
  rw [fullIn_default] at hp h₀
  have hfin : z.full.length - u.full.length ≤ algebraMap ℝ _ (2 * t.width) := by
    rw [full_length_sub, h.length, Batch.below_real]
  have e := hp.le_of_local h₀ (full_le_full.mpr h.le) (full_le_full.mpr hw)
    (fun _ hs => Obj.shift_le_of_sq_eq_zero eq hs) ⟨_, hfin⟩
  exact eq_of_length_le (full_le_full.mp e) ((sub_le_sub_iff_right _).mp
    (hl.trans_eq h.length.symm))

/-- If both coordinate tests pass on the candidate then it
must be the reference double edge. -/
theorem Double.by_tests (h : Double u z) (hK : B.Trace K)
    (hm : AsymptoticMeasurements B.U K.height m) (hu : u.StepAt (fun _ => 0))
    (hw : u ≤ w) (hl : w.length - u.length ≤ algebraMap ℝ _ (2 * t.width))
    {a b : ComplexBandFamily B t Unit} (ha : a.Shows z) (hb : b.Shows w)
    (hz : ∀ j, Reads K m a (coordQ j)) (hr : ∀ j, Reads K m b (coordQ j)) : z = w := by
  have e : (Nat.card Duo : ℝ) = 2 := by simp [Duo]
  have ew := lower hK hm hu hb (finite hw hl) hr
  rw [e] at ew
  apply h.identify hu.pure hw hl
  exact near hK hm ha hb (win hK hm hu ha hz (by rw [e, h.sq]))
    (win hK hm hu hb hr (by rw [e]; exact le_antisymm (upper hw hl) ew))

end
end SectionConjecture.LogBound.ActivationPlane
