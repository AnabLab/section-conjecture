import SectionConjecture.LogBound.MovingGates.DigitRecurrence
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# A finite alphabet in the original ring of integers

Trperiod 824–840. Choose representatives in the global quotient
by θ to the jet length. Each congruence class is closed after
taking the closure of the ring of integers in the local field.
The finite union therefore still covers the whole local ring.
-/

namespace SectionConjecture.LogBound.MovingGates.Radial.Digit

noncomputable section

open NumberField

variable {D K : Type} [CommRing D] [NormedField K] (σ : D →+* K)

/-- The closure of the coefficient ring at the selected place. -/
def localRing : Subring K := σ.range.topologicalClosure

/-- A coefficient of the global ring, viewed in the closure. -/
def includeLocal : D →+* localRing σ :=
  σ.codRestrict _ fun a => σ.range.le_topologicalClosure ⟨a, rfl⟩

/-- The same digits represent every class in the closure. -/
theorem Represents.closure {I : Type} [Finite I] {d : I → D} {t : D} {b : ℕ}
    (ht : σ t ≠ 0) (hd : Represents d t b) :
    Represents (includeLocal σ ∘ d) (includeLocal σ t) b := by
  let m := (-σ t) ^ b
  have hm : m ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr ht)
  let U (i : I) := {x : K | (σ (d i) - x) / m ∈ localRing σ}
  have hU : IsClosed (⋃ i, U i) := by
    refine isClosed_iUnion_of_finite fun i => ?_
    exact σ.range.isClosed_topologicalClosure.preimage
      (show Continuous (fun x : K => (σ (d i) - x) / m) by fun_prop)
  have h : (localRing σ : Set K) ⊆ ⋃ i, U i := by
    refine closure_minimal ?_ hU
    rintro _ ⟨x, rfl⟩
    obtain ⟨i, a, ha⟩ := hd x
    refine Set.mem_iUnion.mpr ⟨i, σ.range.le_topologicalClosure ⟨a, ?_⟩⟩
    have he := congrArg σ ha
    rw [map_sub, map_mul, map_pow, map_neg] at he
    rw [eq_div_iff hm, he, mul_comm]
  intro x
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h x.property)
  refine ⟨i, ⟨_, hi⟩, ?_⟩
  apply Subtype.ext
  change σ (d i) - x.val = m * ((σ (d i) - x.val) / m)
  rw [mul_div_cancel₀ _ hm]

variable {F : Type} [Field F] [NumberField F]

/-- One finite alphabet in F, chosen before the point coordinates. -/
theorem alphabet (t : 𝓞 F) (ht : t ≠ 0) (b : ℕ) :
    ∃ (I : Type) (_ : Finite I) (d : I → 𝓞 F), Represents d t b := by
  let J := Ideal.span ({(-t) ^ b} : Set (𝓞 F))
  have hj : J ≠ ⊥ := fun h =>
    pow_ne_zero b (neg_ne_zero.mpr ht) (Ideal.span_singleton_eq_bot.mp h)
  have hf : Finite (𝓞 F ⧸ J) := J.finiteQuotientOfFreeOfNeBot hj
  choose d hd using Ideal.Quotient.mk_surjective (I := J)
  refine ⟨_, hf, d, fun x => ⟨Ideal.Quotient.mk J x, ?_⟩⟩
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (hd _))

end
end SectionConjecture.LogBound.MovingGates.Radial.Digit
