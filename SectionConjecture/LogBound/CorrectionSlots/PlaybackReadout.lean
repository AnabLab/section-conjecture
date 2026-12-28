import SectionConjecture.LogBound.CorrectionSlots.PhysicalChanges

/-!
# The finite responses at the two terminal shutter settings

Apply the physical identity at the common endpoint on the first
motion, and at the arc endpoint on the second. The original equation
and the correction are added before imposing the Taylor test.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Coding.OutputJets

open OAI.NumberTheory.Transcendence Groups PadicSchanuel.Polylogarithm PolyAction
open Equations.Jet MvPolynomial

variable {V : FI} (n : ℕ) (z : output V → ℂ) (R K : ℕ)

/-- The finite response with the factorial normalization of the output jet. -/
def slotRead (w : MonomialWeights (output V)) :=
  (R - 1).factorial * finiteValue (V := V) (Ambient.coord n z) R K w

/-- The empty combination has zero response. -/
@[simp] theorem slotRead_zero : slotRead (V := V) n z R K 0 = 0 := by
  simp [slotRead, finiteValue]

private theorem finiteValue_support {w : MonomialWeights (output V)}
    {S : Finset (output V →₀ ℕ)} (h : w.support ⊆ S) :
    finiteValue (V := V) (Ambient.coord n z) R K w =
      ∑ m ∈ S, (↑(coeff m w) : Ambient.Space ℂ (output V) n) *
        ∑ i ∈ Finset.Icc 1 (K / m (.inr 2)),
          ((i : ℚ) ^ R)⁻¹ • monoEval m (Ambient.coord n z) ^ i :=
  Finset.sum_subset h fun m _ hm => by
    change (↑(coeff m w) : Ambient.Space ℂ (output V) n) * _ = 0
    have zero : coeff m w = 0 := MvPolynomial.notMem_support_iff.mp hm
    rw [zero, Int.cast_zero, zero_mul]

/-- Adding weights adds the responses, including when their supports overlap. -/
theorem slotRead_add (w u : MonomialWeights (output V)) :
    slotRead (V := V) n z R K (w + u) =
      slotRead (V := V) n z R K w + slotRead (V := V) n z R K u := by
  classical
  unfold slotRead
  rw [finiteValue_support n z R K support_add,
    finiteValue_support n z R K (Finset.subset_union_left (s₂ := u.support)),
    finiteValue_support n z R K (Finset.subset_union_right (s₁ := w.support))]
  have hadd (m : output V →₀ ℕ) : coeff m (w + u) = coeff m w + coeff m u :=
    (MvPolynomial.lcoeff ℤ m).map_add w u
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply congrArg (((R - 1).factorial : Ambient.Space ℂ (output V) n) * ·)
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hadd, Int.cast_add, add_mul]

end SectionConjecture.LogBound.Coding.OutputJets

namespace SectionConjecture.LogBound.Coding.SmallColumns.Table

open Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials Brackets MovingGates.Radial Arith PeriodBounds
open RegisterMatch MarkedWindows MvPolynomial Equations.Jet Polylogarithm
open scoped Classical

variable {K F : Type} [Field K] [Field F] [NumberField F] {V : FI}
  {θ : F} {p : Nat.Primes} {R h : ℕ} {ι : F →+* K} {q : Pair V p θ R}
  {b : Polynomials V q.β R} {T W : FI} {d : ℕ} {hR : 1 < R}
  {sel v : Fin h → V.α} {anchor : Fin h} {a : ℕ} {B : Band} {m : ℕ} {c k : ℝ}
  {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K}
  {x : V.α → PowerSeries F}
  (A : Table ι q b T W d hR sel v anchor a B m c k E x)
  {z : output V → ℂ} {n : ℕ}
  (base : Base (multiplier p ⌊ramp B k⌋₊ ^ m) (code B true R R k).H z) (hn : n ≤ R)
  (σ : K →+* ℂ) (hz : z (.inl (.inr ())) = σ (ι q.β))
  (e : F →ₐ[ℚ] ℂ) (he : z (.inl (.inr ())) = e q.β)
  (s : Bool) (hw : z (.inr 4) = if s then 1 else 2)

local notation "read₀" => slotRead (V := V) n z R (EncodingParameters.K (code B true R R k))
local notation "P₀" => payload T W d hR sel v anchor (scale a) E

include hn hz in
/-- Shared terms read the scaled payload at both shutter settings. -/
theorem slot_shared (j) :
    read₀ (A.physical.weight (A.physical.shared j)) =
      (q.a * b.a : ℕ) * ((base.unit R n).val * onSlots σ z n (P₀ j)) := by
  exact (A.read_shared base hn σ hz j).trans (mul_left_comm ..)

include hn hz in
/-- The copy term is present only on the first side. -/
theorem slot_copy (o : Bool) (μ : Request h d) :
    read₀ (A.physical.w o μ) =
      (q.a * b.a : ℕ) * ((base.unit R n).val *
        (if o then 0 else onSlots σ z n (P₀ (.inr (.inl μ))))) := by
  cases o
  · exact A.slot_shared base hn σ hz _
  · exact (slotRead_zero (V := V) n z R (code B true R R k).K).trans (by simp)

include hn he hw in
/-- The first correction vanishes at shutter two and reads the arc term at shutter one. -/
theorem slot_negative (i) :
    read₀ (A.physical.r i) = (q.a * b.a : ℕ) * ((base.unit R n).val *
      (if s then value e z n (bracket V.α (arc (R := R) a x i) ⌊ramp B k⌋₊) else 0)) := by
  have h := A.read_first e he base hn i
  cases s
  · exact (h.1 hw).trans (by simp)
  · exact (h.2 hw).trans (mul_left_comm ..)

include hn hz he hw in
set_option maxHeartbeats 400000 in
/-- Read the equation and its second correction at the same shutter setting. -/
theorem slot_equation (i) :
    read₀ (A.physical.step s false (.inl (.inl i))) =
      (q.a * b.a : ℕ) * ((base.unit R n).val *
        (onSlots σ z n (P₀ (.inl i)) - if s then
          (letter n z .t - algebraMap ℂ (Ambient.Space ℂ (output V) n) (e θ)) ^ (2 * R - 1) *
            value e z n (bracket V.α (A.quotient i) ⌊ramp B k⌋₊) else 0)) := by
  rw [PhysicalTape.equation]
  have shared := A.slot_shared base hn σ hz (.inl i)
  cases s
  · refine (slotRead_add (V := V) n z R (code B true R R k).K
      (A.physical.weight (A.physical.shared (.inl i))) 0).trans ?_
    exact (congrArg₂ (· + ·) shared
      (slotRead_zero (V := V) n z R (code B true R R k).K)).trans (by simp)
  · refine (slotRead_add (V := V) n z R (code B true R R k).K
      (A.physical.weight (A.physical.shared (.inl i)))
      (A.physical.weight (A.physical.second i))).trans ?_
    refine (congrArg₂ (· + ·) shared ((A.read_second e he base hn i).2 hw)).trans ?_
    simp only [↓reduceIte]
    ring

end SectionConjecture.LogBound.Coding.SmallColumns.Table
