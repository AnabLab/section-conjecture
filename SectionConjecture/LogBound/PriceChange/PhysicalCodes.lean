import SectionConjecture.LogBound.CorrectionSlots.TablePrefactor
import SectionConjecture.LogBound.CorrectionSlots.TableDecay
import SectionConjecture.LogBound.CorrectionSlots.CodeDecay
import SectionConjecture.LogBound.SharedRamp.CommonCode
import SectionConjecture.LogBound.ScalarSteps.Scale

/-!
# Polynomial budgets for the three physical scalar codes

Pocode 148–193 and trcal 449–475. The bound is chosen before the
admissible pair, the table and the request. Restricting either shutter
code to terms independent of that shutter recovers the shared code,
including the coefficients on all the polynomial copies.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open Coding Coding.OutputJets Coding.Components Polynomials Brackets
open MovingGates.Radial Arith PeriodBounds
open RegisterMatch MarkedWindows MvPolynomial Polylogarithm PolyAction
open scoped Classical MvPolynomialNorm

namespace ScalarSteps

variable {S : Shape} {p q : S.Code} {i : S.Q}

/-- Dropping the moving terms keeps exactly the fixed part of the support. -/
theorem mem_fixed_iff (hp : S.active p i = ∅)
    (same : ∀ o j (a : S.Q →₀ ℕ), a i = 0 →
      coeff a (q o j) = coeff a (p o j)) {a : S.Q →₀ ℕ} :
    a ∈ S.support p ↔ a ∈ S.support q ∧ a i = 0 := by
  have fixed (ha : a i = 0) : a ∈ S.support q ↔ a ∈ S.support p := by
    rw [Shape.mem_support, Shape.mem_support]
    refine exists_congr fun o => exists_congr fun j => ?_
    rw [mem_support_iff, mem_support_iff]
    change coeff a (q o j) ≠ 0 ↔ coeff a (p o j) ≠ 0
    rw [same o j a ha]
  constructor
  · intro hm
    have ha : a i = 0 := by
      by_contra hn
      have hh : a ∈ S.active p i := (Shape.mem_active S).mpr ⟨hm, hn⟩
      rw [hp] at hh
      exact Finset.notMem_empty _ hh
    exact ⟨(fixed ha).mpr hm, ha⟩
  · rintro ⟨hm, ha⟩
    exact (fixed ha).mp hm

/-- A code consisting of the fixed part of another inherits its budget. -/
theorem codeBounds_fixed (hp : S.active p i = ∅)
    (same : ∀ o j (a : S.Q →₀ ℕ), a i = 0 →
      coeff a (q o j) = coeff a (p o j)) {J : ℝ} (h : S.CodeBounds q J) :
    S.CodeBounds p J := by
  have sub : S.support p ⊆ S.support q := fun _ ha =>
    ((mem_fixed_iff hp same).mp ha).1
  refine ⟨(Nat.cast_le.mpr (Finset.card_le_card sub)).trans h.size,
    fun _ ha => h.letters _ (sub ha), ?_⟩
  intro o j a
  by_cases ha : a i = 0
  · rw [← same o j a ha]
    exact h.weights o j a
  · have hz : coeff a (p o j) = 0 := by
      by_contra hn
      exact ha ((mem_fixed_iff hp same).mp ((Shape.mem_support S).mpr
        ⟨o, j, mem_support_iff.mpr hn⟩)).2
    simpa [hz] using (Nat.cast_nonneg _).trans h.size

/-- Bound the complete support at once, independently of the number
of inputs. The coefficient norm already accounts for all multiplicities. -/
theorem codeBounds_of_degree {k D : ℝ} {e C : ℕ} (hk : 2 ≤ k) (hD : 0 ≤ D)
    (hd : 1 + D ≤ k ^ 6) (letters : ∀ a ∈ S.support q, (a.degree : ℝ) ≤ D)
    (weights : ∀ o j, ‖q o j‖ ≤ 2 * k ^ e)
    (h1 : 6 ≤ C) (h2 : 6 * Fintype.card S.Q ≤ C) (h3 : 1 + e ≤ C) :
    S.CodeBounds q (k ^ C) := by
  have one : 1 ≤ k := by linarith only [hk]
  have zero := zero_le_one.trans one
  constructor
  · have card := Finsupp.card_le_of_degree_le (s := S.support q) (b := ⌊D⌋₊)
      fun a ha => Nat.le_floor (letters a ha)
    have h : (⌊D⌋₊ : ℝ) + 1 ≤ k ^ 6 := by linarith only [Nat.floor_le hD, hd]
    calc
      _ ≤ (((⌊D⌋₊ + 1) ^ Fintype.card S.Q : ℕ) : ℝ) := Nat.cast_le.mpr card
      _ ≤ (k ^ 6) ^ Fintype.card S.Q := by
        push_cast
        exact pow_le_pow_left₀ (by positivity) h _
      _ ≤ k ^ C := by rw [← pow_mul]; exact pow_le_pow_right₀ one h2
  · intro a ha j
    have d := (Nat.cast_le.mpr (Finsupp.le_degree j a)).trans (letters a ha)
    exact d.trans ((le_add_of_nonneg_left zero_le_one).trans
      (hd.trans (pow_le_pow_right₀ one h1)))
  · intro o j a
    rw [← Int.norm_eq_abs]
    refine (norm_coeff_le a (q o j)).trans ((weights o j).trans ?_)
    calc
      2 * k ^ e ≤ k ^ (1 + e) := by
        rw [pow_add, pow_one]
        exact mul_le_mul_of_nonneg_right hk (pow_nonneg zero _)
      _ ≤ k ^ C := pow_le_pow_right₀ one h3

end ScalarSteps

namespace MarkedWindows.PhysicalTape

section

variable {V : FI} {z : Parameters} {I M : Type} [Fintype I] [DecidableEq I]
  [AddMonoid M] (T : PhysicalTape V z I) (read : MonomialWeights z.model.Q →+ M)

/-- Pojunction 174–184. If the first change reads zero, the common code and
the first playback agree at every address. -/
theorem read_first_switch (hfirst : ∀ j, read (T.r j) = 0)
    (o : Bool) (i : (z.layout I).shape.In) :
    read (T.commonCode o i) = read (T.step false o i) := by
  rcases i with j | j
  · change read (T.q o j) = read (T.q o j + FinalReturns.correction (z.layout I) T.r o j)
    have hcorrection : read (FinalReturns.correction (z.layout I) T.r o j) = 0 := by
      rcases j with j | ⟨side, row⟩
      · exact read.map_zero
      · by_cases hside : side = o
        · rcases row with _ | j | j <;>
            simp [FinalReturns.correction, Parameters.layout, hside, hfirst]
        · simp [FinalReturns.correction, Parameters.layout, hside]
    rw [map_add, hcorrection, add_zero]
  · rfl

/-- Pojunction 184–189. If the second change reads zero, the two playback
codes agree at every address, keeping the first change in place. -/
theorem read_second_switch (hsecond : ∀ j, read (T.weight (T.second j)) = 0)
    (o : Bool) (i : (z.layout I).shape.In) :
    read (T.step false o i) = read (T.step true o i) := by
  rcases i with j | j
  · change read (T.q o j + FinalReturns.correction (z.layout I) T.r o j) =
      read ((T.q o j + T.added o j) + FinalReturns.correction (z.layout I) T.r o j)
    have hadded : read (T.added o j) = 0 := by
      rcases j with j | j
      · cases o <;> simp [added, hsecond]
      · exact read.map_zero
    simp only [map_add, hadded, add_zero]
  · rfl

end

variable {V : FI} {z : Parameters} {I : Type} [Fintype I] [DecidableEq I]
  (T : PhysicalTape V z I) {a : z.model.Q →₀ ℕ}

/-- At shutter degree zero, the entire packed entry agrees with the
shared ramp, for either shutter step and on every polynomial copy. -/
theorem step_coeff_of_fixed (s : Bool) (o : z.model.O) (j : (z.layout I).shape.In)
    (ha : a T.i = 0) :
    coeff a (T.step s o j) = coeff a (T.commonCode o j) := by
  let read : MonomialWeights z.model.Q →+ ℤ := coeffAddMonoidHom a
  have hfirst (l) : read (T.r l) = 0 := by
    by_contra hn
    exact (T.active_first l (mem_support_iff.mpr hn)).ne' ha
  have hsecond (l) : read (T.weight (T.second l)) = 0 := by
    by_contra hn
    exact (T.active_second false (.inl l) (mem_support_iff.mpr hn)).ne' ha
  have he := (T.read_first_switch read hfirst o j).symm
  cases s
  · exact he
  · exact (T.read_second_switch read hsecond o j).symm.trans he

/-- Restrict either shutter budget without enlarging it. -/
theorem common_code_bounds {s : Bool} {J : ℝ}
    (h : (z.layout I).shape.CodeBounds (T.step s) J) :
    (z.layout I).shape.CodeBounds T.commonCode J :=
  ScalarSteps.codeBounds_fixed T.common_fixed
    (fun o j _ ha => T.step_coeff_of_fixed s o j ha) h

/-- Away from the point slots the fixed and moving lists use identical allowances. -/
theorem omitted_slot_bounds {k C : ℝ} {B : Band} {y : output V → ℂ}
    (slots : ∀ j, j ≠ .inr 2 → ‖y j‖ ≤ exp (slotBudget V B k C true j)) :
    ∀ j : output V, j ≠ .inr 2 → (∀ i, j ≠ .inl (.inl i)) →
      ‖y j‖ ≤ exp (slotBudget V B k C false j) := by
  rintro ((i | u) | j) hj ho
  · exact (ho i rfl).elim
  · exact slots _ hj
  · exact slots _ hj

end MarkedWindows.PhysicalTape

namespace Coding.SmallColumns

variable {F : Type} [Field F] [NumberField F] {V : FI}
  {θ : F} {p : Nat.Primes} {R : ℕ}

/-- The output alphabet and the fixed encoding order determine this exponent.
It is independent of the number of copies of the input polynomials. -/
def scalarCodeDegree (V : FI) (R : ℕ) :=
  max 6 (max (6 * Fintype.card (output V)) (1 + (5 + code.feeDegree (arity V) R)))

/-- The shared ramp and both shutter motions meet one polynomial code
budget, chosen before the field of coefficients, the requests, the
table and the two admissible exponents. -/
theorem eventually_physical_codes (q : Pair V p θ R) (hR : 1 < R)
    (B : Band) (c : ℝ) :
    ∀ᶠ k : ℝ in atTop, ∀ {α s : ℝ}, B.admits α s →
      ∀ {K : Type} [Field K] {ι : F →+* K} {b : Polynomials V q.β R}
        {T W : FI} {h d : ℕ} {sel v : Fin h → V.α} {anchor : Fin h} {a m : ℕ}
        {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K} {x : V.α → PowerSeries F}
        (A : Table ι q b T W d hR sel v anchor a B m c k E x),
        let f := (parameters V T W hR sel anchor).layout (Request h d)
        f.shape.CodeBounds A.physical.commonCode (k ^ scalarCodeDegree V R) ∧
        ∀ side, f.shape.CodeBounds (A.physical.step side) (k ^ scalarCodeDegree V R) := by
  obtain ⟨G, hG, paid⟩ := PhysicalTape.eventually_ramp_envelope V B R
    (PhysicalRatios.degree (V := V) R (-1)) (PhysicalRatios.degree (V := V) R (difference q.fixed))
    c (le_refl 1)
  filter_upwards [paid, eventually_table_degree_cap V B hG, eventually_ge_atTop (2 : ℝ)]
    with k pay degree hk
  intro α s adm K _ ι b T W h d sel v anchor a m E x A f
  suffices both : ∀ side, f.shape.CodeBounds (A.physical.step side)
      (k ^ scalarCodeDegree V R) from ⟨A.physical.common_code_bounds (both false), both⟩
  intro side
  have one : 1 ≤ k := by linarith only [hk]
  obtain ⟨hD, hd⟩ := degree
  have bound := A.playback_degree side one ((pay adm).2 side).1
  exact ScalarSteps.codeBounds_of_degree hk hD hd bound (A.norm_step side)
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))

/-- Retain the exponential bound at every ramp depth above the working
one (fxgrid 67–76). In particular all three codes satisfy the half-disk
bound, also at the intermediate shutter and the deep starting point. -/
theorem eventually_physical_letters (q : Pair V p θ R) (hR : 1 < R)
    (B : Band) (c : ℝ) {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ k : ℝ in atTop, ∀ {α s : ℝ}, B.admits α s →
      ∀ {K : Type} [Field K] {ι : F →+* K} {b : Polynomials V q.β R}
        {T W : FI} {h d : ℕ} {sel v : Fin h → V.α} {anchor : Fin h} {a m : ℕ}
        {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K} {x : V.α → PowerSeries F}
        (A : Table ι q b T W d hR sel v anchor a B m c k E x)
        (Y : output V → ℂ) {H : ℝ}, k ^ s ≤ H →
        (∀ j, j ≠ .inr 2 → ‖spin (Y j)‖ ≤ exp (PhysicalTape.slotBudget V B k C true j)) →
        ‖spin (Y (.inr 2))‖ ≤ exp (-H) →
        let f := (parameters V T W hR sel anchor).layout (Request h d)
        (∀ u ∈ f.shape.support A.physical.commonCode,
          ‖spin (dot u Y)‖ ≤ min (1 / 2) (exp (-(H / 2)))) ∧
        ∀ side, ∀ u ∈ f.shape.support (A.physical.step side),
          ‖spin (dot u Y)‖ ≤ min (1 / 2) (exp (-(H / 2))) := by
  obtain ⟨G, _, paid⟩ := PhysicalTape.eventually_ramp_envelope V B R
    (PhysicalRatios.degree (V := V) R (-1)) (PhysicalRatios.degree (V := V) R (difference q.fixed))
    c hC
  filter_upwards [paid, eventually_code_decay B R, eventually_ge_atTop (1 : ℝ)]
    with k pay cutoff hk
  intro α s adm K _ ι b T W h d sel v anchor a m E x A Y H depth slots small f
  have omitted := PhysicalTape.omitted_slot_bounds (y := spin ∘ Y) slots
  obtain ⟨fixed, other⟩ := pay adm
  have half : exp (-(H / 2)) ≤ 1 / 2 := by
    refine le_trans ?_ (cutoff adm).1
    rw [Encoding.decay, Nat.cast_zero, zero_add, mul_one, Real.exp_le_exp, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right depth zero_le_two
  have room := div_le_div_of_nonneg_right depth zero_le_two
  have both : ∀ side, ∀ u ∈ f.shape.support (A.physical.step side),
      ‖spin (dot u Y)‖ ≤ min (1 / 2) (exp (-(H / 2))) := by
    intro side u hu
    obtain ⟨pos, decay⟩ := A.playback_decay_of_height side (spin ∘ Y) hk hC (fixed.trans room)
      ((other side).2.trans room) slots omitted small u hu
    rw [min_eq_right half]
    refine (congrArg norm (spin_dot (Q := output V) u Y)).le.trans
      (decay.trans (Real.exp_le_exp.mpr (neg_le_neg ?_)))
    have one : 1 ≤ (u (.inr 2) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt pos
    exact le_mul_of_one_le_right
      (div_nonneg ((Real.rpow_nonneg (zero_le_one.trans hk) s).trans depth) zero_le_two) one
  refine ⟨?_, both⟩
  intro u hu
  exact both false u ((ScalarSteps.mem_fixed_iff A.physical.common_fixed
    (q := A.physical.step false)
    (fun o j _ ha => A.physical.step_coeff_of_fixed false o j ha)).mp hu).1

end Coding.SmallColumns

end SectionConjecture.LogBound
