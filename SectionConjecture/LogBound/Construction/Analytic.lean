import SectionConjecture.LogBound.PhaseTests.Replica
import SectionConjecture.LogBound.Flags.Retention

/-!
# Preparation on every retained subsequence

Equations (21.1) and (21.4), addendum Proposition 16 and Lemma 19
and erratum A-1. Fix one cloud and the actual windows for each test
before using compactness in the space of centres. The error bounds
must survive every restriction to an increasing sequence of scales.
-/

namespace SectionConjecture.LogBound.Construction

noncomputable section

open Filter Topology

open MeasureTheory Flags Flags.PhaseTests
open scoped UnitAddTorus

variable {d n : ℕ}

/-- The three estimates at one lift and marking, before the finite
average in (21.4). The torus includes the initial sampling phase. -/
structure Prepared (W : Windows d n) (b o a : ℝ) (j : Fin W.rows) : Prop where
  boundary : (∫ w, W.boundary w j ^ 2 ∂law d) ≤ b ^ 2
  inner : (∫ w, meanSq (W.inner j w) ∂law d) ≤ o ^ 2
  centre : ∀ i, dist (W.centre j i) (W.target j i) ≤ a

/-- Lemma 21.3 (`lem:sampled`), (21.4) and §23.8. Form the
boundary leaf after averaging the given bounds over the rows.
The terms are integrable by continuity on the compact torus. -/
theorem budget (W : Windows d n) {b o a : ℝ} (hb : 0 ≤ b) (ho : 0 ≤ o) (ha : 0 ≤ a)
    (h : ∀ j, Prepared W b o a j) :
    ∃ B : W.Budget, B.total = b + o + a := by
  have hi (j : Fin W.rows) (_ : j ∈ Finset.univ) :
      Integrable (fun w => (W.rows : ℝ)⁻¹ * W.boundary w j ^ 2) (law d) :=
    ((((W.continuous_actual j).dist (W.continuous_disk j)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  have he : Expression (law d) b (fun w => rms (W.boundary w)) 1 := by
    apply Expression.leaf _ (fun _ => Real.sqrt_nonneg _)
    · change Integrable (fun w => rms (W.boundary w) ^ 2) (law d)
      simp_rw [rms_sq]
      exact integrable_finsetSum _ hi
    · change (∫ w, rms (W.boundary w) ^ 2 ∂law d) ≤ b ^ 2
      simp_rw [rms_sq, meanSq]
      rw [integral_finsetSum _ hi]
      calc
        _ ≤ ∑ _j : Fin W.rows, (W.rows : ℝ)⁻¹ * b ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (h j).boundary (by positivity)
        _ ≤ b ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
          exact mul_le_of_le_one_left (sq_nonneg _) mul_inv_le_one
  refine ⟨⟨1, b, hb, he, o, a, ho, ha, fun j => (h j).inner, fun j => (h j).centre⟩, ?_⟩
  simp [Windows.Budget.total]

/-- The finite analytic tests at one successful replica. The list
and tolerances are fixed before choosing the private phases. -/
structure ComplexList (d : ℕ) where
  size : ℕ
  n : Fin size → ℕ
  windows : ∀ j, Windows d (n j)
  allowance : Fin size → ℝ
  positive : ∀ j, 0 < allowance j
  b : Fin size → ℝ
  o : Fin size → ℝ
  a : Fin size → ℝ
  nonneg : ∀ j, 0 ≤ b j ∧ 0 ≤ o j ∧ 0 ≤ a j
  small : ∑ j, ((b j + o j + a j) / allowance j) ^ 2 < 1 / 2

namespace ComplexList

variable (C : ComplexList d)

/-- One index may include a lift, its marking and the prescribed
reference. It does not include the private phase. -/
abbrev Label := Σ j, Fin (C.windows j).rows

/-- The three bounds for this label on the original windows. -/
def Holds (x : C.Label) :=
  Prepared (C.windows x.1) (C.b x.1) (C.o x.1) (C.a x.1) x.2

/-- The open test on the phase torus. -/
def Good (w : UnitAddTorus (Fin d)) : Prop :=
  ∀ j, rms ((C.windows j).error w) < C.allowance j

/-- Use the chosen windows themselves in the phase selection. -/
theorem batch (h : ∀ x, C.Holds x) :
    ∃ B : PhaseTests.Batch d, ∀ w, B.Good w ↔ C.Good w := by
  choose B he using fun j => budget (C.windows j) (C.nonneg j).1
    (C.nonneg j).2.1 (C.nonneg j).2.2 (fun i => h ⟨j, i⟩)
  refine ⟨⟨C.size, C.n, C.windows, B, C.allowance, C.positive, ?_⟩, fun w => Iff.rfl⟩
  simpa only [he] using C.small

end ComplexList

variable {l : Filter ℕ} {Γ : ℕ → Type*}

/-- The countable conditions include the energy and amplitude
bounds, and can include any fixed finite part of the grid data.
Only sequences satisfying each condition eventually are tested. -/
def Along (l : Filter ℕ) (P : ∀ i, Γ i → Prop) : Prop :=
  ∃ ok : ℕ → ℕ → Prop, (∀ a, ∀ᶠ i in l, ok a i) ∧
    ∀ s : ℕ → ℕ, StrictMono s → (∀ a, ∀ᶠ i in atTop, ok a (s i)) →
      ∀ x : ∀ i, Γ (s i), ∃ t : ℕ → ℕ, StrictMono t ∧
        ∀ᶠ i in atTop, P (s (t i)) (x (t i))

/-- Addendum Lemma 10, corrected as in A-1, on the filter of
chosen grids. In a bad sequence the label can also select the
replica above the prescribed finite thresholds at each scale. -/
theorem Along.uniform {P : ∀ i, Γ i → Prop} (h : Along l P) (hl : l ≤ atTop) :
    ∀ᶠ i in l, ∀ x, P i x := by
  obtain ⟨ok, hk, hs⟩ := h
  by_contra hf
  obtain ⟨s, hmono, hbad, hkeep⟩ := Markings.extract_retained hl hk (not_eventually.mp hf)
  choose x hx using fun i => not_forall.mp (hbad i)
  obtain ⟨t, -, ht⟩ := hs s hmono
    (fun a => (eventually_ge_atTop a).mono fun i hi => hkeep i a hi) x
  obtain ⟨i, hi⟩ := ht.exists
  exact hx (t i) hi


end
end SectionConjecture.LogBound.Construction
