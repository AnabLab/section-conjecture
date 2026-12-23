import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.ConditionalProbability

/-!
# Conditioning a row on the recorded offset

Proposition 12.1 (`prop:two`), (12.3) and §23.8.
The input probability at a receiver includes all marked lifts
with the required record. Only the record is prescribed. The
distribution of the marking parameter itself can change under
the separate complex working event.
-/

namespace SectionConjecture.LogBound.Construction

noncomputable section

open Filter Topology

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {X : Type} [MeasurableSpace X] {μ ν : Measure X} {L : ℝ}

/-- Split lifts indexed by the stabilizer of the component. The
relation of having equal record is invariant by right translation.
Here a is a common lower bound for one lift under the original
law and Z bounds the number of possible records, including those
that do not occur. For an ordinary condition take singleton H,Z. -/
structure Sheets (μ : Measure X) (L : ℝ) where
  H : Type
  [group : Group H]
  [finite : Fintype H]
  Z : Type
  [records : Fintype Z]
  record : H → Z
  stable : ∀ g i j, record i = record j → record (i * g) = record (j * g)
  hit : H
  lift : H → Set X
  measurable : ∀ i, MeasurableSet (lift i)
  disjoint : Pairwise (Function.onFun Disjoint lift)
  a : ℝ
  nonneg : 0 ≤ a
  lower : ∀ i, a ≤ μ.real (lift i)
  cost : 0 ≤ L
  enough : (Fintype.card Z : ℝ) ≤ L * (Fintype.card H * a)

attribute [local instance] Sheets.group Sheets.finite Sheets.records

/-- All split lifts with the indicated record are allowed. -/
def Sheets.event (s : Sheets μ L) := ⋃ i : {i // s.record i = s.record s.hit}, s.lift i.val

/-- Proposition 12.1 (`prop:two`), (12.3). Right translation
identifies each nonempty fibre with the one over the requested
record. Count the disjoint lifts in that fibre and use the lower
bound for each one. No factor for a basis is charged. -/
theorem Sheets.mass [IsFiniteMeasure μ] (s : Sheets μ L) :
    1 ≤ L * μ.real s.event := by
  classical
  let fibre (i : s.H) : Finset s.H := Finset.univ.filter fun j => s.record j = s.record i
  have hle (i j : s.H) : (fibre i).card ≤ (fibre j).card := by
    refine Finset.card_le_card_of_injOn (· * (i⁻¹ * j)) (fun x hx => ?_)
      (mul_left_injective _).injOn
    have h := s.stable (i⁻¹ * j) x i (Finset.mem_filter.mp hx).2
    rw [mul_inv_cancel_left] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have hcard : Fintype.card s.H ≤ Fintype.card s.Z * (fibre s.hit).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := s.record)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _), ← smul_eq_mul, ← Finset.card_univ,
      ← Finset.sum_const]
    refine Finset.sum_le_sum fun z _ => ?_
    by_cases hz : ∃ i, s.record i = z
    · obtain ⟨i, rfl⟩ := hz
      exact hle i s.hit
    · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun i _ h => hz ⟨i, h⟩)]
      exact Nat.zero_le _
  have hevent : s.event = ⋃ i ∈ fibre s.hit, s.lift i := by
    ext x
    simp [Sheets.event, fibre]
  have hmass : (fibre s.hit).card * s.a ≤ μ.real s.event := by
    rw [hevent, measureReal_biUnion_finset (fun i _ j _ h => s.disjoint h)
      (fun i _ => s.measurable i), ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ => s.lower i
  have hz : (0 : ℝ) < Fintype.card s.Z :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨s.record s.hit⟩)
  refine le_of_mul_le_mul_left ?_ hz
  calc
    (Fintype.card s.Z : ℝ) * 1 ≤ L * (Fintype.card s.H * s.a) := (mul_one _).trans_le s.enough
    _ ≤ L * ((Fintype.card s.Z * (fibre s.hit).card : ℕ) * s.a) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) s.nonneg)
        s.cost
    _ = Fintype.card s.Z * (L * ((fibre s.hit).card * s.a)) := by push_cast; ring
    _ ≤ Fintype.card s.Z * (L * μ.real s.event) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass s.cost) hz.le

/-- Inverse probability for the prescribed offset. -/
theorem Sheets.inverse [IsFiniteMeasure μ] (s : Sheets μ L) :
    (μ s.event)⁻¹ ≤ ENNReal.ofReal L := by
  have hp : 0 < μ.real s.event := pos_of_mul_pos_right
    (zero_lt_one.trans_le s.mass) s.cost
  have hn : μ s.event ≠ 0 := by
    intro h
    simp [Measure.real, h] at hp
  rw [ENNReal.le_ofReal_iff_toReal_le (ENNReal.inv_ne_top.mpr hn) s.cost, ENNReal.toReal_inv]
  exact (inv_le_iff_one_le_mul₀ hp).mpr s.mass

/-- A marginal of the experiment. The prior law has components
indexed by the alternative markings. The observed weights can
incorporate the bias from the complex working event. -/
structure Conditioning (μ ν : Measure X) (L : ℝ) where
  I : Type
  [finite : Fintype I]
  source : I → Measure X
  [prob : ∀ i, IsProbabilityMeasure (source i)]
  prior : I → ℝ≥0∞
  weight : I → ℝ≥0∞
  cost : I → ℝ
  sheets : ∀ i, Sheets (source i) (cost i)
  original : (∑ i, prior i • source i) ≤ μ
  observed : ν ≤ ∑ i, weight i • ProbabilityTheory.cond (source i) (sheets i).event
  allowance : ∀ i, weight i * ENNReal.ofReal (cost i) ≤ ENNReal.ofReal L * prior i

attribute [local instance] Conditioning.finite Conditioning.prob

/-- Pay only for the marginal being tested. No conditioning
probabilities at any of the other requests enter this bound. -/
theorem Conditioning.dominates (c : Conditioning μ ν L) : ν ≤ ENNReal.ofReal L • μ := by
  refine c.observed.trans ?_
  intro s
  rw [Measure.smul_apply, smul_eq_mul]
  refine le_trans ?_ (mul_le_mul_right (c.original s) (ENNReal.ofReal L))
  rw [Measure.finsetSum_apply, Measure.finsetSum_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul, ← mul_assoc]
  exact mul_le_mul'
    ((mul_le_mul_right (c.sheets i).inverse _).trans (c.allowance i))
    (Measure.restrict_le_self s)

end
end SectionConjecture.LogBound.Construction
