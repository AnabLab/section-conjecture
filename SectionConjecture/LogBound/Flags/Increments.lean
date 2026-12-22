import SectionConjecture.LogBound.Flags.Endpoints
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Signed row comparisons and integration of directed increments

§§22–23 and addendum Lemmas 22–23. Each increment is a mean over
the markings, lifts and windows. The positive part in the arc bound
is taken after this averaging. We apply the mesh argument to each
direction, with a total cost of 12 ε in mean squared distance.
-/

open Set MeasureTheory

namespace SectionConjecture.LogBound.Flags

open Test

noncomputable section

/-- The two volume means with each sign in §23.5. The multiplier
restores the factor from (22.1). Both places use the same multiplier. -/
structure Scores where
  weight : ℝ
  nonneg : 0 ≤ weight
  pPlus : ℝ
  pMinus : ℝ
  cPlus : ℝ
  cMinus : ℝ

namespace Scores

variable (s : Scores)

/-- Mean directed increment at the receiver, in signal units. -/
def receiver : ℝ := s.weight * (s.pPlus - s.pMinus)

/-- Mean directed increment at infinity. -/
def source : ℝ := s.weight * (s.cPlus - s.cMinus)

/-- The positive-row target and the two matched internal negative
rows in §23.5. The internal row is frozen on the receiver side. -/
def Arc (η : ℝ) : Prop :=
  ∃ E bP bC : ℝ, s.pMinus = bP ∧
    s.weight * (max (s.pPlus - E) 0 + |s.cPlus - E| +
      max (s.cMinus - bC) 0 + |bC - bP|) ≤ η

/-- Ordinary comparisons at the common centre, with both signs. -/
def Common (η : ℝ) : Prop :=
  s.weight * (|s.pPlus - s.cPlus| + |s.pMinus - s.cMinus|) ≤ η

/-- Addendum Lemma 22 (`lem:signed`). No lower estimate at p is
needed for the positive row of the arc. -/
theorem arc_le {η : ℝ} (h : s.Arc η) : s.receiver ≤ s.source + η := by
  obtain ⟨E, bP, bC, he, hb⟩ := h
  rw [← sub_le_iff_le_add', receiver, source, ← mul_sub]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ s.nonneg) hb
  linarith only [he, le_max_left (s.pPlus - E) 0, neg_le_abs (s.cPlus - E),
    le_max_left (s.cMinus - bC) 0, le_abs_self (bC - bP)]

/-- In the common calculation both directions follow from the
two absolute errors. -/
theorem common_le {η : ℝ} (h : s.Common η) : |s.receiver - s.source| ≤ η := by
  rw [receiver, source, ← mul_sub, abs_mul, abs_of_nonneg s.nonneg]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ s.nonneg) h
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

end Scores

/-- One mean of directed increments in §22. The last two conditions
encode monotonicity and the unit Lipschitz bound on the positive ray. -/
structure Increment where
  F : ℝ → ℝ
  integrable : IntegrableOn F (Ici 0)
  nonneg : ∀ q, 0 ≤ q → 0 ≤ F q
  anti : ∀ q r, 0 ≤ q → q ≤ r → F r ≤ F q
  lip : ∀ q r, 0 ≤ q → q ≤ r → F q ≤ F r + (r - q)

namespace Increment

/-- Contribution to the squared distance, including the factor 2. -/
def area (f : Increment) := 2 * ∫ x in Ici 0, f.F x

/-- A mesh can be chosen independently of the cloud and replica.
Only the existence of a preceding threshold suffices. -/
structure Mesh (ε : ℝ) where
  M : ℝ
  pos : 0 < M
  Q : Finset ℝ
  gap : ∀ x ∈ Icc 0 M, ∃ q ∈ Q, 0 ≤ q ∧ q ≤ x ∧ x - q ≤ ε / (1 + M)

variable {ε : ℝ} {f g : Increment}

/-- For each positive tolerance and prescribed cutoff, a single
finite threshold list suffices, independently of both experiments. -/
def Mesh.regular {M : ℝ} (hε : 0 < ε) (hM : 0 < M) : Mesh ε := by
  classical
  let h := ε / (1 + M)
  have hh : 0 < h := by unfold h; positivity
  refine ⟨M, hM, (Finset.range (⌊M / h⌋₊ + 1)).image (fun n : ℕ => (n : ℝ) * h), ?_⟩
  intro x hx
  have hl := Nat.floor_mono (div_le_div_of_nonneg_right hx.2 hh.le)
  refine ⟨⌊x / h⌋₊ * h, Finset.mem_image.mpr
    ⟨⌊x / h⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le hl), rfl⟩, by positivity, ?_, ?_⟩
  · exact (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hx.1 hh.le))
  · change x - _ ≤ h
    have := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (x / h))
    linarith

private theorem area_split (f : Increment) {M : ℝ} (hM : 0 ≤ M) :
    f.area = 2 * ((∫ x in Icc 0 M, f.F x) + ∫ x in Ioi M, f.F x) := by
  have hd : Disjoint (Icc (0 : ℝ) M) (Ioi M) :=
    disjoint_left.mpr fun _ hx hy => (not_lt.mpr hx.2) hy
  rw [area, ← Icc_union_Ioi_eq_Ici hM, setIntegral_union hd measurableSet_Ioi
    (f.integrable.mono_set fun _ hx => hx.1)
    (f.integrable.mono_set fun _ hx => hM.trans (le_of_lt hx))]

/-- Addendum Lemma 23 (`lem:increments`), for one direction.
Only the tail on the left needs an upper bound. -/
theorem area_le (t : Mesh ε) (hε : 0 ≤ ε)
    (tail : (∫ x in Ioi t.M, f.F x) ≤ ε)
    (rows : ∀ q ∈ t.Q, f.F q ≤ g.F q + ε / (1 + t.M)) :
    f.area ≤ g.area + 6 * ε := by
  have hm := t.pos
  have hg := g.integrable.mono_set (show Icc 0 t.M ⊆ Ici 0 from fun _ hx => hx.1)
  have hi : IntegrableOn (fun _ => 2 * (ε / (1 + t.M))) (Icc 0 t.M) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hle : (∫ x in Icc 0 t.M, f.F x) ≤
      ∫ x in Icc 0 t.M, g.F x + 2 * (ε / (1 + t.M)) := by
    apply setIntegral_mono_on (f.integrable.mono_set fun _ hx => hx.1)
      (hg.add hi) measurableSet_Icc
    intro x hx
    obtain ⟨q, hq, hq₀, hqx, hgap⟩ := t.gap x hx
    simp only [Pi.add_apply]
    linarith only [f.anti q x hq₀ hqx, rows q hq, g.lip q x hq₀ hqx, hgap]
  rw [integral_add hg hi, setIntegral_const, Real.volume_real_Icc, sub_zero,
    max_eq_left hm.le, smul_eq_mul] at hle
  have hp : t.M * (ε / (1 + t.M)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have ht : 0 ≤ ∫ x in Ioi t.M, g.F x :=
    setIntegral_nonneg measurableSet_Ioi fun x hx => g.nonneg x (hm.trans hx).le
  rw [area_split f hm.le, area_split g hm.le]
  linarith only [hle, hp, tail, ht]

/-- The scored rows required on one finite mesh in each direction.
H uses the arc. All other comparisons have ordinary matched signs. -/
def Compared (f g : Increment) (j : Test) (ε : ℝ) : Prop :=
  ∃ t : Mesh ε, (∫ x in Ioi t.M, f.F x) ≤ ε ∧ (∫ x in Ioi t.M, g.F x) ≤ ε ∧
    ∀ q ∈ t.Q, ∃ s : Scores, f.F q = s.receiver ∧ g.F q = s.source ∧
      (j = H → s.Arc (ε / (1 + t.M))) ∧ (j ≠ H → s.Common (ε / (1 + t.M)))

/-- Integrated comparison. Reversal needs the common calculation. -/
theorem Compared.bound {j : Test} (h : f.Compared g j ε) (hε : 0 ≤ ε) :
    f.area ≤ g.area + 6 * ε ∧ (j ≠ H → g.area ≤ f.area + 6 * ε) := by
  obtain ⟨t, hf, hg, hr⟩ := h
  constructor
  · apply area_le t hε hf
    intro q hq
    obtain ⟨s, h₁, h₂, a, c⟩ := hr q hq
    rw [h₁, h₂]
    by_cases hj : j = H
    · exact s.arc_le (a hj)
    · exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (s.common_le (c hj))).1
  · intro hj
    apply area_le t hε hg
    intro q hq
    obtain ⟨s, h₁, h₂, _, c⟩ := hr q hq
    rw [h₁, h₂]
    exact sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (s.common_le (c hj))).2

end Increment

variable {n : ℕ} {w : Window n} {j : Test} {σ : ℝ}

/-- Prior to integration, the two directed increments give the
mean squared distances by the formula of §22. The three pairs of
endpoint bounds are on the actual finite families. -/
structure Window.Rows (w : Window n) (j : Test) (σ : ℝ) : Prop where
  atFinite : Endpoints w.actual w.finiteApprox σ
  atInfinity : Endpoints w.infiniteApprox w.infinite σ
  realize : Endpoints w.infinite w.geometric σ
  increments : ∃ (ε : ℝ) (f g f' g' : Increment), 0 ≤ ε ∧ 12 * ε ≤ σ ^ 2 ∧
    meanSq w.finiteApprox = f.area + f'.area ∧
    meanSq w.infiniteApprox = g.area + g'.area ∧
    f.Compared g j ε ∧ f'.Compared g' j ε

/-- §23.7, conversion of directed row means to the two required
estimates. Only V consumes the reversed comparison. -/
theorem Window.Rows.estimates (h : w.Rows j σ) : w.Estimates j σ := by
  obtain ⟨ε, f, g, f', g', hε, hσ, ha, hb, u, v⟩ := h.increments
  obtain ⟨hu, hu'⟩ := u.bound hε
  obtain ⟨hv, hv'⟩ := v.bound hε
  refine ⟨h.atFinite, fun _ => ?_, fun hj => ?_, h.atInfinity, h.realize⟩
  · linarith only [hu, hv, hσ, ha, hb]
  · have hne : j ≠ H := by simp [hj]
    linarith only [hu' hne, hv' hne, hσ, ha, hb]

end
end SectionConjecture.LogBound.Flags
