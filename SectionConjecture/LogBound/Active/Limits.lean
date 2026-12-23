import SectionConjecture.LogBound.Active.Indices

/-!
# Transporting ordinary limits through the stage filter

Sections 15–16. The finite part of the criterion is essential. A
standard part alone would not detect values beyond all finite bounds.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid Transport Availability
open Filter Topology

namespace SectionConjecture.LogBound.Active.Stage

noncomputable section

variable {u v : ℕ → ℕ} {c : ℕ}
variable {U : Filter (Stage u v c)} (hU : Tendsto Stage.world U World.good)

theorem cast_int (z : ℤ) : ∀ᵂ M, (z : ★ ℝ) = ☆(z : ℝ) := by
  cases z with
  | ofNat n =>
    eventually M =>
    change ((n : ℤ) : ★ ℝ) = _
    rw [Int.cast_natCast, ‡(cast_nat n)]
    transfer
    exact (Int.cast_natCast _).symm
  | negSucc n =>
    eventually M =>
    rw [Int.cast_negSucc, ‡(cast_nat (n + 1))]
    transfer
    simp

theorem cast_rat (x : ℚ) : ∀ᵂ M, (x : ★ ℝ) = ☆(x : ℝ) := by
  eventually M =>
  rw [Rat.cast_def, ‡(cast_int x.num), ‡(cast_nat x.den)]
  transfer
  exact (Rat.cast_def _).symm

/-- Internal value of a real sequence. -/
def sample [M : World] (f : ℕ → ℝ) (i : ★ ℕ) : ★ ℝ := ☆(f i)

def bounded (q : Stage u v c) (f : ℕ → ℝ) : Prop :=
  Limited (M := q.world) (sample (M := q.world) f q.i)

def read (q : Stage u v c) (f : ℕ → ℝ) : ℝ :=
  st (M := q.world) (sample (M := q.world) f q.i)

theorem lower_test (a : ℚ) (f : ℕ → ℝ) :
    ∀ᵂ M, ∀ i : ★ ℕ, test {j | (a : ℝ) < f j} i ↔ (a : ★ ℝ) < sample f i := by
  eventually M =>
  intro i
  rw [‡(cast_rat a)]
  unfold test sample
  transfer +merge
  rfl

theorem upper_test (a : ℚ) (f : ℕ → ℝ) :
    ∀ᵂ M, ∀ i : ★ ℕ, test {j | f j < (a : ℝ)} i ↔ sample f i < (a : ★ ℝ) := by
  eventually M =>
  intro i
  rw [‡(cast_rat a)]
  unfold test sample
  transfer +merge
  rfl

variable {f : ℕ → ℝ} {r : ℝ}

theorem of_limit (h : Tendsto f (indices hU) (𝓝 r)) :
    (∀ᶠ q in U, q.bounded f) ∧ Tendsto (fun q => q.read f) U (𝓝 r) := by
  obtain ⟨a, ha⟩ := exists_rat_lt r
  obtain ⟨b, hb⟩ := exists_rat_gt r
  have finite : ∀ᶠ q in U, q.bounded f := by
    filter_upwards [hU.eventually (lower_test a f), hU.eventually (upper_test b f),
      (mem hU (s := {j | (a : ℝ) < f j})).mp (h.eventually (lt_mem_nhds ha)),
      (mem hU (s := {j | f j < (b : ℝ)})).mp (h.eventually (gt_mem_nhds hb))]
      with q la ub qa qb
    let : World := q.world
    exact (Limited.ratCast a).between (Limited.ratCast b) ((la q.i).mp qa).le ((ub q.i).mp qb).le
  refine ⟨finite, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro z hz
    obtain ⟨d, hd, hr⟩ := exists_rat_btwn hz
    filter_upwards [finite, hU.eventually (lower_test d f),
      (mem hU (s := {j | (d : ℝ) < f j})).mp (h.eventually (lt_mem_nhds hr))] with q hq l a
    let : World := q.world
    have t := (Limited.ratCast d).st_mono hq ((l q.i).mp a).le
    rw [st_ratCast] at t
    exact hd.trans_le t
  · intro z hz
    obtain ⟨d, hr, hd⟩ := exists_rat_btwn hz
    filter_upwards [finite, hU.eventually (upper_test d f),
      (mem hU (s := {j | f j < (d : ℝ)})).mp (h.eventually (gt_mem_nhds hr))] with q hq l a
    let : World := q.world
    have t := Limited.st_mono hq (Limited.ratCast d) ((l q.i).mp a).le
    rw [st_ratCast] at t
    exact t.trans_lt hd

/-- Limit test at the actual indices. It applies both to a normalized
group index and to each entry of a finite family of distances. -/
theorem limit_iff :
    Tendsto f (indices hU) (𝓝 r) ↔
      (∀ᶠ q in U, q.bounded f) ∧ Tendsto (fun q => q.read f) U (𝓝 r) := by
  refine ⟨of_limit hU, ?_⟩
  rintro ⟨finite, h⟩
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨a, ha, hr⟩ := exists_rat_btwn hz
    have sub : {j | (a : ℝ) < f j} ⊆ {j | z < f j} := fun _ h => ha.trans h
    apply Filter.mem_of_superset _ sub
    rw [mem hU]
    filter_upwards [finite, hU.eventually (lower_test a f),
      h.eventually (lt_mem_nhds hr)] with q hq l ha'
    let : World := q.world
    apply (l q.i).mpr
    by_contra! hn
    have t := Limited.st_mono hq (Limited.ratCast a) hn
    rw [st_ratCast] at t
    exact ha'.not_ge t
  · intro z hz
    obtain ⟨a, hr, ha⟩ := exists_rat_btwn hz
    have sub : {j | f j < (a : ℝ)} ⊆ {j | f j < z} := fun _ h => lt_trans h ha
    apply Filter.mem_of_superset _ sub
    rw [mem hU]
    filter_upwards [finite, hU.eventually (upper_test a f),
      h.eventually (gt_mem_nhds hr)] with q hq l ha'
    let : World := q.world
    apply (l q.i).mpr
    by_contra! hn
    have t := (Limited.ratCast a).st_mono hq hn
    rw [st_ratCast] at t
    exact ha'.not_ge t

end

end SectionConjecture.LogBound.Active.Stage
