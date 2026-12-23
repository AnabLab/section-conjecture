import SectionConjecture.LogBound.Active.Limits
import SectionConjecture.LogBound.Active.Prescribed

/-!
# Preserving vanishing errors inside the selected stages

Sections 14–17 and Theorem 19.1 (`thm:pair5`). Lift the
ordinary ultrafilter so each ordinary error tending to zero becomes
infinitesimal on a large set of stages. This lets us identify the
standard parts of two measurements at those stages, including when
their common limit is on the boundary of a rational test.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid Transport Availability
open Filter Topology

namespace SectionConjecture.LogBound.Active

noncomputable section

variable {u v : ℕ → ℕ} {c : ℕ}

open Stage

/-- A single test of smallness at the actual internal index. -/
def Stage.negligible (q : Stage u v c) (f : ℕ → ℝ) : Prop :=
  Tiny (M := q.world) (sample (M := q.world) f q.i)

variable {L : Filter ℕ}

private theorem stages_small (hu : StrictMono u) (hv : StrictMono v)
    [L.NeBot] (hl : L ≤ atTop) {s : Set ℕ} (hs : s ∈ L)
    {f : ℕ → ℝ} (hf : Tendsto f L (𝓝 0)) :
    ∀ᵂ M, ∃ i : ★ ℕ, test s i ∧ Huge (value id i) ∧
      Huge (value u i) ∧ Huge (value v i) ∧ Tiny (sample f i) := by
  eventually M =>
  obtain ⟨x, hx⟩ := exists_huge (M := M)
  have hp : 0 < x⁻¹ := inv_pos.mpr hx.pos
  have h : ∃ i : ★ ℕ, test s i ∧ x ≤ value id i ∧ x ≤ value u i ∧
      x ≤ value v i ∧ |sample f i| ≤ x⁻¹ := by
    unfold value test sample
    transfer +merge [hp]
    obtain ⟨n, hn⟩ := exists_nat_gt x
    have hz : ∀ᶠ i in L, |f i| < x⁻¹ :=
      (show Tendsto (fun i => |f i|) L (𝓝 0) by simpa using hf.abs).eventually_lt_const hp
    obtain ⟨i, hi, hin, hfi⟩ := ((show ∀ᶠ i in L, i ∈ s from hs).and
      (((eventually_ge_atTop n).filter_mono hl).and hz)).exists
    have h' : x ≤ (i : ℝ) := hn.le.trans (by exact_mod_cast hin)
    exact ⟨i, hi, h', h'.trans (by exact_mod_cast hu.id_le i),
      h'.trans (by exact_mod_cast hv.id_le i), hfi.le⟩
  obtain ⟨i, hi, h₀, h₁, h₂, he⟩ := h
  exact ⟨i, hi, hx.of_le h₀, hx.of_le h₁, hx.of_le h₂, hx.inv.of_abs_le he⟩

namespace Stage

private theorem joint_bound (f g : ℕ → ℝ) :
    ∀ᵂ M, ∀ i : ★ ℕ,
      Tiny (sample (fun j => |f j| + |g j|) i) → Tiny (sample f i) ∧ Tiny (sample g i) := by
  eventually M =>
  intro i h
  have he : sample (fun j => |f j| + |g j|) i = |sample f i| + |sample g i| := by
    unfold sample
    transfer +merge
    rfl
  rw [he] at h
  exact ⟨h.of_abs_le (le_add_of_nonneg_right (abs_nonneg _)),
    h.of_abs_le (le_add_of_nonneg_left (abs_nonneg _))⟩

/-- Add one vanishing envelope to the finite ordinary and transfer
tests of `prescribed`. A sum of absolute values handles intersections. -/
def fine (u v : ℕ → ℕ) (c : ℕ) (L : Filter ℕ) : Filter (Stage u v c) where
  sets := {A | ∃ f : ℕ → ℝ, Tendsto f L (𝓝 0) ∧
    ∀ᶠ q in prescribed u v c L, q.negligible f → q ∈ A}
  univ_sets := ⟨fun _ => 0, tendsto_const_nhds, .of_forall fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨f, hf, h⟩ hle
    exact ⟨f, hf, h.mono fun _ hq hx => hle (hq hx)⟩
  inter_sets := by
    rintro _ _ ⟨f, hf, h⟩ ⟨g, hg, k⟩
    refine ⟨fun j => |f j| + |g j|, by simpa using hf.abs.add hg.abs, ?_⟩
    filter_upwards [h, k, prescribed_good.eventually (joint_bound f g)] with q hq kq both e
    obtain ⟨a, b⟩ := both q.i e
    exact ⟨hq a, kq b⟩

/-- All the original ordinary events and transfer clauses persist. -/
theorem fine_le : fine u v c L ≤ prescribed u v c L :=
  fun _ h => ⟨fun _ => 0, tendsto_const_nhds, Eventually.mono h fun _ hq _ => hq⟩

/-- Existence uniformly in the arithmetic sequences and filter. -/
theorem fine_exists :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {u v : ℕ → ℕ}, StrictMono u → StrictMono v →
      ∀ L : Filter ℕ, L.NeBot → L ≤ atTop → (fine u v c L).NeBot := by
  obtain ⟨c, hc, h⟩ := grids
  refine ⟨c, hc, ?_⟩
  intro u v hu hv L hL htop
  rw [neBot_iff, Ne, ← empty_mem_iff_bot]
  rintro ⟨f, hf, s, hs, t, ht, he⟩
  have ht' : ∀ᶠ M in World.good, M ∈ t := ht
  obtain ⟨M, hM, ar, br, g, a, e⟩ :=
    (ht'.and (Arith.event.and (BandRules.event.and
      (h.and ((stages_small hu hv htop hs hf).and engines))))).exists
  let : Arith M := ar
  let : BandRules M := br
  obtain ⟨i, hi, hi₀, hi₁, hi₂, hsmall⟩ := a
  let q : Stage u v c := ⟨M, i, hi₀, hi₁, hi₂, e _ hi₁, g⟩
  exact @he q hM hi hsmall

end Stage

/-- A vanishing ordinary error is infinitesimal on a large set
of stages. The large set is allowed to depend on the error. -/
def PreservesZero (U : Ultrafilter (Stage u v c)) (L : Filter ℕ) : Prop :=
  ∀ f : ℕ → ℝ, Tendsto f L (𝓝 0) → ∀ᶠ q in U.toFilter, q.negligible f

/-- Choose the lift of the ordinary ultrafilter before fixing
the lists of errors. For each fixed finite list, the standard
parts agree simultaneously on a large set of stages. -/
theorem lift_vanishing :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {u v : ℕ → ℕ}, StrictMono u → StrictMono v →
      ∀ L : Ultrafilter ℕ, L.toFilter ≤ atTop →
      ∃ U : Ultrafilter (Stage u v c), ∃ hU : Tendsto Stage.world U.toFilter World.good,
        indices hU = L.toFilter ∧ PreservesZero U L.toFilter := by
  obtain ⟨c, hc, h⟩ := Stage.fine_exists
  refine ⟨c, hc, ?_⟩
  intro u v hu hv L hL
  let := h hu hv L.toFilter L.neBot hL
  let U := Ultrafilter.of (fine u v c L.toFilter)
  have he : U.toFilter ≤ fine u v c L.toFilter := Ultrafilter.of_le _
  have hp := he.trans fine_le
  have hg : Tendsto Stage.world U.toFilter World.good := prescribed_good.mono_left hp
  refine ⟨U, hg, L.unique (prescribed_le hp hg) (free hg), ?_⟩
  intro f hf
  exact he (show {q : Stage u v c | q.negligible f} ∈ fine u v c L.toFilter from
    ⟨f, hf, .of_forall fun _ hn => hn⟩)

variable {U : Ultrafilter (Stage u v c)} {f g : ℕ → ℝ}

private theorem sample_sub (f g : ℕ → ℝ) :
    ∀ᵂ M, ∀ i : ★ ℕ, sample (fun j => f j - g j) i = sample f i - sample g i := by
  eventually M =>
  intro i
  unfold sample
  transfer +merge
  rfl

/-- Identify the readings at the individual stages before the
outer limit. Only one sequence needs an a priori bound. -/
theorem PreservesZero.read_eq (h : PreservesZero U L)
    (hU : Tendsto Stage.world U.toFilter World.good)
    (ht : Tendsto (fun i => f i - g i) L (𝓝 0))
    (hb : ∀ᶠ q in U.toFilter, q.bounded g) :
    ∀ᶠ q in U.toFilter, q.bounded f ∧ q.read f = q.read g := by
  filter_upwards [h _ ht, hb, hU.eventually (sample_sub f g)] with q he hg hsub
  let : World := q.world
  unfold Stage.negligible at he
  rw [hsub q.i] at he
  have hf : q.bounded f := by
    have hz := he.limited.add hg
    rwa [sub_add_cancel] at hz
  exact ⟨hf, (st_eq_iff_tiny_sub hf hg).mpr he⟩

end
end SectionConjecture.LogBound.Active
