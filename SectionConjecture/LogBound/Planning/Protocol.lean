import SectionConjecture.LogBound.Planning.Tests

/-!
# Selecting one row before the replica and cloud index

Section 23.8, Lemma 23.2 (`lem:orbit`) and addendum
Lemma 21(e). A single fixed list of prices is registered on
the original cloud. Its upper bounds need only hold for large
cloud index at each fixed replica. No maximum over replicas
or repetition of the choices of marked lifts is required.
-/

namespace SectionConjecture.LogBound.Planning

noncomputable section

open Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence.VolumeComparison
open Sampling Construction Flags
attribute [local instance] Model.space Model.prob Model.aux Model.markov

variable {K : ℕ → ℕ} {α : ℝ} {W : ℕ → Prop} {band : Scales.Band}
  {x : Scales.Rounded K α W} {n : ℕ}

/-- The experiment at a scale and list depth. The deterministic
preparation conditions can refer to the entire finite diagram. -/
structure Setup (n : ℕ) where
  B : Model
  T : Templates B
  keep : ℕ → ℕ → Prop
  tests : ∀ j b, Tests B n j b

/-- One original filter at a fixed scale. Small losses in k
must be uniform in the replica, while cloud cutoffs can depend
on it. The price list itself precedes the choice of the loss. -/
def Setup.Prepared (w : Setup n) (band : Scales.Band) (k u C : ℝ) : Prop :=
  ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧ w.T.Vanishes l ∧
    (∀ a, ∀ᶠ b in l, w.keep a b) ∧ ∀ j,
    Tendsto (fun b => (w.B.product b).real (w.tests j b).exceptional) l (𝓝 0) ∧
    ∀ a, ∀ᶠ b in l, Bounded ((w.tests j b).price a) band k u C

/-- The choices for all finite lists, indexed by scale i and
list depth m. Each fixed loss works eventually in the scale. -/
structure Protocol (band : Scales.Band) (x : Scales.Rounded K α W) where
  count : ℕ → ℕ
  C : ℕ → ℝ
  positive : ∀ m, 0 ≤ C m
  setup : ∀ (_i m : ℕ), Setup (count m)
  allowed : ℕ → ℕ → Prop
  bounds : ∀ (m : ℕ) (u : ℝ), 0 < u → ∀ᶠ i in atTop, allowed i m ∧
    (setup i m).Prepared band (x.k i) u (C m)

namespace Protocol

variable (P : Protocol band x)

/-- A coarse bound at loss one removes any issue at small scales
without affecting the eventual fine bounds. -/
def valid (i m : ℕ) : Prop := P.allowed i m ∧ 1 ≤ (x.k i : ℝ) ∧
  (P.setup i m).Prepared band (x.k i) 1 (P.C m)

/-- Every fixed list is eventually admissible. -/
theorem eventually_valid (m : ℕ) : ∀ᶠ i in atTop, P.valid i m := by
  have hk : Tendsto (fun i => (x.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp x.increasing.tendsto_atTop
  filter_upwards [P.bounds m 1 zero_lt_one, hk.eventually_ge_atTop 1] with i hi hk'
  exact ⟨hi.1, hk', hi.2⟩

/-- Each list uses one row allowance. No outcomes, marked lifts,
or rotations of the experiment refer to the numerical allowance. -/
def plan (r : ℕ → Row band (fun i => x.k i)) : Plan band x where
  B i m := (P.setup i m).B
  T i m := (P.setup i m).T
  keep i m := (P.setup i m).keep
  valid := P.valid
  eventually_valid := P.eventually_valid
  count := P.count
  rows m _ := r m


/-- Apply (23.1)–(23.3) and the trace estimate on the original
experiment, hence before the cloud subsequence is selected. The
filter may be selected for the one loss that is actually used. -/
theorem arithmetic : ∃ r, Arithmetic (P.plan r) := by
  have hk : Tendsto (fun i => (x.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp x.increasing.tendsto_atTop
  let Q (m i : ℕ) (u : ℝ) :=
    P.valid i m → (P.setup i m).Prepared band (x.k i) u (P.C m)
  have h₀ (m i : ℕ) : ∃ u, 0 ≤ u ∧ Q m i u :=
    ⟨1, zero_le_one, fun hv => hv.2.2⟩
  have h (m : ℕ) (u : ℝ) (hu : 0 < u) : ∀ᶠ i in atTop, Q m i u :=
    (P.bounds m u hu).mono fun _ hi _ => hi.2
  choose r hr using fun m => RowCost.allowance band hk (P.positive m) (h₀ m) (h m)
  refine ⟨r, fun i m hv => ?_⟩
  obtain ⟨u, -, he, hy⟩ := hr m i
  obtain ⟨l, hn, hl, hT, hkeep, htest⟩ := he hv
  have hi : 1 ≤ (x.k i : ℝ) := (show P.valid i m from hv).2.1
  refine ⟨l, hn, hl, hT, hkeep, fun j =>
    ⟨fun b => ((P.setup i m).tests j b).toCloud, (htest j).1, fun a => ?_⟩⟩
  exact ((htest j).2 a).mono fun _ ha => ha.le hi (P.positive _) (hy hi)

end Protocol

end
end SectionConjecture.LogBound.Planning
