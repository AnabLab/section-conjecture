import SectionConjecture.LogBound.SeedEstimates.Slots

/-!
# A clipped disk with a specified centre target

[M], §K3.6 and addendum Proposition 15 (P1).
Use the cost before clipping to keep control of the actual
geometric point at the centre after clipping.
-/

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation CAT ShiftedLattice Filter VolumeComparison
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open scoped Alphabet Topology

variable [Digit] [OriginalSpaceLaws] [Arena.Facts]
    {Y : Type} [PeriodBounds.Alphabet Y] [AddCommGroup Y] {P : SeedTable}
    {k : ℝ} {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {K : Type} [Field K] {ℓ : PrescribedBranch K} {σ : K →+* ℂ} {M : ℕ → Reg ℕ}
    {g : ∀ n, (counter k M n).GateEvaluation P (Fleet Bool K)}
    {d : SeedPreparation P Y} {q : Probe Y} {J t : ℝ}
    {I : c.fuel.SynchronizedShift c.fuel.A}
    {y : ℂ → c.fuel.A Y} {T L C' ε : ℝ}

local notation "r" => fest I M
local notation "S" => ℓ.S true

/-- The actual boundary, centre point and inner disk in (P1) of
Supplement 3, Proposition 15. The point is the realization of the
original target at zero. -/
structure Disk (ℓ : PrescribedBranch K) (σ : K →+* ℂ)
    (g : ∀ n, (counter k M n).GateEvaluation P (Fleet Bool K))
    (d : SeedPreparation P Y) (q : Probe Y) (J t : ℝ) (I : c.fuel.SynchronizedShift c.fuel.A)
    (y : ℂ → c.fuel.A Y) (L C' ε : ℝ) (b : (fest I M).Cast) where
  f : ℂ → (fest I M).hall d b.n
  holo : WHolo f (specDom (ℓ.S true))
  strip : ∃ z, ∀ s ∈ specDom (ℓ.S true), Strip (f s) z (L * signal k b.n)
  rim : Excess (hue Bool) (fun θ =>
    dist (Aface ℓ σ g d q J t I b.n θ) (f (swirl (ℓ.S true) θ)) / uMac k b.n) 0 ε
  near (s : ℂ) : ‖s‖ ≤ Real.exp (-C' * k) →
    dist (f s) (f 0) / uMac k b.n ≤ ε
  centre : dist (f 0) ((fest I M).target d J b (y 0)) / uMac k b.n ≤ ε

/-- One geometric choice at a cast, before any ancillary layout or marking. -/
def ClippedAt (M : ℕ → Reg ℕ) (I : c.fuel.SynchronizedShift c.fuel.A) (J S₀ L ε : ℝ)
    (y : ℂ → c.fuel.A Y) (b : (fest I M).Cast)
    (f : ℂ → AuxiliaryCompletion c.fuel.C c.fuel.Bin (c.fuel.page b.n Y)) : Prop :=
  WHolo f (specDom S₀) ∧
    (∃ z, ∀ s ∈ specDom S₀, Strip (f s) z (L * signal k b.n)) ∧
    (∀ s ∈ specDom S₀, dist (b.act (thaw I.G J (y s))).val (f s) / uMac k b.n ≤ ε/4)

/-- The geometric disk may be supplied after the marking-specific estimates.
Every permitted choice works, so the very same disk can be used for all markings. -/
theorem pad_to_clip (hS : 0 ≤ S) (hJ : 0 ≤ J) (he : 0 < ε)
    (inner : ∀ s : ℂ, ‖s‖ ≤ Real.exp (-C' * k) → s ∈ specDom S)
    (hy : DiskAt T S y)
    (near : ∀ s : ℂ, ‖s‖ ≤ Real.exp (-C' * k) →
      dist (y s) (y 0) ≤ (ε/16) * √(Real.log k))
    (hp : ∀ᶠ b in I.season.L, Excess (hue Bool)
      (charge ℓ σ g d q J t I y b) (ε/2) (ε/4)) :
    ∀ᶠ b in I.season.L, ∀ f, ClippedAt M I J S L ε y b f →
      ∃ D : Disk ℓ σ g d q J t I y L C' ε b, D.f = fun z => (r).adorn d b.n (f z) := by
  have hk : 1 < k := lt_of_lt_of_le (by norm_num) c.large
  filter_upwards [hp, hy.target_uniform I hJ d M hk (show 0 < ε/4 by positivity)]
    with b hx hu
  intro f hs
  obtain ⟨hw, ⟨z, hz⟩, ha⟩ := hs
  let x s := (r).target d J b (y s)
  let v s := (r).adorn d b.n (f s)
  have hv (s) (hs : s ∈ specDom S) : dist (x s) (v s) / uMac k b.n ≤ ε/4 := by
    unfold x v
    rw [RecoveryOrders.target, RecoveryOrders.dist_adorn]
    exact ha s hs
  have hm := uMac_pos hk b.n
  have hz₀ := hv 0 (specDom_zero _)
  refine ⟨⟨v, adorn_wholo I d M hw, ⟨_, fun _ h => adorn_strip I d M (hz _ h)⟩,
    ?_, ?_, ?_⟩, rfl⟩
  · have hc := hx.add (Excess.const (hue Bool) (ε / 4))
    refine (hc.zero (by positivity)).mono ?_ le_rfl (by linarith)
    intro θ
    refine (div_le_div_of_nonneg_right
      (dist_triangle _ (x (swirl S θ)) _) hm.le).trans ?_
    rw [add_div]
    exact add_le_add le_rfl (hv _ (swirl_mem hS θ))
  · intro s hs
    apply (div_le_iff₀ hm).mpr
    exact Job.shade_chain _ _ _ _ hm (hu _ (inner s hs) _ (specDom_zero _))
      ((div_le_iff₀ (Real.sqrt_pos.mpr (Real.log_pos hk))).mpr (near s hs))
      (hv _ (inner s hs)) hz₀ he
  · rw [dist_comm]
    exact hz₀.trans (by linarith)

/-- Use the clipped realization at the same sample as the
unclipped comparison. The estimate at zero is in distance to the
point itself, so no choice of probe is involved in the conclusion. -/
theorem pad (hS : 0 ≤ S) (hJ : 0 ≤ J) (he : 0 < ε)
    (inner : ∀ s : ℂ, ‖s‖ ≤ Real.exp (-C' * k) → s ∈ specDom S)
    (hy : DiskAt T S y)
    (near : ∀ s : ℂ, ‖s‖ ≤ Real.exp (-C' * k) →
      dist (y s) (y 0) ≤ (ε/16) * √(Real.log k))
    (sh : Shade I J S L (ε/4) y)
    (hp : ∀ᶠ b in I.season.L, Excess (hue Bool)
      (charge ℓ σ g d q J t I y b) (ε/2) (ε/4)) :
    ∀ᶠ b in I.season.L, Nonempty (Disk ℓ σ g d q J t I y L C' ε b) := by
  filter_upwards [sh, pad_to_clip hS hJ he inner hy near hp] with b hs hall
  obtain ⟨f, hf⟩ := hs
  exact ⟨(hall f hf).choose⟩
