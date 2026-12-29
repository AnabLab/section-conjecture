module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.ActionContinuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.Stub
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.UniformContinuity
import all OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.LoopCalibration

/-!
# Uniform clipping and seed transfer

Adapted from openai/math
25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0),
lean/OAI/AlgebraicGeometry/ZilberPink/Transport/Gate/Variation.lean,
using bounds on the two evaluations of each script.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace SectionConjecture.LogBound.MovingGates.ArchTransfer

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds Jet VolumeComparison Puiseux
open OAI.NumberTheory.Transcendence.Schanuel Presentation
open Wakeup FourierGates Filter Real
open scoped Matrix.Norms.L2Operator Topology Alphabet

variable {K ι κ : Type} [Field K] {F : Pod ι} {σ : K →+* ℂ} {ℓ : PrescribedBranch K}
    {S : κ → ℝ} {P : κ → ∀ X : Reg ι, Fleet Bool K X → Prop}

/-- Each pair is read from the same script, at nearby arguments.
The exponent factor c precedes both required accuracies and the replica. -/
def PairedBound (F : Pod ι) (σ : K →+* ℂ) (ℓ : PrescribedBranch K)
    (S : κ → ℝ) (P : κ → ∀ X : Reg ι, Fleet Bool K X → Prop) : Prop :=
  ∀ n : ℕ, ∃ c > 0, ∀ {ρ N : ℝ}, 0 < ρ → 0 < N → ∃ δ > 0,
    ∀ j, ∀ (X : Reg ι) (s : Script (Fleet Bool K) X), s.depth ≤ n → s.All (P j) →
    ∀ u v : ι → Spin, (∀ᶠ i in F.b.U, dist (u i) (v i) ≤ δ) →
    ∀ᶠ i in F.b.U,
      let M := (s.eval (ℓ.play F.b σ u)).back i * (s.eval (ℓ.play F.b σ v)).mat i
      ‖M‖ ≤ exp ((c * S j) / F.b.t i) ∧ ∃ A : Matrix (X i) (X i) ℂ,
        (A.rank : ℝ) ≤ ρ * Fintype.card (X i) ∧
        ‖M - 1 - A‖ ≤ exp (-(N * S j) / F.b.t i)

/-- A single rate coefficient for every replica and every elementary operation. -/
def UniformRate (F : Pod ι) (σ : K →+* ℂ) (ℓ : PrescribedBranch K)
    (S : κ → ℝ) (P : κ → ∀ X : Reg ι, Fleet Bool K X → Prop) : Prop :=
  ∃ C > 0, ∀ j, ∀ Y g, P j Y g →
    ∀ᶠ i in F.b.U, ∀ θ, (ℓ.port σ θ).Rated (F.b.t i) (C * S j) (g i)

variable (hS : ∀ j, 0 < S j) (pairs : PairedBound F σ ℓ S P)
include hS pairs

open ShiftedLattice
attribute [local instance] clipTail

variable [OperatorBounds]

private lemma estimate (n : ℕ) {ε M : ℝ} (he : 0 < ε) (hm : 0 < M) :
    ∃ δ > 0, ∀ j,
      ∀ (X : Reg ι) (s : Script (Fleet Bool K) X), s.depth ≤ n →
      s.All (P j) →
      ∀ u v : ι → Spin, (∀ᶠ i in F.b.U, dist (u i) (v i) ≤ δ) →
      ∀ x : F.H X, dist (ℓ.action F σ s x u) (ℓ.action F σ s x v)
        ≤ ε * S j + 2 * dist x (clip x (hallO F.C _) (M*S j)) := by
  obtain ⟨c, hc, h⟩ := pairs n
  let ρ := ε^2 / (2 * (2*M+c)^2)
  obtain ⟨δ, hd, ff⟩ := h (show 0 < ρ by unfold ρ; positivity)
    (show 0 < 2*M by positivity)
  refine ⟨δ, hd, ?_⟩
  intro j X s depth b u v near x
  let R := S j
  have hr : 0 < R := hS j
  have ff : ∀ u v : ι → Spin, (∀ᶠ i in F.b.U, dist (u i) (v i) ≤ δ) →
      ∀ᶠ i in F.b.U, Faint (c*R) ρ (2*M*R) (F.b.t i)
        ((s.eval (ℓ.play F.b σ u)).back i * (s.eval (ℓ.play F.b σ v)).mat i) := ff j X s depth b
  rw [mul_assoc (2:ℝ) M R] at ff
  let y := clip x (hallO F.C _) (M*R)
  let g (w : ι → Spin) : Mov (F.safe X) (F.safe X) :=
    s.eval (ℓ.play F.b σ w)
  have d := strip_ineq F (g u) (g v) (ff u v near)
    (ff v u (near.mono fun _ hi => (dist_comm ..).trans_le hi))
    y (clip_strip _ _ (by positivity))
  have factor : 2 * ρ * (2*(M*R)+c*R)^2 = (ε*R)^2 := by
    rw [← mul_assoc (2:ℝ), ← add_mul]
    unfold ρ
    field_simp
  rw [factor] at d
  change dist ((g u).act F.C x) ((g v).act F.C x) ≤ ε * R + 2 * dist x y
  refine (dist_triangle4 _ ((g u).act F.C y) ((g v).act F.C y) _).trans ?_
  rw [Mov.dist_act, Mov.dist_act, dist_comm y x]
  linarith only [le_of_sq_le_sq d (by positivity)]

private lemma wave (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ j,
      Wave n ε δ (S j) ℓ σ F (P j) := by
  let t : ℝ := n / (ε / 4)
  have ht : 0 ≤ t := by unfold t; positivity
  let M : ℝ := t*n + 1
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨δ, hd, step⟩ := estimate hS pairs n (half_pos he) hm
  refine ⟨δ, hd, ?_⟩
  intro j
  let R := S j
  have hr : 0 < R := hS j
  constructor
  · intro X s b x
    refine fluid fun r rp => ?_
    have tends := (tendsto_clip x (hallO F.C _)).comp (tendsto_id.atTop_mul_const hr)
    obtain ⟨m', hm', small⟩ := ((eventually_gt_atTop 0).and
      (Metric.tendsto_nhds.mp tends (r/4) (by positivity))).exists
    obtain ⟨d, hd', mov⟩ := estimate hS pairs s.depth
      (show 0 < r / 2 / R by positivity) hm'
    refine ⟨d, hd', fun u v near =>
      (mov j X s le_rfl b u v near x).trans_lt ?_⟩
    rw [div_mul_cancel₀ _ hr.ne', dist_comm x]
    change dist (clip x (hallO F.C _) (m'*R)) x < r/4 at small
    linarith only [small]
  · intro X s b depth x rapid u v near
    refine (step j X s depth b u v near x).trans ?_
    rw [← tail_fee x _ (mul_nonneg hm.le hr.le)]
    have loss := rapid.strike t ht (show t * (n * R) ≤ M * R by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr.le)
    have : (n : ℝ) * R / (1 + t) ≤ ε / 4 * R := by
      rw [mul_div_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ hr.le
      rw [div_le_iff₀ (by positivity), mul_add, mul_div_cancel₀ _ (by positivity)]
      exact le_add_of_nonneg_left (by positivity)
    linarith only [loss, this]

/-- One angular tolerance for all replicas, at any fixed depth and accuracy. -/
theorem uniform_reverb (rates : UniformRate F σ ℓ S P) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ j,
      Reverb N ε δ (S j) ℓ σ F (P j) := by
  obtain ⟨C, -, rates⟩ := rates
  let n := max N ⌈C⌉₊
  have hN : N ≤ n := le_max_left ..
  have hc : C ≤ n := (Nat.le_ceil C).trans (Nat.cast_le.mpr (le_max_right ..))
  let M := max n (EvaluationScale.tariff n n)
  have hn : n ≤ M := le_max_left ..
  have hsmall : 0 < ε / 2^N := by positivity
  have small : ε / 2^N ≤ ε :=
    div_le_self hε.le (one_le_pow₀ (by norm_num))
  obtain ⟨δ, hδ, wa⟩ := wave hS pairs M hsmall
  refine ⟨δ, hδ, ?_⟩
  intro j
  let R := S j
  have hR : 0 < R := hS j
  specialize rates j
  specialize wa j
  constructor
  · constructor
    · exact wa.fluid
    · intro X s hs depth x hx t u near
      have depth' := depth.trans (hN.trans hn)
      refine (wa.bound s hs depth' x ?_ t u near).trans
        (mul_le_mul_of_nonneg_right small hR.le)
      exact hx.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hN.trans hn)) hR.le) le_rfl
  · intro X x hx
    exact seed_fluid _ wa.fluid hx
  · intro X x hx k l hk crew depth tepid hl flagTemplateLaws t u near
    let d : EvaluationScale ι := ⟨k, R, hk, hR, l, F.b.step, F.b.U⟩
    have t0 : d.Trial F.C := ⟨flagTemplateLaws, Nat.zero_lt_of_lt hl, rfl, le_rfl⟩
    have offer : d.InputBounds N x := ⟨crew, tepid, depth⟩
    refine (seed_bound t0 (mul_nonneg hsmall.le hR.le) ?_ ?_ hx (offer.mono hN)).trans ?_
    · intro Y g pg
      have earn := earnings_pilot F.C (fun i => ℓ.port _ (t i))
        ((rates Y g pg).mono fun _ hi => hi _)
      exact earn.mono (mul_le_mul_of_nonneg_right hc hR.le)
    · intro Y s hs depth' y fast
      exact wa.bound s hs (depth'.trans hn) y
        ((fast.mono (le_max_right ..)).symm.rapid) t u near
    · refine le_trans
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) depth)
          (mul_nonneg hsmall.le hR.le)) ?_
      rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]

end SectionConjecture.LogBound.MovingGates.ArchTransfer
