import SectionConjecture.LogBound.SeedEstimates.Resolution
import SectionConjecture.LogBound.SeedEstimates.Scaled
import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ExpressionExpansion
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.RatesProofs

/-!
# Uniform motion on every actual register

Use the shot of the plan's wick. The serving permutation is an
isometry and is independent of phase. Its inverse recovers exactly
the moved edge, so the same gate modulus as for the compiled meal
works on each wire. See Proof-SeedSquare §4.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation CAT Circuit Filter VolumeComparison
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Jet
open scoped Alphabet

variable [Digit] [OriginalSpaceLaws]
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {k : ℝ} {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {K : Type} [Field K] {ℓ : PrescribedBranch K} {σ : K →+* ℂ} {M : ℕ → Reg ℕ}
    {g : ∀ n, (counter k M n).GateEvaluation (p.inputsOf ι) (Fleet Bool K)}
    {I : c.fuel.SynchronizedShift c.fuel.A}
    {song : Spin → BlockStates ι R c.fuel.A}
    {J T : ℝ}

local notation "order" => fest I M

/-- Distances are unchanged by the common serving permutation. -/
theorem dist_shot (hJ : 0 ≤ J) (hT : 0 ≤ T)
    (z : B × Fin N) (n : ℕ) (θ θ' : Spin) :
    let s := register ℓ σ g I song J T z
    let x := (counter k M n).render (g n)
      (SeedTree.shot (P := p.inputsOf ι) z (p.wick ι z J (J + T)))
    dist (s.moved n θ) (s.moved n θ') =
      dist (x.eval c.pod.C (ℓ.play c.pod.b σ (fun _ => θ)))
        (x.eval c.pod.C (ℓ.play c.pod.b σ (fun _ => θ'))) := by
  have hr (φ : Spin) := (ArithmeticPlans.eval_render ((order).K n) c.fuel.C
    (ℓ.play c.pod.b σ (fun _ => φ)) (g n)
    (SeedTree.shot (P := p.inputsOf ι) z (p.wick ι z J (J + T)))).trans
      ((order).shot ι p (act ℓ σ g I φ) z n hJ (add_nonneg hJ hT))
  dsimp only
  rw [Study.moved, Study.moved, AuxiliaryCompletion.dist_put]
  exact ((congrArg₂ dist (hr θ) (hr θ')).trans (dist_run ..)).symm

/-- The available depth can depend on the width and amplitudes.
It is independent of the replica number and the sampled angles. -/
theorem motion_of_reverb
    {F : ℕ → ∀ X : Reg ℕ, Fleet Bool K X → Prop}
    (hJ : 0 ≤ J) (hT : 0 ≤ T) (capacity : ∀ n, Capacity (counter k M n) n)
    (hg : ∀ n z, F n _ (g n z))
    (h : ∀ D : ℕ, ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ n, Reverb D ε ρ (signal k n) ℓ σ c.pod (F n))
    (z : B × Fin N) :
    Motion (register ℓ σ g I song J T z) := by
  have hk : 1 < k := one_lt_two.trans_le c.large
  have hp := zero_lt_one.trans hk
  let x := SeedTree.shot (P := p.inputsOf ι) z (p.wick ι z J (J + T))
  let w := width (p.M ι z × p.M ι z) / Real.log k
  have hw : width (p.M ι z × p.M ι z) ≤ w * Real.log k :=
    (div_mul_cancel₀ _ (Real.log_pos hk).ne').ge
  obtain ⟨D, hD⟩ := exists_nat_gt (max (w + 1) (max (shape x.menu).depth (shape x.menu).bound))
  obtain ⟨hc, hd, hb⟩ := (show w + 1 ≤ D ∧ (shape x.menu).depth ≤ D ∧
      (shape x.menu).bound ≤ D by
    simpa only [max_le_iff, Nat.cast_le] using hD.le)
  intro ε he
  obtain ⟨ρ, hρ, hv⟩ := h D (ε / √2) (by positivity)
  refine ⟨ρ, hρ, fun n θ θ' near => ?_⟩
  apply (div_le_iff₀ (uMac_pos hk n)).mpr
  rw [dist_shot hJ hT, uMac, ← mul_div_assoc, mul_div_right_comm]
  have ht := (format_render (counter k M n) (g n) hp x).tepid (l := c.pod.b.U)
  refine (hv n).bound _ (ArithmeticPlans.all_render _ _ (hg n) x) hp ?_ ?_
    (ht.mono (mul_le_mul_of_nonneg_right hb hp.le)) Digit.prime.one_lt
    (Fact.out : FlagTests.FlagTemplateLaws c.fuel.C)
    (fun _ => θ) (fun _ => θ') (.of_forall fun _ => (dist_comm θ θ').le.trans near)
  · rw [c.step]
    exact ((((capacity n).page _ hw).prod (capacity n).mode).mono hc).narrow c.free
  · exact (shape_render (counter k M n) (g n) hp x).depth_eq.le.trans hd

/-- For the actual mode schedule one uniform estimate for the
allowed gates suffices both for the seed and for every wire. -/
theorem Budget.regularity
    {η A ε t : ℝ} {Y : Type} [PeriodBounds.Alphabet Y] [AddCommGroup Y]
    {m : SampleProduct ι R Y} {q : Probe Y}
    {f : ∀ n, (counter k (melodies k η) n).GateEvaluation (p.inputsOf ι) (Fleet Bool K)}
    {F : ℕ → ∀ X : Reg ℕ, Fleet Bool K X → Prop}
    (v : Budget ι N T J A ε)
    (hJ : 0 ≤ J) (hT : 0 ≤ T) (ready : Ready k m p)
    (hg : ∀ n z, F n _ (f n z))
    (h : ∀ D : ℕ, ∀ e : ℝ, 0 < e → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ n, Reverb D e ρ (signal k n) ℓ σ c.pod (F n)) :
    ScaledContinuity c ℓ σ f (v.invoice.order k m p) q J t ∧
      ∀ z, Motion (register ℓ σ f I song J T z) := by
  have hc := capacity Stave.holds.choir c.large η
  obtain ⟨D, hD⟩ := (v.format t).exists
  exact ⟨scaled_of_reverb hg (hD ready hc ℓ f q) (h D),
    motion_of_reverb hJ hT hc hg h⟩

end
end SectionConjecture.LogBound.SeedEstimates
