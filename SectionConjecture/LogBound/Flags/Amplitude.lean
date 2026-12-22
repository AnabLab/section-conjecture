import Mathlib.Data.Nat.Find
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-!
# A common amplitude and the replica thresholds

In §23.8 the arithmetic selections precede the grids. The allowed
reciprocal amplitude can still be restricted by the retained list and
the scalar preparation. The transport energies for the moving seeds
are bounded *before* this amplitude is fixed (M, proof of
`lem:K3-calibration`, lines 7967–7984 and 8036–8048). We isolate the
quantifiers needed for (21.1), addendum Propositions 15 and 16 and
erratum A-1.
-/

open Filter Topology
open scoped Classical

namespace SectionConjecture.LogBound.Flags

namespace Amplitude

noncomputable section

variable {ι : Type*} {l : Filter ι} {cap : ι → ℕ}

/-- §23.8, retaining a slowly growing list of parameters. Any condition
eventually true at each fixed depth can be required at a growing depth.
The choice never exceeds the prescribed cap, even at the initial indices. -/
theorem diagonal (hcap : Tendsto cap l atTop) {P : ι → ℕ → Prop}
    (h : ∀ m, ∀ᶠ k in l, P k m) :
    ∃ m : ι → ℕ, (∀ k, m k ≤ cap k) ∧ Tendsto m l atTop ∧ ∀ᶠ k in l, P k (m k) := by
  refine ⟨fun k => Nat.findGreatest (P k) (cap k), fun _ => Nat.findGreatest_le _, ?_, ?_⟩
  · apply tendsto_atTop.2
    intro m
    filter_upwards [hcap.eventually_ge_atTop m, h m] with k hk hp
    exact Nat.le_findGreatest hk hp
  · filter_upwards [h 0] with k hk
    exact Nat.findGreatest_spec (Nat.zero_le _) hk

/-- The dyadic mode amplitude at retained level m. -/
def dyadic (m : ℕ) : ℝ := ((2 : ℝ) ^ m)⁻¹

/-- §23.8, addendum Propositions 15 and 16. Given a *uniform* bound on
the normalized transport energies, choose one amplitude for all the
seeds, markings and phases. The premise does not require a rate of
convergence. The cap can include slower scalar thresholds. -/
theorem common {Γ : ι → Type*} {E : ∀ k, Γ k → ℝ}
    (hcap : Tendsto cap l atTop)
    (hE : ∀ ε > (0 : ℝ), ∀ᶠ k in l, ∀ g, E k g ≤ ε) :
    ∃ m : ι → ℕ, (∀ k, m k ≤ cap k) ∧ Tendsto m l atTop ∧
      Tendsto (fun k => dyadic (m k)) l (𝓝 0) ∧
      ∀ᶠ k in l, ∀ g, E k g / dyadic (m k) + dyadic (m k) ≤ 2 * dyadic (m k) := by
  have hd (n : ℕ) : 0 < dyadic n := by unfold dyadic; positivity
  have hp (n : ℕ) : ∀ᶠ k in l, ∀ g, E k g ≤ dyadic n * dyadic n :=
    hE _ (mul_pos (hd n) (hd n))
  obtain ⟨m, hm, ht, hg⟩ := diagonal hcap (P := fun k n => ∀ g, E k g ≤ dyadic n * dyadic n) hp
  refine ⟨m, hm, ht, ?_, ?_⟩
  · exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      ht).inv_tendsto_atTop
  · filter_upwards [hg] with k hk
    intro g
    have := (div_le_iff₀ (hd (m k))).mpr (hk g)
    linarith

/-- §23.8. The joint replica threshold is taken after the finite
geometric tests have been chosen. The test list is allowed to depend
on the scale, grid and amplitude and to have unbounded cardinality. -/
theorem replicas {Γ : ι → Type*} [∀ k, Finite (Γ k)]
    {good : ∀ k, Γ k → ℕ → Prop} {success : ι → ℕ → Prop}
    (hgood : ∀ᶠ k in l, ∀ g, ∀ᶠ j in atTop, good k g j)
    (hs : ∀ᶠ k in l, ∃ᶠ j in atTop, success k j) :
    ∀ᶠ k in l, ∃ᶠ j in atTop, success k j ∧ ∀ g, good k g j := by
  filter_upwards [hgood, hs] with k hk hs'
  exact hs'.and_eventually (eventually_all.mpr hk)

end

end Amplitude

end SectionConjecture.LogBound.Flags
