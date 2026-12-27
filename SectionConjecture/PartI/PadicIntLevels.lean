import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The congruence levels of `ℤ_p`

The kernels of the reductions `ℤ_p → ℤ/p^m` are open and form a basis of neighbourhoods of
zero, so the reductions are continuous. These are the finite levels used in the successive
approximation of draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex l.226–231).
-/

namespace SectionConjecture.PartI.BoundedModel

open PadicInt Topology

variable {p : ℕ} [Fact p.Prime]

theorem ker_toZModPow_eq_closedBall (m : ℕ) :
    (RingHom.ker (toZModPow (p := p) m) : Set ℤ_[p]) = Metric.closedBall 0 ((p : ℝ)⁻¹ ^ m) := by
  ext x
  rw [SetLike.mem_coe, ker_toZModPow, ← norm_le_pow_iff_mem_span_pow, Metric.mem_closedBall,
    dist_zero_right, inv_pow, zpow_neg, zpow_natCast]

theorem isOpen_ker_toZModPow (m : ℕ) : IsOpen (RingHom.ker (toZModPow (p := p) m) : Set ℤ_[p]) := by
  rw [ker_toZModPow_eq_closedBall]
  refine IsUltrametricDist.isOpen_closedBall _ (pow_ne_zero _ (inv_ne_zero ?_))
  exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem isLocallyConstant_toZModPow (m : ℕ) : IsLocallyConstant (toZModPow (p := p) m) := by
  refine IsLocallyConstant.iff_isOpen_fiber_apply.mpr fun x ↦ ?_
  have : toZModPow m ⁻¹' {toZModPow m x} =
      (fun y ↦ y - x) ⁻¹' (RingHom.ker (toZModPow (p := p) m) : Set ℤ_[p]) := by
    ext y
    simp [sub_eq_zero]
  rw [this]
  exact (isOpen_ker_toZModPow m).preimage (continuous_id.sub continuous_const)

theorem exists_ker_toZModPow_subset {U : Set ℤ_[p]} (hU : U ∈ 𝓝 0) :
    ∃ m, (RingHom.ker (toZModPow (p := p) m) : Set ℤ_[p]) ⊆ U := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨m, -, hm⟩ := (Metric.nhds_basis_closedBall_pow (x := (0 : ℤ_[p]))
    (inv_pos.mpr (zero_lt_one.trans hp)) (inv_lt_one_of_one_lt₀ hp)).mem_iff.mp hU
  exact ⟨m, (ker_toZModPow_eq_closedBall m).trans_subset hm⟩

theorem toZModPow_eq_zero_of_le {m k : ℕ} (h : m ≤ k) {x : ℤ_[p]} (hx : toZModPow k x = 0) :
    toZModPow m x = 0 := by
  rw [← cast_toZModPow m k h, hx, ZMod.cast_zero]

end SectionConjecture.PartI.BoundedModel
