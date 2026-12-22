import SectionConjecture.LogBound.Approximation
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Topology.MetricSpace.Perfect

/-!
# The auxiliary free line in §11

Adjoining an extra coordinate uniformly also treats the case where all
original coordinates are algebraic. The extra coordinate can be chosen
in ℚₚ itself. One rational homothety puts the other coordinates in the
unit polydisc required by the Lean approximation theorem of S.
-/

open Cardinal Filter Topology MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation

namespace SectionConjecture.LogBound.Approximation

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

/-- A free coordinate available even for an algebraic point. -/
theorem free_coordinate (p : ℕ) [Fact p.Prime] :
    ∃ t : ℚ_[p], ‖algebraMap ℚ_[p] ℂ_[p] t‖ ≤ 1 ∧
      Transcendental ℚ (algebraMap ℚ_[p] ℂ_[p] t) := by
  let e := algebraMap ℚ_[p] ℂ_[p]
  have ht : ∃ t : ℚ_[p], ¬ IsAlgebraic ℚ (e t) := by
    obtain ⟨u, _, _, hu⟩ :=
      (PerfectSpace.univ_perfect ℚ_[p]).exists_nat_bool_injection Set.univ_nonempty
    have : Uncountable (ℕ → Bool) := Cardinal.aleph0_lt_mk_iff.mp (by
      simpa only [mk_arrow, mk_bool, mk_nat, lift_id, two_power_aleph0]
        using aleph0_lt_continuum)
    have : Uncountable ℚ_[p] := hu.uncountable
    by_contra! h
    exact Set.not_countable_univ
      (((Algebraic.countable ℚ ℂ_[p]).preimage e.injective).mono
        (show (Set.univ : Set ℚ_[p]) ⊆ _ from fun t _ => h t))
  obtain ⟨t, ht⟩ := ht
  by_cases he : ‖e t‖ ≤ 1
  · exact ⟨t, he, ht⟩
  refine ⟨t⁻¹, ?_, ?_⟩
  · change ‖e t⁻¹‖ ≤ 1
    rw [map_inv₀, norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_not_ge he)
  · intro h
    apply ht
    change IsAlgebraic ℚ (e t⁻¹) at h
    rw [map_inv₀] at h
    simpa using h.inv

theorem p_lt_one (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← PadicComplex.coe_natCast p p, PadicComplex.norm_extends,
    ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem scale_to_disk (x : ι → ℂ_[p]) :
    ∃ b : ℕ, ∀ i, ‖(p : ℂ_[p]) ^ b * x i‖ ≤ 1 := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (p_lt_one p)).mul_const ‖x‖
  rw [zero_mul] at h
  obtain ⟨b, hb⟩ := (h.eventually (ge_mem_nhds zero_lt_one)).exists
  refine ⟨b, fun i => ?_⟩
  rw [norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (by positivity)).trans hb

/-- A rescaling of the original tuple with one free line. -/
noncomputable def enlarged (x : ι → ℂ_[p]) (b : ℕ) (t : ℚ_[p]) : Option ι → ℂ_[p]
  | none => algebraMap ℚ_[p] ℂ_[p] t
  | some i => (p : ℂ_[p]) ^ b * x i

/-- An approximation to any finite tuple, using the Lean input from S. -/
theorem start (x : ι → ℂ_[p]) :
    ∃ (b : ℕ) (t : ℚ_[p]) (m : ℕ) (idx : Fin m → Option ι),
      0 < m ∧ none ∈ Set.range idx ∧ (∀ i, ‖enlarged x b t i‖ ≤ 1) ∧
      Nonempty (Family (enlarged x b t) idx) := by
  obtain ⟨t, ht, htr⟩ := free_coordinate p
  obtain ⟨b, hb⟩ := scale_to_disk x
  have h : ∀ i, ‖enlarged x b t i‖ ≤ 1 := by rintro (_ | i); exact ht; exact hb i
  obtain ⟨m, idx, hi, hf⟩ :=
    HasApproximationFamilies.holds.exists_family (enlarged x b t) h none htr
  obtain ⟨i, he⟩ := hi
  exact ⟨b, t, m, idx, Nat.zero_lt_of_lt i.isLt, ⟨i, he⟩, h, hf⟩

end SectionConjecture.LogBound.Approximation
