import SectionConjecture.LogBound.PriceChange.RoleSlots
import SectionConjecture.LogBound.CostedLists.PacketTable

/-!
# One mesh for the ramp endpoints and the time root

Trchoice 61–91. Reserve the cost of the largest dyadic band and the
fixed lower order of the time root before any labels are read.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.RoleSlots.Orders

open CostedLists

noncomputable section

variable {I : Type} [Fintype I] (em es : ℕ+) (r₀ : ℕ) (b : I → ℕ)

/-- Include the lower time order even if there are no ramp bands. -/
def withTime : Orders := ofBands em es (Option.elim · r₀ b)

theorem time_dvd : 2 ^ r₀ ∣ ((withTime em es r₀ b).mesh : ℕ) :=
  ⟨_, ((withTime em es r₀ b).step_spec (b := r₀)
    (ofBands_level em es (Option.elim · r₀ b) none)).symm⟩

theorem covers_band (i : I) : b i ≤ (withTime em es r₀ b).level :=
  ofBands_level em es (Option.elim · r₀ b) (some i)

/-- One bound for the actual common and arc orders, independent of the
cardinality of the set of bands and the two cusp orders. -/
theorem mesh_log {H M : ℝ} (hH : 1 ≤ H) (hb : ∀ i, (b i : ℝ) ≤ M * H) :
    Real.log ((withTime em es r₀ b).mesh : ℕ) ≤
      (max (r₀ : ℝ) M * Real.log 2) * H := by
  let f : Option I → ℕ := (Option.elim · r₀ b)
  have he : (↑(withTime em es r₀ b).level : ℝ) ≤ max (r₀ : ℝ) M * H := by
    change (↑(Finset.univ.sup f) : ℝ) ≤ _
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
    rw [hi]
    cases i with
    | none =>
      exact (le_mul_of_one_le_right (Nat.cast_nonneg r₀) hH).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hH))
    | some j =>
      exact (hb j).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hH))
  change Real.log (↑((2 : ℕ) ^ (withTime em es r₀ b).level) : ℝ) ≤ _
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_right_comm (max _ _)]
  exact mul_le_mul_of_nonneg_right he (Real.log_nonneg one_le_two)

/-- Both orders used in the ordinary ramp charge are those of the
same mesh. The growth is the one already assigned to the packet. -/
theorem paid_mesh {Δ J K L : Type} [Fintype J] [Fintype K] [Fintype L]
    (t : PacketTable J K L) {k g H : ℝ} (paid : t.rates.Paid k g) (hH : 1 ≤ H)
    (hb : ∀ i, (b i : ℝ) ≤ t.bands * H) :
    let q := withTime em es t.time b
    ∃ g₀ : ℝ, 0 ≤ g₀ ∧ g₀ + 4 ≤ g ∧
      2 * (1 + Real.log (q.common (deep (Δ := Δ)) : ℕ)) +
      2 * (1 + Real.log (q.common (ramp (Δ := Δ)) : ℕ)) +
      Real.log 2 + 7 ≤ g₀ * H := by
  intro q
  obtain ⟨g₀, h₀, hg, pay⟩ := paid.orders H hH
  have hm := mesh_log em es t.time b hH hb
  exact ⟨g₀, h₀, hg, pay q.mesh q.mesh hm hm⟩

end
end SectionConjecture.LogBound.PriceChange.RoleSlots.Orders
