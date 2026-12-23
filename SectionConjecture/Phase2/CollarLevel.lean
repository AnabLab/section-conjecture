import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.DenselyOrdered

namespace SectionConjecture.Phase2

open Set

/-- A compact set of rational levels can be avoided by a nondegenerate closed
interval whose endpoints have a common denominator of the form `ℓ * j + 1`.
This is the real level choice for the collars in Lemma `lem:etale-collars`
of the p-adic section conjecture preprint. -/
theorem exists_collar_levels (ℓ N : ℕ) (hℓ : 0 < ℓ) {S : Set ℝ} (hc : IsCompact S)
    (hr : ∀ x ∈ S, ∃ q : ℚ, (q : ℝ) = x) {u v : ℝ} (hu : (N : ℝ) ≤ u) (huv : u < v) :
    ∃ j a b : ℕ, (ℓ * j + 1) * N ≤ a ∧ a < b ∧
      Icc ((a : ℝ) / ((ℓ * j + 1 : ℕ) : ℝ)) ((b : ℝ) / ((ℓ * j + 1 : ℕ) : ℝ)) ⊆
        Ioo u v \ S := by
  obtain ⟨x, hxirr, hux, hxv⟩ := exists_irrational_btwn huv
  have hxS : x ∉ S := fun hx ↦ hxirr (hr x hx)
  have hopen : IsOpen (Ioo u v \ S) := isOpen_Ioo.sdiff hc.isClosed
  obtain ⟨l, r, _, hlr, hI⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (hopen.mem_nhds (show x ∈ Ioo u v \ S from ⟨⟨hux, hxv⟩, hxS⟩))
  obtain ⟨hlx, hxr⟩ := Icc_mem_nhds_iff.mp hlr
  have hlr' := hlx.trans hxr
  have hNl : (N : ℝ) ≤ l := hu.trans (hI ⟨le_rfl, hlr'.le⟩).1.1.le
  have hrl : 0 < r - l := sub_pos.mpr hlr'
  obtain ⟨j, hj⟩ := exists_nat_gt (2 / (r - l))
  let d := ℓ * j + 1
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by simp [d])
  have hjd : j ≤ d := by
    calc
      j = 1 * j := (one_mul _).symm
      _ ≤ ℓ * j := Nat.mul_le_mul_right j hℓ
      _ ≤ d := Nat.le_succ _
  have hgap : (2 : ℝ) < (r - l) * (d : ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hrl).mp hj).trans_le
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hjd) hrl.le)
  let a := ⌈l * (d : ℝ)⌉₊
  have ha : l * (d : ℝ) ≤ a := Nat.le_ceil _
  have hNa : d * N ≤ a := by
    exact_mod_cast (calc
      ((d * N : ℕ) : ℝ) = (N : ℝ) * (d : ℝ) := by rw [Nat.cast_mul, mul_comm]
      _ ≤ l * (d : ℝ) := mul_le_mul_of_nonneg_right hNl hd.le
      _ ≤ a := ha)
  have hb : ((a + 1 : ℕ) : ℝ) ≤ r * (d : ℝ) := by
    have hc' : (a : ℝ) < l * (d : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg ((Nat.cast_nonneg N).trans hNl) hd.le)
    rw [sub_mul] at hgap
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  refine ⟨j, a, a + 1, hNa, Nat.lt_succ_self a, ?_⟩
  exact (Icc_subset_Icc ((le_div_iff₀ hd).mpr ha) ((div_le_iff₀ hd).mpr hb)).trans hI

end SectionConjecture.Phase2
