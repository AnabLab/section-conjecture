import SectionConjecture.Phase2.NodeArcUniqueness
import SectionConjecture.Standard.NodeCircuit

/-!
# The valuation ring at an irrational point of a split node

For the skeleton of §4, `lem:stable-edge-root`, of *The p-adic section
conjecture* (6 October 2026). The level of one parameter determines the
valuation ring on the fraction field, even for a valuation with arbitrary
ordered value group. Every expansion has a unique leading monomial at an
irrational level, and the choice of that monomial is independent of the group.
-/

namespace SectionConjecture.Phase2.DeepLevels

open scoped NNReal unitInterval
open Standard.NodeExpansion

noncomputable section

/-- The order of a monomial in the two parameters, relative to their product. -/
private def nodeOrder (x : ℝ) (i : ℕ × ℕ) : ℝ :=
  i.2 + ((i.1 : ℝ) - i.2) * x

private theorem nodeOrder_injective {x : ℝ} (hx : Irrational x) :
    Function.Injective (nodeOrder x) := by
  intro i j he
  unfold nodeOrder at he
  obtain ⟨ha, hb⟩ := eq_zero_of_irrational hx (A := (i.2 : ℤ) - j.2)
    (B := ((i.1 : ℤ) - i.2) - ((j.1 : ℤ) - j.2)) (by push_cast; linarith)
  exact Prod.ext (by omega) (by omega)

section Values

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {π τ : Γ} {x : ℝ}

/-- Write the monomial using the product `π` and the first parameter `τ`. -/
private def nodeTerm (π τ : Γ) (i : ℕ × ℕ) : Γ :=
  π ^ (i.2 : ℤ) * τ ^ ((i.1 : ℤ) - i.2)

private theorem nodeTerm_lt (hl : IsLevel π τ x) (hπ : 0 < π) (hπ' : π < 1)
    (hτ : 0 < τ) (hx : 0 < x) {i j : ℕ × ℕ} (h : nodeOrder x i < nodeOrder x j) :
    nodeTerm π τ j < nodeTerm π τ i := by
  have hi : 0 < nodeTerm π τ i := mul_pos (zpow_pos hπ _) (zpow_pos hτ _)
  rw [← div_lt_one₀ hi]
  unfold nodeTerm
  rw [mul_div_mul_comm, ← zpow_sub₀ hπ.ne', ← zpow_sub₀ hτ.ne']
  apply hl.zpow_mul_zpow_lt_one hπ hπ' hx
  unfold nodeOrder at h
  push_cast
  linarith

private theorem nodeTerm_le_iff (hl : IsLevel π τ x) (hπ : 0 < π) (hπ' : π < 1)
    (hτ : 0 < τ) (hx : 0 < x) (hxi : Irrational x) (i j : ℕ × ℕ) :
    nodeTerm π τ i ≤ nodeTerm π τ j ↔ nodeOrder x j ≤ nodeOrder x i := by
  constructor
  · exact fun h ↦ le_of_not_gt fun h' ↦ (nodeTerm_lt hl hπ hπ' hτ hx h').not_ge h
  · intro h
    rcases h.lt_or_eq with h | h
    · exact (nodeTerm_lt hl hπ hπ' hτ hx h).le
    · rw [nodeOrder_injective hxi h]

end Values

/-- The same exponent computes the value in every valuation bounded on the
local ring with the prescribed irrational level. -/
private theorem node_dominant {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {u w : A} (hm : IsLocalRing.maximalIdeal A = Ideal.span {u, w})
    (K : Type) [Field K] [Algebra A K] {x : ℝ} (hx : 0 < x) (hxi : Irrational x)
    {f : A} (hf : f ≠ 0) :
    ∃ i : ℕ × ℕ, ∀ {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ),
      (∀ a : A, v (algebraMap A K a) ≤ 1) →
      0 < v (algebraMap A K (u * w)) → v (algebraMap A K (u * w)) < 1 →
      0 < v (algebraMap A K u) →
      IsLevel (v (algebraMap A K (u * w))) (v (algebraMap A K u)) x →
      v (algebraMap A K f) = nodeTerm (v (algebraMap A K (u * w))) (v (algebraMap A K u)) i := by
  obtain ⟨E⟩ := exists_expansion hm f
  have hs : E.support.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro he
    exact hf (by simpa only [he, Finset.sum_empty] using E.eq_sum)
  obtain ⟨i, hi, hmin⟩ := E.support.exists_min_image (nodeOrder x) hs
  refine ⟨i, ?_⟩
  intro Γ _ v hv hπ hπ' hτ hl
  have val (j : ℕ × ℕ) (hj : j ∈ E.support) :
      v (algebraMap A K (u ^ j.1 * w ^ j.2 * E.coeff j)) =
        nodeTerm (v (algebraMap A K (u * w))) (v (algebraMap A K u)) j := by
    have hc : v (algebraMap A K (E.coeff j)) = 1 := by
      obtain ⟨d, hd⟩ := (E.unit j hj).exists_right_inv
      refine le_antisymm (hv _) ?_
      calc
        (1 : Γ) = v (algebraMap A K (E.coeff j)) * v (algebraMap A K d) := by
          rw [← map_mul, ← map_mul, hd, map_one, map_one]
        _ ≤ _ := mul_le_of_le_one_right zero_le (hv d)
    simp only [nodeTerm, map_mul, map_pow, hc, mul_one, zpow_sub₀ hτ.ne',
      zpow_natCast, mul_pow]
    rw [mul_comm (v (algebraMap A K u) ^ j.2), mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero _ hτ.ne'), mul_comm]
  rw [E.eq_sum, map_sum, v.map_sum_eq_of_lt hi]
  · exact val i hi
  · intro j hj
    obtain ⟨hj, hne⟩ := Finset.mem_sdiff.mp hj
    rw [val j hj, val i hi]
    exact nodeTerm_lt hl hπ hπ' hτ hx (lt_of_le_of_ne (hmin j hj) fun he ↦
      hne (Finset.mem_singleton.mpr (nodeOrder_injective hxi he.symm)))

/-- On the fraction field of a split node, a bounded valuation at an irrational
level induces the same valuation ring as the corresponding point of the arc. -/
theorem valuationRing_at_node {A K Γ : Type} [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsNoetherianRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    [LinearOrderedCommGroupWithZero Γ] {u w : A} (H : Parameters u w)
    (hm : IsLocalRing.maximalIdeal A = Ideal.span {u, w}) {ρ : ℝ≥0} (hρ : 0 < ρ)
    (hρ' : ρ < 1) {t : I} (hti : Irrational (t : ℝ)) (v : Valuation K Γ)
    (hv : ∀ a : A, v (algebraMap A K a) ≤ 1) (hπ : v (algebraMap A K (u * w)) < 1)
    (hl : IsLevel (v (algebraMap A K (u * w))) (v (algebraMap A K u)) (t : ℝ))
    (a : K) : arc H hm K hρ hρ' t a ≤ 1 ↔ v a ≤ 1 := by
  obtain ⟨b, d, hd, rfl⟩ := IsFractionRing.div_surjective A a
  by_cases hb : b = 0
  · simp [hb]
  have ht := lt_of_le_of_ne t.property.1 hti.ne_zero.symm
  obtain ⟨i, hi⟩ := node_dominant hm K ht hti hb
  obtain ⟨j, hj⟩ := node_dominant hm K ht hti (mem_nonZeroDivisors_iff_ne_zero.mp hd)
  have test {Δ : Type} [LinearOrderedCommGroupWithZero Δ] (r : Valuation K Δ)
      (hr : ∀ z : A, r (algebraMap A K z) ≤ 1) (h : r (algebraMap A K (u * w)) < 1)
      (level : IsLevel (r (algebraMap A K (u * w))) (r (algebraMap A K u)) (t : ℝ)) :
      r (algebraMap A K b / algebraMap A K d) ≤ 1 ↔ nodeOrder t j ≤ nodeOrder t i := by
    have pos {z : A} (hz : z ≠ 0) : 0 < r (algebraMap A K z) :=
      r.pos_iff.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hz)
    have hp := pos (mul_ne_zero H.left.ne_zero H.right.ne_zero)
    have hu := pos H.left.ne_zero
    rw [map_div₀, div_le_one₀ (pos (mem_nonZeroDivisors_iff_ne_zero.mp hd)),
      hi r hr hp h hu level, hj r hr hp h hu level]
    exact nodeTerm_le_iff level hp h hu ht hti i j
  refine Iff.trans (test (arc H hm K hρ hρ' t) ?_ ?_ ?_) (test v hv hπ hl).symm
  · intro z
    rw [arc, fractionValuation_map]
    exact valuation_le_one _ H hm z
  · rwa [arc_mul]
  · rw [arc_mul, arc_left]
    exact isLevel_rpow hρ hρ' _

end

end SectionConjecture.Phase2.DeepLevels
