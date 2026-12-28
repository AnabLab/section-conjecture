import SectionConjecture.LogBound.CostedLists.PacketRates

/-!
# Finite rates at one working open

Trchoice 34–104 and trcal 473–475. Reserve one scalar charge per
origin pool, one regular charge per terminal format, and two distinct
entries for the local offsets of the H program. The other normalized
charges include the moving majorants, the ramp and the axis bounds.
No index ranges over the markings of a variable-level fibre.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.CostedLists

noncomputable section

/-- The input arrays are indexed by fixed presentations at the open.
The numbers of coordinate steps exclude the ramp and both Taylor
steps. The latter two count toward the extra registers. -/
structure PacketTable (I J L : Type) where
  cusp : ℝ
  delta : ℝ
  deep : ℝ
  hcusp : 0 < cusp
  hdelta : 0 < delta
  hdeep : 0 < deep
  time : ℕ
  bands : ℝ
  pools : I → ℕ
  coordinates : J → ℕ
  regular : J → ℝ
  regDegree : J → ℕ
  lead : Bool → ℝ
  leadDegree : Bool → ℕ
  cost : L → ℝ
  power : L → ℕ

namespace PacketTable

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  (t : PacketTable I J L)

omit [Fintype I] [Fintype J] [Fintype L] in
/-- One ramp and two Taylor steps follow the coordinate path. The
initial port is present even with no extra registers. -/
def extra (j : J) := t.coordinates j + 2

def rates : PacketRates where
  floor := min 1 (min t.cusp (min t.delta t.deep))
  ceiling := max 1 (max t.cusp (max t.delta t.deep))
  pos := lt_min one_pos (lt_min t.hcusp (lt_min t.hdelta t.hdeep))
  one := le_max_left _ _
  mesh := max (t.time : ℝ) t.bands * Real.log 2
  nonneg := mul_nonneg ((Nat.cast_nonneg _).trans (le_max_left _ _))
    (Real.log_nonneg one_le_two)
  I := Bool ⊕ I ⊕ J ⊕ L
  C := Sum.elim t.lead (Sum.elim (fun i => t.pools i + 1)
    (Sum.elim (fun j => t.extra j * t.regular j) t.cost))
  degree := Sum.elim t.leadDegree (Sum.elim (fun _ => 0) (Sum.elim t.regDegree t.power))

variable {k g H v : ℝ}

/-- Feed the last field of the charged pool from the ordered fibre.
The scalar height may be smaller than the common height. -/
theorem pool (i : I) {X : ℝ} (hx : 1 ≤ X) (h : X ≤ H)
    (hv : v ≤ t.pools i * X) :
    t.rates.Covers k ((v + 1) / H) := by
  refine ⟨Sum.inr (Sum.inl i), ?_⟩
  change _ ≤ ((t.pools i : ℝ) + 1) * (1 + Real.log k) ^ (0 : ℕ)
  rw [pow_zero, mul_one, div_le_iff₀ (zero_lt_one.trans_le (hx.trans h)), add_mul, one_mul]
  exact add_le_add (hv.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))) (hx.trans h)

/-- The issued length charges the regular budget once per copy. -/
theorem repeated (j : J) {Cr : ℝ}
    (hc : Cr ≤ t.regular j * (1 + Real.log k) ^ t.regDegree j) :
    t.rates.Covers k ((t.extra j : ℝ) * Cr) := by
  refine ⟨Sum.inr (Sum.inr (Sum.inl j)), ?_⟩
  exact (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (t.extra j))).trans_eq
    (mul_assoc _ _ _).symm

theorem component (l : L) (hv : v ≤ t.cost l * (1 + Real.log k) ^ t.power l) :
    t.rates.Covers k v :=
  ⟨Sum.inr (Sum.inr (Sum.inr l)), hv⟩

/-- Use the same two indices later in the local offset sum. -/
def localIndex : Bool ↪ t.rates.I := Function.Embedding.inl

theorem lead_bound (b : Bool) (hv : v ≤ t.lead b * (1 + Real.log k) ^ t.leadDegree b) :
    v ≤ t.rates.C (t.localIndex b) * (1 + Real.log k) ^ t.rates.degree (t.localIndex b) :=
  hv

/-- Bounds on the original registers and final transport at this
presentation, using exactly the extra count in the panel. -/
theorem terminal (paid : t.rates.Paid k g) (j : J) {Cr : ℝ} (hCr : 1 ≤ Cr)
    (hc : Cr ≤ t.regular j * (1 + Real.log k) ^ t.regDegree j) :
    (t.extra j : ℝ) * Cr ≤ g ∧ (t.extra j : ℝ) ≤ g ∧
    120 * max 1 (max t.cusp (max t.delta t.deep)) * (1 + (t.extra j : ℝ)) ≤ k ^ 8 :=
  paid.copies hCr (t.repeated j hc)

end PacketTable

end
end SectionConjecture.LogBound.CostedLists
