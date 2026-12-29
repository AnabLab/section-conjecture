import SectionConjecture.LogBound.Pivot.Branch
import SectionConjecture.LogBound.PriceRows.StrikeMesh
import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Evaluation

/-!
# Rounding the unstruck operands on the shared grid

Sections 21.7 and 23.8. Use an odd rounding of the shifts so that clipping
still gives a sealed term, with its new radius exactly the rounded fill
score. The interleaving error does not grow with the number of gates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceRows

noncomputable section

open OAI.NumberTheory.Transcendence.Schanuel Pairing ShiftedLattice Pivot

variable {p : ℕ} {δ t w : ℝ} {α : Type}

/-- Round opposite shifts to opposite values. -/
def align (p : ℕ) (δ t : ℝ) :=
  if 0 ≤ t then |roundShift p 1 δ t| else -|roundShift p 1 δ (-t)|

theorem align_neg (p : ℕ) (δ t : ℝ) : align p δ (-t) = -align p δ t := by
  rcases lt_trichotomy 0 t with ht | rfl | ht
  · simp [align, ht.le, not_le.mpr ht]
  · simp [align, roundShift, shiftExp]
  · simp [align, ht.le, not_le.mpr ht]

theorem align_nonneg (p : ℕ) (δ : ℝ) (ht : 0 ≤ t) : 0 ≤ align p δ t := by
  rw [align, ite_eq_left ht]
  exact abs_nonneg _

theorem align_mem (p : ℕ) (δ t : ℝ) (hw : 0 < w) (hi : ∃ n : ℕ, w = n) :
    align p δ t ∈ scoreGrid p w := by
  have hm (r : ℝ) : |roundShift p 1 δ r| ∈ scoreGrid p w := by
    have hh := scoreGrid_of_integral (p := p) (x := roundShift p 1 δ r) (roundShift_mem p 1 δ r)
      hw hi
    rcases le_total 0 (roundShift p 1 δ r) with ha | ha
    · rwa [abs_of_nonneg ha]
    · rw [abs_of_nonpos ha]
      exact (scoreGrid p w).neg_mem hh
  rw [align]
  split
  · exact hm _
  · exact (scoreGrid p w).neg_mem (hm _)

theorem align_error (p : ℕ) [Fact p.Prime] (hd : 0 < δ) (t : ℝ) :
    |align p δ t - t| ≤ δ := by
  have h (r : ℝ) (hr : 0 ≤ r) : |align p δ r - r| ≤ δ := by
    have he := (abs_abs_sub_abs_le_abs_sub (roundShift p 1 δ r) r).trans
      (abs_roundShift_sub_le p one_pos hd r)
    rw [align, ite_eq_left hr]
    rwa [abs_of_nonneg hr] at he
  rcases le_total 0 t with ht | ht
  · exact h t ht
  · simpa only [align_neg, neg_sub_neg, abs_sub_comm] using h (-t) (neg_nonneg.mpr ht)

/-- Change only shifts, before evaluating the two operand trees. -/
def alignTerm (p : ℕ) (δ : ℝ) : Term α → Term α
  | .leaf a t => .leaf a (align p δ t)
  | .sup u v => .sup (alignTerm p δ u) (alignTerm p δ v)
  | .inf u v => .inf (alignTerm p δ u) (alignTerm p δ v)

theorem alignTerm_size (p : ℕ) (δ : ℝ) (u : Term α) :
    (alignTerm p δ u).size = u.size := by
  induction u <;> simp [alignTerm, *]

theorem alignTerm_sealed (p : ℕ) (δ : ℝ) {u : Term α} {o : α} (h : u.Sealed o t) :
    (alignTerm p δ u).Sealed o (align p δ t) := by
  obtain ⟨ht, v, rfl⟩ := h
  refine ⟨align_nonneg p δ ht, alignTerm p δ v, ?_⟩
  simp only [Term.guard, alignTerm, align_neg]

theorem alignTerm_mem (p : ℕ) (δ : ℝ) (hw : 0 < w) (hi : ∃ n : ℕ, w = n)
    (u : Term α) (l : (Branch.compile (alignTerm p δ u)).L) :
    ((Branch.compile (alignTerm p δ u)).label l).2 ∈ scoreGrid p w := by
  induction u with
  | leaf a t => exact align_mem p δ t hw hi
  | sup u v hu hv | inf u v hu hv =>
    cases l with
    | inl i => exact hu i
    | inr i => exact hv i

variable {X : Type*} [Lattice X] [Book X]

/-- A single shift error suffices at every meet and join. -/
theorem alignTerm_strip (p : ℕ) [Fact p.Prime] (hd : 0 < δ) (u : Term α) (f : α → X) :
    Strip ((alignTerm p δ u).read f) (u.read f) δ := by
  induction u with
  | leaf a t =>
    obtain ⟨h₁, h₂⟩ := abs_le.mp (align_error p hd t)
    change Strip (shift (f a) (align p δ t)) (shift (f a) t) δ
    rw [Strip, shift_shift, shift_shift]
    exact ⟨shift_mono_right _ (by linarith), shift_mono_right _ (by linarith)⟩
  | sup u v hu hv =>
    simp only [alignTerm, Term.read, Term.interp, Strip, shift_sup] at *
    exact ⟨sup_le_sup hu.1 hv.1, sup_le_sup hu.2 hv.2⟩
  | inf u v hu hv =>
    simp only [alignTerm, Term.read, Term.interp, Strip, shift_inf] at *
    exact ⟨inf_le_inf hu.1 hv.1, inf_le_inf hu.2 hv.2⟩

theorem alignTerm_dist [MetricSpace X] [Priced X] (p : ℕ) [Fact p.Prime]
    (hd : 0 < δ) (u : Term α) (f : α → X) :
    dist ((alignTerm p δ u).read f) (u.read f) ≤ δ :=
  (alignTerm_strip p hd u f).dist_le

end
end SectionConjecture.LogBound.PriceRows
