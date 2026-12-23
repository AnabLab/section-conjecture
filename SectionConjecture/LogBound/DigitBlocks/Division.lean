import SectionConjecture.LogBound.Ranks.Evaluation

/-!
# Exact division on a digit interval

Section 16 (`sec:merge`). If a coefficient is divisible by 2^l, its
next w digits are defined modulo 2^w, provided l + w ≤ b. No unit
determinant or cancellation in the ambient ring is assumed.
-/

namespace SectionConjecture.LogBound.DigitBlocks

open Ranks

noncomputable section

variable {h d b l w : ℕ}

/-- The subgroup of elements divisible by 2^l. -/
def deep (A : Type) [AddCommGroup A] (l : ℕ) : AddSubgroup A where
  carrier := {x | ∃ y : A, (2 ^ l : ℕ) • y = x}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, smul_add ..⟩
  neg_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨-x, smul_neg ..⟩

theorem deep_zero (A : Type) [AddCommGroup A] : deep A 0 = ⊤ := by
  exact top_unique (fun x _ => ⟨x, by simp⟩)

theorem antitone (A : Type) [AddCommGroup A] : Antitone (deep A) := by
  intro i j h x hx
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨q, eq⟩ := Nat.exists_eq_add_of_le h
  exact ⟨(2 ^ q : ℕ) • a, by rw [eq, pow_add, mul_smul]⟩

theorem deep_top : deep (Block h d b) b = ⊥ := by
  apply bot_unique
  rintro _ ⟨x, rfl⟩
  change _ = 0
  ext i
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- Reduction to the interval ring. -/
def lower (hw : w ≤ b) : ZMod (2 ^ b) →+* ZMod (2 ^ w) :=
  ZMod.castHom (pow_dvd_pow 2 hw) _

theorem lower_zero (hw : w ≤ b) (x : ZMod (2 ^ b)) :
    lower hw x = 0 ↔ x ∈ deep _ w := by
  constructor
  · obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rintro ⟨t, rfl⟩
    exact ⟨(t : ZMod (2 ^ b)), by rw [Int.cast_mul, Int.cast_natCast, nsmul_eq_mul]⟩
  · rintro ⟨y, rfl⟩
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem cancel_zero (hw : l + w ≤ b) {x : ZMod (2 ^ b)} (hx : (2 ^ l : ℕ) • x = 0) :
    lower (show w ≤ b by omega) x = 0 := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [nsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have t : ((2 ^ (l + w) : ℕ) : ℤ) ∣ ((2 ^ l : ℕ) : ℤ) * z :=
    dvd_trans (by exact_mod_cast pow_dvd_pow 2 hw) hx
  rw [pow_add, Nat.cast_mul] at t
  exact Int.dvd_of_mul_dvd_mul_left (by positivity) t

theorem cancel (hw : l + w ≤ b) {x y : ZMod (2 ^ b)}
    (e : (2 ^ l : ℕ) • x = (2 ^ l : ℕ) • y) :
    lower (show w ≤ b by omega) x = lower (show w ≤ b by omega) y := by
  rw [← sub_eq_zero, ← map_sub]
  exact cancel_zero hw (by rw [smul_sub, e, sub_self])

theorem shifted_zero (hw : l + w ≤ b) (x : ZMod (2 ^ b)) :
    lower (show w ≤ b by omega) x = 0 ↔ (2 ^ l : ℕ) • x ∈ deep _ (l + w) := by
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := (lower_zero _ _).mp h
    exact ⟨y, by rw [pow_add, mul_smul]⟩
  · rintro ⟨y, hy⟩
    rw [pow_add, mul_smul] at hy
    rw [← cancel hw hy]
    exact (lower_zero _ _).mpr ⟨y, rfl⟩

end

end SectionConjecture.LogBound.DigitBlocks
