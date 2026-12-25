import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Affine blocks and their normal subgroups

In draft §5 (`sec:metrotower`, splitglobal.tex lines 297–308), the translation lattice
is `T = ℤ_p^d`. We realize `Γ = T ⋊ G` and `P = p^u T ⋊ H` as `group G 0` and `group H u`.
Normality follows from the congruence on the linear part of a conjugate in `P`.
-/

set_option autoImplicit false

namespace SectionConjecture.PartI.Affine

open Matrix

/-- Translation columns for the affine action of §5. -/
abbrev Col (p d : ℕ) [Fact p.Prime] := Matrix (Fin d) Unit ℤ_[p]

/-- The linear group acting on the translation lattice. -/
abbrev Lin (p d : ℕ) [Fact p.Prime] := (Matrix (Fin d) (Fin d) ℤ_[p])ˣ

/-- The ambient linear group in one more dimension. -/
abbrev Big (p d : ℕ) [Fact p.Prime] := (Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℤ_[p])ˣ

variable {p d : ℕ} [Fact p.Prime]

/-- The affine map `x ↦ h x + a` acting on columns `(x, 1)` in §5. -/
noncomputable def block (h : Lin p d) (a : Col p d) : Big p d where
  val := fromBlocks h.val a 0 1
  inv := fromBlocks h.inv (-(h.inv * a)) 0 1
  val_inv := by simp [fromBlocks_multiply, ← Matrix.mul_assoc]
  inv_val := by simp [fromBlocks_multiply]

/-- The underlying matrix of an affine block. -/
@[simp] theorem block_val (h : Lin p d) (a : Col p d) :
    (block h a).val = fromBlocks h.val a 0 1 := rfl

/-- The identity affine map. -/
@[simp] theorem block_one : block (1 : Lin p d) 0 = 1 :=
  Units.ext fromBlocks_one

/-- Multiplication in the semidirect product of §5. -/
theorem block_mul (h : Lin p d) (a : Col p d) (k : Lin p d) (b : Col p d) :
    block h a * block k b = block (h * k) (h.val * b + a) := by
  apply Units.ext
  simp [fromBlocks_multiply]

/-- Inverting a block pulls its negated translation back by the linear part. -/
theorem block_inv (h : Lin p d) (a : Col p d) :
    (block h a)⁻¹ = block h⁻¹ (-(h.inv * a)) :=
  Units.ext rfl

/-- Both parameters are determined by the upper blocks. -/
@[simp] theorem block_eq_iff {h k : Lin p d} {a b : Col p d} :
    block h a = block k b ↔ h = k ∧ a = b := by
  rw [← Units.val_inj, block_val, block_val, fromBlocks_inj, Units.val_inj]
  simp

/-- The translation of a power is the geometric sum from §5, lines 305–307. -/
theorem block_pow (h : Lin p d) (a : Col p d) (n : ℕ) :
    block h a ^ n = block (h ^ n) ((∑ i ∈ Finset.range n, h.val ^ i) * a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, block_mul, pow_succ, Units.val_pow_eq_pow_val,
      Finset.sum_range_succ, Matrix.add_mul, add_comm]

/-- Conjugation in `Γ` separates the translated column from the error in the linear action. -/
theorem block_conj (k : Lin p d) (b : Col p d) (h : Lin p d) (a : Col p d) :
    block k b * block h a * (block k b)⁻¹ =
      block (k * h * k⁻¹) (k.val * a + (b - (k * h * k⁻¹).val * b)) := by
  rw [block_inv, block_mul, block_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
    add_comm, add_assoc, sub_eq_add_neg, Units.val_mul (k * h), Units.inv_eq_val_inv]

/-- The column belongs to `p^u T` in §5, line 297. -/
def DivCol (u : ℕ) (a : Col p d) : Prop := ∀ i, (p : ℤ_[p]) ^ u ∣ a i ()

namespace DivCol

variable {u v r : ℕ} {a b : Col p d}

/-- The zero column belongs to every level. -/
@[simp] theorem zero (u : ℕ) : DivCol u (0 : Col p d) :=
  fun _ => dvd_zero _

/-- Level zero imposes no condition on the translation. -/
@[simp] theorem level_zero (a : Col p d) : DivCol 0 a := by
  simp [DivCol]

/-- The sum of two columns at level `u` is still at level `u`. -/
theorem add (ha : DivCol u a) (hb : DivCol u b) : DivCol u (a + b) :=
  fun i => dvd_add (ha i) (hb i)

/-- The difference of two columns at level `u` is still at level `u`. -/
theorem sub (ha : DivCol u a) (hb : DivCol u b) : DivCol u (a - b) :=
  fun i => dvd_sub (ha i) (hb i)

/-- Negation preserves column divisibility. -/
theorem neg (ha : DivCol u a) : DivCol u (-a) :=
  fun i => dvd_neg.mpr (ha i)

/-- A column at a deeper level belongs to every shallower level. -/
theorem weaken (ha : DivCol v a) (huv : u ≤ v) : DivCol u a :=
  fun i => (pow_dvd_pow _ huv).trans (ha i)

/-- An entrywise multiple of `p^r` takes `p^u T` into `p^(r+u) T`. -/
theorem mul_of_dvd (ha : DivCol u a) {M : Matrix (Fin d) (Fin d) ℤ_[p]}
    (hM : ∀ i j, (p : ℤ_[p]) ^ r ∣ M i j) : DivCol (r + u) (M * a) := by
  intro i
  rw [pow_add, Matrix.mul_apply]
  exact Finset.dvd_sum fun j _ => mul_dvd_mul (hM i j) (ha j)

/-- Integral matrices preserve the translation lattice at each level. -/
theorem mul (ha : DivCol u a) (M : Matrix (Fin d) (Fin d) ℤ_[p]) : DivCol u (M * a) := by
  simpa only [zero_add] using ha.mul_of_dvd (M := M) (r := 0) (by simp)

/-- The displacement by a linear map trivial modulo `p^r` gains `r` levels (§5, lines 297–300). -/
theorem mul_sub (ha : DivCol u a) {h : Lin p d}
    (hcong : ∀ i j, (p : ℤ_[p]) ^ r ∣ (h.val - 1) i j) :
    DivCol (r + u) (h.val * a - a) := by
  simpa only [Matrix.sub_mul, Matrix.one_mul] using ha.mul_of_dvd hcong

end DivCol

variable {G H : Subgroup (Lin p d)} {u : ℕ}

/-- The block subgroup `p^u T ⋊ H` of §5, lines 297–303. Level zero gives the full
translation lattice. -/
def group (H : Subgroup (Lin p d)) (u : ℕ) : Subgroup (Big p d) where
  carrier := {g | ∃ h ∈ H, ∃ a : Col p d, DivCol u a ∧ g = block h a}
  one_mem' := ⟨1, H.one_mem, 0, DivCol.zero u, block_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨h, hh, a, ha, rfl⟩ ⟨k, hk, b, hb, rfl⟩
    exact ⟨h * k, H.mul_mem hh hk, _, (hb.mul h.val).add ha, block_mul h a k b⟩
  inv_mem' := by
    rintro _ ⟨h, hh, a, ha, rfl⟩
    exact ⟨h⁻¹, H.inv_mem hh, _, (ha.mul h.inv).neg, block_inv h a⟩

/-- Represent a subgroup element by a linear part and a divisible translation. -/
theorem exists_block {g : Big p d} (hg : g ∈ group H u) :
    ∃ h ∈ H, ∃ a : Col p d, DivCol u a ∧ g = block h a := hg

/-- Membership of a given block tests the two parameters separately. -/
@[simp] theorem block_mem_group_iff {h : Lin p d} {a : Col p d} :
    block h a ∈ group H u ↔ h ∈ H ∧ DivCol u a := by
  constructor
  · intro hg
    obtain ⟨k, hk, b, hb, e⟩ := exists_block hg
    obtain ⟨rfl, rfl⟩ := block_eq_iff.mp e
    exact ⟨hk, hb⟩
  · rintro ⟨hh, ha⟩
    exact ⟨h, hh, a, ha, rfl⟩

/-- The matrix description of `P` in §5, line 297, also used at deeper levels. -/
theorem mem_group_iff (H : Subgroup (Lin p d)) (u : ℕ) (g : Big p d) :
    g ∈ group H u ↔ ∃ h ∈ H, ∃ a : Col p d, DivCol u a ∧ g.val = fromBlocks h.val a 0 1 := by
  constructor
  · intro hg
    obtain ⟨h, hh, a, ha, rfl⟩ := exists_block hg
    exact ⟨h, hh, a, ha, block_val h a⟩
  · rintro ⟨h, hh, a, ha, e⟩
    exact ⟨h, hh, a, ha, Units.ext e⟩

/-- The matrix description of `Γ = T ⋊ G` in §5. -/
theorem mem_group_zero_iff (G : Subgroup (Lin p d)) (g : Big p d) :
    g ∈ group G 0 ↔ ∃ k ∈ G, ∃ b : Col p d, g.val = fromBlocks k.val b 0 1 := by
  simp only [mem_group_iff, DivCol.level_zero, true_and]

/-- The inclusion of `P` in `Γ` from §5, lines 297–300. -/
theorem group_le_group_zero (hHG : H ≤ G) (u : ℕ) : group H u ≤ group G 0 := by
  intro g hg
  obtain ⟨h, hh, a, _, rfl⟩ := exists_block hg
  exact block_mem_group_iff.mpr ⟨hHG hh, DivCol.level_zero a⟩

/-- Normality of `P` in `Γ` (§5, lines 297–300). The linear conjugate belongs to `H`,
so its displacement of any translation is divisible by `p^(u+1)`. -/
theorem group_normal (hHG : H ≤ G) (hHn : (H.subgroupOf G).Normal)
    (hcong : ∀ h ∈ H, ∀ i j, (p : ℤ_[p]) ^ (u + 1) ∣ (h.val - 1) i j) :
    ((group H u).subgroupOf (group G 0)).Normal := by
  rw [Subgroup.normal_subgroupOf_iff (group_le_group_zero hHG u)]
  intro x y hx hy
  obtain ⟨h, hh, a, ha, rfl⟩ := exists_block hx
  obtain ⟨k, hk, b, hb, rfl⟩ := exists_block hy
  have hc := (Subgroup.normal_subgroupOf_iff hHG).mp hHn h k hh hk
  rw [block_conj, block_mem_group_iff]
  refine ⟨hc, (ha.mul k.val).add ?_⟩
  simpa only [neg_sub] using ((hb.mul_sub (hcong _ hc)).weaken (Nat.le_succ u)).neg

end SectionConjecture.PartI.Affine
