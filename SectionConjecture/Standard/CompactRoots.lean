import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact

/-!
# Roots deep in a compact p-adic matrix group

Preparation for Bogomolov's homothety theorem, used in (11.4) (`eq:matrix`,
`trperiod.tex`) and draft Lemma 8.1 (`lem:avoid`, `cutjoint.tex`).

Let G be a group in a ring R with R/pR finite. The leading terms modulo p of the elements
of G congruent to 1 modulo p^m increase with m ≥ 2, by taking p-th powers. Hence they
stabilize at some b. From then on every element of G congruent to 1 modulo p^(m+1) is, to any
precision, the p-th power of an element of G congruent to 1 modulo p^m. Compactness
gives an exact root.
-/

namespace SectionConjecture.Standard.CompactRoots

section Algebra

variable {R : Type*} [Ring R]

/-! ### Congruences modulo a natural number -/

/-- `y` is congruent to `x` modulo `n`. -/
def Cong (n : ℕ) (x y : R) : Prop := ∃ a : R, y = x + n • a

/-- Congruence is reflexive. -/
theorem Cong.refl (n : ℕ) (x : R) : Cong n x x := ⟨0, by rw [smul_zero, add_zero]⟩

/-- Congruence is symmetric. -/
theorem Cong.symm {n : ℕ} {x y : R} (h : Cong n x y) : Cong n y x := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨-a, by rw [smul_neg, add_neg_cancel_right]⟩

/-- Congruence is transitive. -/
theorem Cong.trans {n : ℕ} {x y z : R} (h : Cong n x y) (h' : Cong n y z) : Cong n x z := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, by rw [smul_add, add_assoc]⟩

/-- Reduce a congruence to a divisor of its modulus. -/
theorem Cong.mono {m n : ℕ} {x y : R} (hd : n ∣ m) (h : Cong m x y) : Cong n x y := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨a, rfl⟩ := h
  exact ⟨k • a, by rw [mul_smul]⟩

/-- Multiplication on the left preserves congruences. -/
theorem Cong.mul_left {n : ℕ} {x y : R} (z : R) (h : Cong n x y) :
    Cong n (z * x) (z * y) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨z * a, by rw [mul_add, mul_smul_comm]⟩

/-- Multiplication on the right preserves congruences. -/
theorem Cong.mul_right {n : ℕ} {x y : R} (z : R) (h : Cong n x y) :
    Cong n (x * z) (y * z) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨a * z, by rw [add_mul, smul_mul_assoc]⟩

/-- Commutation modulo `n` passes to powers of one factor. -/
theorem Cong.pow_comm {n : ℕ} {u h : R} (hc : Cong n (u * h) (h * u)) (k : ℕ) :
    Cong n (u ^ k * h) (h * u ^ k) := by
  induction k with
  | zero => simpa using Cong.refl n h
  | succ k ih =>
    have h1 := hc.mul_left (u ^ k)
    have h2 := ih.mul_right u
    rw [← mul_assoc (u ^ k) u h, ← mul_assoc (u ^ k) h u, ← pow_succ u k] at h1
    rw [mul_assoc h (u ^ k) u, ← pow_succ u k] at h2
    exact h1.trans h2

/-- Elements commuting modulo `n` satisfy `(h u)^k ≡ h^k u^k`. -/
theorem Cong.mul_pow {n : ℕ} {u h : R} (hc : Cong n (u * h) (h * u)) (k : ℕ) :
    Cong n (h ^ k * u ^ k) ((h * u) ^ k) := by
  induction k with
  | zero => simpa using Cong.refl n (1 : R)
  | succ k ih =>
    have h1 : Cong n (h ^ k * (h * u ^ k) * u) (h ^ k * (u ^ k * h) * u) :=
      ((hc.pow_comm k).symm.mul_left (h ^ k)).mul_right u
    have h2 := ih.mul_right (h * u)
    have e1 : h ^ (k + 1) * u ^ (k + 1) = h ^ k * (h * u ^ k) * u := by
      simp only [pow_succ, mul_assoc]
    have e2 : h ^ k * (u ^ k * h) * u = h ^ k * u ^ k * (h * u) := by
      simp only [mul_assoc]
    rw [e2] at h1
    rw [e1, pow_succ (h * u) k]
    exact h1.trans h2

/-! ### The two expansions -/

private theorem expand (x y z : R) :
    (1 + y + z) * (1 + x) = 1 + (y + x) + (z + z * x + y * x) := by
  rw [mul_add, mul_one, add_mul, add_mul, one_mul]
  abel

/-- `(1 + x)^n = 1 + n x + x^2 r`, in a ring that need not be commutative. -/
theorem exists_one_add_pow_eq (x : R) (n : ℕ) :
    ∃ r, (1 + x) ^ n = 1 + n • x + x * x * r := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r + r * x + n • (1 : R), ?_⟩
    have e : x * x * (r + r * x + n • (1 : R)) =
        x * x * r + x * x * r * x + n • x * x := by
      rw [mul_add, mul_add, mul_smul_comm, mul_one, smul_mul_assoc, ← mul_assoc (x * x) r x]
    rw [pow_succ, hr, succ_nsmul, e]
    exact expand x (n • x) (x * x * r)

/-- Products of two multiples of `N` have a factor `N²`. -/
theorem smul_mul_smul_mul (N : ℕ) (a r : R) :
    N • a * (N • a) * r = (N * N) • (a * a * r) := by
  rw [smul_mul_assoc N a (N • a), mul_smul_comm N a a, smul_mul_assoc, smul_mul_assoc, mul_smul]

private theorem add_smul_add (N p : ℕ) (a c r : R) :
    1 + N • (a + p • (c + r)) = 1 + N • (a + p • c) + (N * p) • r := by
  rw [mul_smul, smul_add p c r, ← add_assoc a, smul_add N (a + p • c), ← add_assoc]

/-- For `m ≥ 2` the `p`-th power keeps the leading term and raises the depth by one. -/
theorem cong_one_add_pow {p m : ℕ} (hm : 2 ≤ m) (a : R) :
    Cong (p ^ (m + 2)) (1 + p ^ (m + 1) • a) ((1 + p ^ m • a) ^ p) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨r, hr⟩ := exists_one_add_pow_eq (p ^ m • a) p
  have hN : p ^ m * p ^ m = p ^ (m + 2) * p ^ k := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  refine ⟨p ^ k • (a * a * r), ?_⟩
  rw [hr, smul_mul_smul_mul, hN, mul_smul (p ^ (m + 2)) (p ^ k), ← mul_smul p (p ^ m) a,
    ← pow_succ']

/-- Congruence is preserved by taking a natural power. -/
theorem Cong.pow {n : ℕ} {a d : R} (h : Cong n a d) (k : ℕ) : Cong n (a ^ k) (d ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using Cong.refl n (1 : R)
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (ih.mul_right a).trans (h.mul_left (d ^ k))

private theorem scalar_pow_cong {p b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    Cong (p ^ (b + k)) 1 ((1 + p ^ b • (1 : ℤ)) ^ (p ^ k)) := by
  induction k with
  | zero => exact ⟨1, by simp only [pow_zero, pow_one, Nat.add_zero]⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨c, hc⟩ := cong_one_add_pow (p := p) (m := b + k) (by omega) a
    refine ⟨a + p • c, ?_⟩
    rw [pow_succ p k, pow_mul, ha, hc, ← Nat.add_assoc b k 1, smul_add, ← mul_smul,
      ← pow_succ p (b + k + 1), add_assoc]

private theorem exists_scalar_pow_coeff {p b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    ∃ e : ℕ, (1 + p ^ b) ^ (p ^ k) = 1 + e * p ^ (b + k) := by
  obtain ⟨a, ha⟩ := scalar_pow_cong (p := p) hb k
  have hpos : 1 ≤ (1 + p ^ b) ^ (p ^ k) := Nat.one_le_pow _ _ (by omega)
  have ha' : (((1 + p ^ b) ^ (p ^ k) : ℕ) : ℤ) = 1 + (p ^ (b + k) : ℕ) * a := by
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, nsmul_eq_mul, mul_one] using ha
  have hdiv : ((p ^ (b + k) : ℕ) : ℤ) ∣ (((1 + p ^ b) ^ (p ^ k) - 1 : ℕ) : ℤ) := by
    refine ⟨a, ?_⟩
    rw [Nat.cast_sub hpos, Nat.cast_one, ha', add_sub_cancel_left]
  obtain ⟨e, he⟩ := Int.natCast_dvd_natCast.mp hdiv
  refine ⟨e, ?_⟩
  rw [Nat.mul_comm e]
  omega

/-- A power of an element congruent to `1 + p^(b+k)` agrees with the `p^k`-th power of
`1 + p^b` to precision `p^(b+k+r)` when `r ≤ b+k`. -/
theorem exists_power_approx {p b k r : ℕ} {x : R} (hb : 2 ≤ b) (hr : r ≤ b + k)
    (h : Cong (p ^ (b + k + r)) (1 + p ^ (b + k) • (1 : R)) x) :
    ∃ e : ℕ, Cong (p ^ (b + r + k)) ((1 + p ^ b • (1 : R)) ^ (p ^ k)) (x ^ e) := by
  obtain ⟨e, he⟩ := exists_scalar_pow_coeff (p := p) hb k
  have hscalar : (1 + p ^ b • (1 : R)) ^ (p ^ k) = 1 + e • (p ^ (b + k) • (1 : R)) :=
    by simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_mul, nsmul_eq_mul, mul_one]
      using congrArg (fun a : ℕ ↦ (a : R)) he
  obtain ⟨a, ha⟩ := exists_one_add_pow_eq (p ^ (b + k) • (1 : R)) e
  have hd : p ^ (b + k + r) ∣ p ^ (b + k) * p ^ (b + k) := by
    rw [← pow_add]
    exact pow_dvd_pow p (by omega)
  obtain ⟨d, hd⟩ := hd
  have hbase : Cong (p ^ (b + k + r)) ((1 + p ^ b • (1 : R)) ^ (p ^ k))
      ((1 + p ^ (b + k) • (1 : R)) ^ e) := by
    refine ⟨d • ((1 : R) * 1 * a), ?_⟩
    rw [ha, hscalar, smul_mul_smul_mul, hd, mul_smul]
  rw [show b + r + k = b + k + r by omega]
  exact ⟨e, hbase.trans (h.pow e)⟩

/-- Congruences of a fixed modulus can be added. -/
theorem Cong.add {n : ℕ} {a b c d : R}
    (h : Cong n a b) (h' : Cong n c d) : Cong n (a + c) (b + d) := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨v, rfl⟩ := h'
  refine ⟨u + v, ?_⟩
  rw [smul_add]
  abel

/-- Scaling a congruence also scales its modulus. -/
theorem Cong.scale (r : ℕ) {n : ℕ} {a b : R} (h : Cong n a b) :
    Cong (r * n) (r • a) (r • b) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨c, by rw [smul_add, mul_smul]⟩

private theorem nsmul_of_cong (r : ℕ) {n : ℕ} {a b : R} (h : Cong n a b) :
    Cong n (r • a) (r • b) :=
  (Cong.scale r h).mono (dvd_mul_left n r)

private theorem one_cong_pow {n : ℕ} {x : R} (hx : Cong n 1 x) (k : ℕ) :
    Cong n 1 (x ^ k) := by
  simpa only [one_pow] using hx.pow k

private theorem cong_mul_add_smul {m s : ℕ} (hms : m ∣ s) {x y : R}
    (hx : Cong m 1 x) (hy : Cong m 1 y) (a : R) (k : ℕ) :
    Cong (s * m) (x * y + (k + 1) • (s • a))
      ((x + k • (s • a)) * (y + s • a)) := by
  let z := s • a
  have h₀ : Cong m 0 z := (show Cong s 0 z from ⟨a, (zero_add _).symm⟩).mono hms
  have h₁ : Cong (s * m) z (x * z) := by
    simpa only [z, one_mul, mul_smul_comm] using Cong.scale s (hx.mul_right a)
  have h₂ : Cong (s * m) z (z * y) := by
    simpa only [z, mul_one, smul_mul_assoc] using Cong.scale s (hy.mul_left a)
  have h₃ : Cong (s * m) 0 (z * z) := by
    simpa only [z, mul_zero, smul_zero, smul_mul_assoc] using Cong.scale s (h₀.mul_left a)
  have hc := Cong.add (Cong.add (Cong.add (Cong.refl (s * m) (x * y)) h₁)
    (nsmul_of_cong k h₂)) (nsmul_of_cong k h₃)
  have hleft : x * y + z + k • z + k • (0 : R) = x * y + (k + 1) • z := by
    rw [succ_nsmul, smul_zero, add_zero]
    abel
  have hright : x * y + x * z + k • (z * y) + k • (z * z) = (x + k • z) * (y + z) := by
    simp only [mul_add, add_mul, smul_mul_assoc]
    abel
  rw [hleft, hright] at hc
  exact hc

/-- Linearize a power of an element near one. The error has the product of the
depth of the perturbation and the depth of the original element. -/
theorem cong_pow_add_smul {m s : ℕ} (hms : m ∣ s) {x : R} (hx : Cong m 1 x)
    (a : R) (k : ℕ) :
    Cong (s * m) (x ^ k + k • (s • a)) ((x + s • a) ^ k) := by
  induction k with
  | zero =>
    simpa only [pow_zero, zero_smul, add_zero] using Cong.refl (s * m) (1 : R)
  | succ k ih =>
    rw [pow_succ x k, pow_succ (x + s • a) k]
    exact (cong_mul_add_smul hms (one_cong_pow hx k) hx a k).trans
      (ih.mul_right (x + s • a))

/-- For elements congruent to one modulo `p ^ 2`, agreement of their `p`-th powers
modulo `p ^ (d + 1)` implies agreement of the original elements modulo `p ^ d`. -/
theorem cong_of_cong_pth_powers [Module.IsTorsionFree ℤ R] {p d : ℕ}
    (hp : p ≠ 0) (hd : 2 ≤ d) {x y : R} (hx : Cong (p ^ 2) 1 x)
    (hy : Cong (p ^ 2) 1 y) (h : Cong (p ^ (d + 1)) (x ^ p) (y ^ p)) :
    Cong (p ^ d) x y := by
  have : IsAddTorsionFree R := IsAddTorsionFree.of_isTorsionFree ℤ R
  induction d, hd using Nat.le_induction with
  | base => exact hx.symm.trans hy
  | succ d hd ih =>
    obtain ⟨a, ha⟩ := ih (h.mono (Nat.pow_dvd_pow p (Nat.le_succ (d + 1))))
    have hlin := cong_pow_add_smul (Nat.pow_dvd_pow p hd) hx a p
    rw [← ha, ← pow_add, ← mul_smul, ← pow_succ'] at hlin
    obtain ⟨c, hc⟩ := h.trans hlin.symm
    have he : a = p • c := by
      apply nsmul_right_injective (pow_ne_zero (d + 1) hp)
      change p ^ (d + 1) • a = p ^ (d + 1) • (p • c)
      rw [← mul_smul, ← pow_succ]
      exact add_left_cancel hc
    exact ⟨c, by rw [ha, pow_succ p d, mul_smul, ← he]⟩

/-- Taking a `p ^ k`-th power of elements congruent to one modulo `p ^ 2`
costs at most `k` digits when recovering their congruence. -/
theorem cong_of_cong_iterated_powers [Module.IsTorsionFree ℤ R] {p d : ℕ}
    (hp : p ≠ 0) (hd : 2 ≤ d) {x y : R} (hx : Cong (p ^ 2) 1 x)
    (hy : Cong (p ^ 2) 1 y) (k : ℕ)
    (h : Cong (p ^ (d + k)) (x ^ (p ^ k)) (y ^ (p ^ k))) : Cong (p ^ d) x y := by
  induction k with
  | zero => simpa only [Nat.add_zero, pow_zero, pow_one] using h
  | succ k ih =>
    apply ih
    refine cong_of_cong_pth_powers hp (Nat.le_trans hd (Nat.le_add_right d k))
      (one_cong_pow hx (p ^ k)) (one_cong_pow hy (p ^ k)) ?_
    simpa only [Nat.add_succ, pow_succ p k, pow_mul] using h

private theorem swap (Y V : R) :
    (1 + Y) * (1 + V) = (1 + V) * (1 + Y) + (Y * V - V * Y) := by
  simp only [mul_add, add_mul, mul_one, one_mul]
  abel

/-- Elements of depths `M` and `N` commute modulo `M N`. -/
theorem cong_mul_comm (M N : ℕ) (y v : R) :
    Cong (M * N) ((1 + N • v) * (1 + M • y)) ((1 + M • y) * (1 + N • v)) := by
  have h1 : M • y * (N • v) = (M * N) • (y * v) := by
    rw [smul_mul_assoc, mul_smul_comm, mul_smul]
  have h2 : N • v * (M • y) = (M * N) • (v * y) := by
    rw [smul_mul_assoc, mul_smul_comm, Nat.mul_comm M N, mul_smul]
  refine ⟨y * v - v * y, ?_⟩
  rw [smul_sub, ← h1, ← h2]
  exact swap _ _

/-! ### Leading terms -/

variable {p b m : ℕ} {G : Submonoid R}

/-- `a` modulo `p` is the leading term of an element of `G` of depth `m`. -/
def Lead (p : ℕ) (G : Submonoid R) (m : ℕ) (a : R) : Prop :=
  ∃ c : R, 1 + p ^ m • (a + p • c) ∈ G

/-- An element of the group gives a leading term. -/
theorem Lead.of_mem {a : R} (h : 1 + p ^ m • a ∈ G) : Lead p G m a :=
  ⟨0, by rwa [smul_zero, add_zero]⟩

/-- Adding a multiple of the prime preserves the leading term. -/
theorem Lead.shift {a : R} (h : Lead p G m a) (d : R) : Lead p G m (a + p • d) := by
  obtain ⟨c, hc⟩ := h
  have e : a + p • d + p • (c - d) = a + p • c := by
    rw [smul_sub]
    abel
  exact ⟨c - d, by rwa [e]⟩

/-- Remove a multiple of the prime from the representative of a leading term. -/
theorem Lead.of_shift {a d : R} (h : Lead p G m (a + p • d)) : Lead p G m a := by
  obtain ⟨c, hc⟩ := h
  exact ⟨d + c, by rwa [smul_add p d c, ← add_assoc a]⟩

/-- Leading terms persist at the next depth. -/
theorem Lead.succ {a : R} (hm : 2 ≤ m) (h : Lead p G m a) : Lead p G (m + 1) a := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨r, hr⟩ := cong_one_add_pow (p := p) hm (a + p • c)
  have hs : p ^ (m + 2) = p ^ (m + 1) * p := pow_succ p (m + 1)
  refine ⟨c + r, ?_⟩
  rw [add_smul_add, ← hs, ← hr]
  exact G.pow_mem hc p

/-- From depth `b` on, `G` acquires no new leading terms. -/
structure Stable (p : ℕ) (G : Submonoid R) (b : ℕ) : Prop where
  two_le : 2 ≤ b
  lead : ∀ m, b ≤ m → ∀ a, Lead p G (m + 1) a → Lead p G m a

private theorem exists_forall_le (f : ℕ → ℕ) (N : ℕ) (h : ∀ m, f m ≤ N) :
    ∃ b, ∀ m, f m ≤ f b := by
  by_contra! hc
  have key : ∀ n, ∃ b, n ≤ f b := by
    intro n
    induction n with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨m, hm⟩ := hc b
      exact ⟨m, by omega⟩
  obtain ⟨b, hb⟩ := key (N + 1)
  have := h b
  omega

/-- If `R/pR` is finite, the ascending chain of leading terms stabilizes. -/
theorem exists_stable (p : ℕ) (G : Submonoid R)
    (hfin : ∃ S : Finset R, ∀ x : R, ∃ s ∈ S, ∃ c : R, x = s + p • c) :
    ∃ b, Stable p G b := by
  classical
  obtain ⟨S, hS⟩ := hfin
  let L : ℕ → Finset R := fun m => S.filter fun s => Lead p G m s
  have hL : ∀ m s, s ∈ L m ↔ s ∈ S ∧ Lead p G m s := fun m s => Finset.mem_filter
  have hstep : ∀ m, 2 ≤ m → L m ⊆ L (m + 1) := fun m hm s hs =>
    (hL _ _).mpr ⟨((hL _ _).mp hs).1, ((hL _ _).mp hs).2.succ hm⟩
  have hchain : ∀ b, 2 ≤ b → ∀ m, b ≤ m → L b ⊆ L m := by
    intro b hb m hm
    induction m, hm using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ m hm ih => exact Finset.Subset.trans ih (hstep m (hb.trans hm))
  obtain ⟨b, hb⟩ := exists_forall_le (fun m => (L (m + 2)).card) S.card
    fun m => Finset.card_filter_le _ _
  refine ⟨b + 2, by omega, fun m hm a ha => ?_⟩
  have h1 : (L (m - 1 + 2)).card ≤ (L (b + 2)).card := hb (m - 1)
  rw [show m - 1 + 2 = m + 1 by omega] at h1
  have h2 : (L (b + 2)).card ≤ (L m).card :=
    Finset.card_le_card (hchain (b + 2) (by omega) m hm)
  have he : L m = L (m + 1) :=
    Finset.eq_of_subset_of_card_le (hstep m (by omega)) (h1.trans h2)
  obtain ⟨s, hs, c, rfl⟩ := hS a
  have h3 : s ∈ L (m + 1) := (hL _ _).mpr ⟨hs, ha.of_shift⟩
  rw [← he] at h3
  exact ((hL _ _).mp h3).2.shift c

/-! ### Successive approximation -/

/-- One digit: a root modulo `p^(j+2)` of an element of depth `j+1`. -/
theorem Stable.exists_root_step (hs : Stable p G b) {j : ℕ} (hj : b ≤ j) {w : R}
    (hw : w ∈ G) (hwj : Cong (p ^ (j + 1)) 1 w) :
    ∃ u ∈ G, Cong (p ^ j) 1 u ∧ Cong (p ^ (j + 2)) (u ^ p) w := by
  obtain ⟨a, rfl⟩ := hwj
  obtain ⟨c, hc⟩ := hs.lead j hj a (Lead.of_mem hw)
  refine ⟨_, hc, ⟨a + p • c, rfl⟩, ?_⟩
  have h1 := cong_one_add_pow (p := p) (hs.two_le.trans hj) (a + p • c)
  have hp : p ^ (j + 2) = p ^ (j + 1) * p := pow_succ p (j + 1)
  have h2 : Cong (p ^ (j + 2)) (1 + p ^ (j + 1) • a) (1 + p ^ (j + 1) • (a + p • c)) :=
    ⟨c, by rw [hp, mul_smul (p ^ (j + 1)) p c, smul_add (p ^ (j + 1)) a (p • c), ← add_assoc]⟩
  exact h1.symm.trans h2.symm

/-- Roots modulo `p^(m+2+n)`. If `h^p ≡ g` to precision `e`, correct `h` by an approximate
root of `h^(-p) g`, which has depth `e`. -/
theorem Stable.exists_approx_root_add (hs : Stable p G b)
    (hG : ∀ g ∈ G, ∃ g' ∈ G, g * g' = 1 ∧ g' * g = 1) (hm : b ≤ m) {g : R}
    (hg : g ∈ G) (hgm : Cong (p ^ (m + 1)) 1 g) (n : ℕ) :
    ∃ h ∈ G, Cong (p ^ m) 1 h ∧ Cong (p ^ (m + 2 + n)) (h ^ p) g := by
  induction n with
  | zero => exact hs.exists_root_step hm hg hgm
  | succ n ih =>
    obtain ⟨h, hh, hh1, hhg⟩ := ih
    obtain ⟨h', hh', hr, hl⟩ := hG _ (G.pow_mem hh p)
    have hw : Cong (p ^ (m + 1 + n + 1)) 1 (h' * g) := by
      have h0 := hhg.mul_left h'
      rw [hl, show m + 2 + n = m + 1 + n + 1 by omega] at h0
      exact h0
    obtain ⟨u, hu, hu1, hug⟩ :=
      hs.exists_root_step (j := m + 1 + n) (by omega) (G.mul_mem hh' hg) hw
    have hcomm : Cong (p ^ (m + 1 + n + 2)) (u * h) (h * u) := by
      obtain ⟨y, hy⟩ := hh1
      obtain ⟨v, hv⟩ := hu1
      have h0 := cong_mul_comm (p ^ m) (p ^ (m + 1 + n)) y v
      rw [← hy, ← hv, ← pow_add] at h0
      have h2 := hs.two_le
      have hle : m + 1 + n + 2 ≤ m + (m + 1 + n) := by omega
      exact h0.mono (pow_dvd_pow p hle)
    refine ⟨h * u, G.mul_mem hh hu, ?_, ?_⟩
    · have hle : m ≤ m + 1 + n := by omega
      have h1 := (hu1.mono (pow_dvd_pow p hle)).mul_left h
      rw [mul_one] at h1
      exact hh1.trans h1
    · have h1 := hug.mul_left (h ^ p)
      rw [← mul_assoc (h ^ p) h' g, hr, one_mul] at h1
      rw [show m + 2 + (n + 1) = m + 1 + n + 2 by omega]
      exact (hcomm.mul_pow p).symm.trans h1

/-- Roots to arbitrary precision `p^n`. No topology is needed. -/
theorem Stable.exists_approx_root (hs : Stable p G b)
    (hG : ∀ g ∈ G, ∃ g' ∈ G, g * g' = 1 ∧ g' * g = 1) (hm : b ≤ m) {g : R}
    (hg : g ∈ G) (hgm : Cong (p ^ (m + 1)) 1 g) (n : ℕ) :
    ∃ h ∈ G, Cong (p ^ m) 1 h ∧ Cong (p ^ n) (h ^ p) g := by
  obtain ⟨h, hh, h1, h2⟩ := hs.exists_approx_root_add hG hm hg hgm n
  have hle : n ≤ m + 2 + n := by omega
  exact ⟨h, hh, h1, h2.mono (pow_dvd_pow p hle)⟩

end Algebra

/-! ### Exact roots by compactness -/

section Compact

variable {R : Type*} [Ring R] {Γ : Type*} [Group Γ]

/-- For a compact group acting with closed congruence subgroups, there is one `b ≥ 2` such
that at every depth `m ≥ b` each element of depth `m+1` in the image is the `p`-th power
of an element of depth `m` in the image. -/
theorem exists_root [TopologicalSpace Γ] [ContinuousMul Γ] [CompactSpace Γ]
    (p : ℕ) (ρ : Γ →* R)
    (hfin : ∃ S : Finset R, ∀ x : R, ∃ s ∈ S, ∃ c : R, x = s + p • c)
    (hsep : ∀ x y : R, (∀ n : ℕ, Cong (p ^ n) x y) → x = y)
    (hclosed : ∀ n : ℕ, IsClosed {γ : Γ | Cong (p ^ n) 1 (ρ γ)}) :
    ∃ b, 2 ≤ b ∧ ∀ m, b ≤ m → ∀ γ, Cong (p ^ (m + 1)) 1 (ρ γ) →
      ∃ δ, Cong (p ^ m) 1 (ρ δ) ∧ ρ δ ^ p = ρ γ := by
  have hG : ∀ g ∈ MonoidHom.mrange ρ, ∃ g' ∈ MonoidHom.mrange ρ, g * g' = 1 ∧ g' * g = 1 := by
    intro g hg
    obtain ⟨x, rfl⟩ := MonoidHom.mem_mrange.mp hg
    exact ⟨ρ x⁻¹, MonoidHom.mem_mrange.mpr ⟨x⁻¹, rfl⟩,
      by rw [← map_mul, mul_inv_cancel, map_one], by rw [← map_mul, inv_mul_cancel, map_one]⟩
  obtain ⟨b, hb⟩ := exists_stable p (MonoidHom.mrange ρ) hfin
  refine ⟨b, hb.two_le, fun m hm γ hγ => ?_⟩
  have hiff : ∀ (n : ℕ) (α : Γ),
      Cong (p ^ n) 1 (ρ (γ⁻¹ * α)) ↔ Cong (p ^ n) (ρ α) (ρ γ) := by
    intro n α
    constructor
    · intro h
      have h1 := h.mul_left (ρ γ)
      rw [mul_one, ← map_mul, mul_inv_cancel_left] at h1
      exact h1.symm
    · intro h
      have h1 := h.symm.mul_left (ρ γ⁻¹)
      rw [← map_mul, ← map_mul, inv_mul_cancel, map_one] at h1
      exact h1
  have hcont : Continuous fun δ : Γ => γ⁻¹ * δ ^ p :=
    continuous_const.mul (continuous_id.pow p)
  let C : ℕ → Set Γ := fun n => {δ : Γ | Cong (p ^ m) 1 (ρ δ)} ∩
    (fun δ : Γ => γ⁻¹ * δ ^ p) ⁻¹' {α : Γ | Cong (p ^ n) 1 (ρ α)}
  have hmem : ∀ n δ, δ ∈ C n ↔
      Cong (p ^ m) 1 (ρ δ) ∧ Cong (p ^ n) 1 (ρ (γ⁻¹ * δ ^ p)) := fun _ _ => Iff.rfl
  have hC : ∀ n, IsClosed (C n) := fun n => (hclosed m).inter ((hclosed n).preimage hcont)
  have hanti : ∀ i j, i ≤ j → C j ⊆ C i := fun i j hij δ hδ =>
    (hmem i δ).mpr ⟨((hmem j δ).mp hδ).1, ((hmem j δ).mp hδ).2.mono (pow_dvd_pow p hij)⟩
  have hdir : Directed (· ⊇ ·) C := fun i j =>
    ⟨max i j, hanti i _ (le_max_left i j), hanti j _ (le_max_right i j)⟩
  have hne : ∀ n, (C n).Nonempty := by
    intro n
    obtain ⟨h, hh, h1, h2⟩ := hb.exists_approx_root hG hm (g := ρ γ)
      (MonoidHom.mem_mrange.mpr ⟨γ, rfl⟩) hγ n
    obtain ⟨δ, rfl⟩ := MonoidHom.mem_mrange.mp hh
    exact ⟨δ, (hmem n δ).mpr ⟨h1, (hiff n (δ ^ p)).mpr (by rwa [map_pow])⟩⟩
  obtain ⟨δ, hδ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hdir hne (fun n => (hC n).isCompact) hC
  have hall := fun n => (hmem n δ).mp (Set.mem_iInter.mp hδ n)
  refine ⟨δ, (hall 0).1, ?_⟩
  rw [← map_pow]
  exact hsep _ _ fun n => (hiff n (δ ^ p)).mp (hall n).2

/-- Iterate: elements of depth `m+k` are exact `p^k`-th powers from depth `m`. -/
theorem exists_iterated_root {p b m : ℕ} {ρ : Γ →* R}
    (hroot : ∀ m, b ≤ m → ∀ γ, Cong (p ^ (m + 1)) 1 (ρ γ) →
      ∃ δ, Cong (p ^ m) 1 (ρ δ) ∧ ρ δ ^ p = ρ γ) (hm : b ≤ m) (k : ℕ) :
    ∀ γ, Cong (p ^ (m + k)) 1 (ρ γ) → ∃ δ, Cong (p ^ m) 1 (ρ δ) ∧ ρ δ ^ p ^ k = ρ γ := by
  induction k with
  | zero => exact fun γ hγ => ⟨γ, hγ, by rw [pow_zero p, pow_one]⟩
  | succ k ih =>
    intro γ hγ
    obtain ⟨ε, hε, hεγ⟩ := hroot (m + k) (by omega) γ hγ
    obtain ⟨δ, hδ, hδε⟩ := ih ε hε
    exact ⟨δ, hδ, by rw [pow_succ p k, pow_mul, hδε, hεγ]⟩

end Compact

/-! ### The hypotheses for endomorphisms of a lattice -/

section Padic

variable {p : ℕ} [Fact p.Prime]

/-- A natural number approximating a p-adic integer, with integral error quotient. -/
theorem exists_residue (z : ℤ_[p]) (l : ℕ) :
    ∃ c : ℤ_[p], z = ((PadicInt.toZModPow l z).val : ℤ_[p]) + p ^ l • c := by
  have : NeZero (p ^ l) := ⟨pow_ne_zero l (Fact.out : p.Prime).ne_zero⟩
  have h : z - ((PadicInt.toZModPow l z).val : ℤ_[p]) ∈
      RingHom.ker (PadicInt.toZModPow l) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  exact ⟨c, by rw [add_comm, ← sub_eq_iff_eq_add, hc, nsmul_eq_mul, Nat.cast_pow]⟩

/-- A finite `ℤ_p`-module has finitely many residues modulo `p`. -/
theorem exists_finset_residues (M : Type*) [AddCommGroup M] [Module ℤ_[p] M]
    [Module.Finite ℤ_[p] M] :
    ∃ S : Finset M, ∀ x : M, ∃ s ∈ S, ∃ c : M, x = s + p • c := by
  classical
  have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := ℤ_[p]) (M := M)
  let f : (Fin n → ZMod (p ^ 1)) → M := fun r => ∑ i, ((r i).val : ℤ_[p]) • v i
  refine ⟨Finset.univ.image f, fun x => ?_⟩
  have hx : x ∈ Submodule.span ℤ_[p] (Set.range v) := hv ▸ Submodule.mem_top
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).mp hx
  choose c hc using fun i => exists_residue (a i) 1
  have hp1 : ∀ z : ℤ_[p], p ^ 1 • z = p • z := fun z => by rw [pow_one]
  refine ⟨f fun i => PadicInt.toZModPow 1 (a i),
    Finset.mem_image_of_mem f (Finset.mem_univ _), ∑ i, c i • v i, ?_⟩
  change ∑ i, a i • v i =
    ∑ i, ((PadicInt.toZModPow 1 (a i)).val : ℤ_[p]) • v i + p • ∑ i, c i • v i
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [hc i, hp1 (c i), add_smul, smul_assoc]

private theorem padicInt_eq {x y : ℤ_[p]}
    (h : ∀ n : ℕ, ∃ c : ℤ_[p], y = x + p ^ n • c) : x = y := by
  by_contra hne
  have hz : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  obtain ⟨v, hv⟩ : ∃ v, v = (y - x).valuation := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := h (v + 1)
  have he : y - x = (p : ℤ_[p]) ^ (v + 1) * c :=
    sub_eq_iff_eq_add'.mpr (by rw [← Nat.cast_pow, ← nsmul_eq_mul]; exact hc)
  have hle := (PadicInt.mem_span_pow_iff_le_valuation _ hz (v + 1)).mp
    (Ideal.mem_span_singleton.mpr ⟨c, he⟩)
  omega

/-- A free `ℤ_p`-module is separated for the `p`-adic filtration. -/
theorem eq_of_forall_cong {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    [Module.Free ℤ_[p] M] {x y : M} (h : ∀ n : ℕ, ∃ c : M, y = x + p ^ n • c) : x = y := by
  let B := Module.Free.chooseBasis ℤ_[p] M
  refine B.repr.injective (Finsupp.ext fun i => ?_)
  change B.coord i x = B.coord i y
  refine padicInt_eq fun n => ?_
  obtain ⟨c, hc⟩ := h n
  exact ⟨B.coord i c, by rw [hc, map_add, map_nsmul]⟩

/-- The compact subgroup lemma for a lattice, in preparation for the scalar in (11.4)
(`eq:matrix`). -/
theorem exists_root_end {T Γ : Type*} [AddCommGroup T] [Module ℤ_[p] T]
    [Module.Free ℤ_[p] T] [Module.Finite ℤ_[p] T] [Group Γ] [TopologicalSpace Γ]
    [ContinuousMul Γ] [CompactSpace Γ] (ρ : Γ →* Module.End ℤ_[p] T)
    (hclosed : ∀ n : ℕ, IsClosed {γ : Γ | Cong (p ^ n) 1 (ρ γ)}) :
    ∃ b, 2 ≤ b ∧ ∀ m, b ≤ m → ∀ γ, Cong (p ^ (m + 1)) 1 (ρ γ) →
      ∃ δ, Cong (p ^ m) 1 (ρ δ) ∧ ρ δ ^ p = ρ γ :=
  exists_root p ρ (exists_finset_residues (p := p) (Module.End ℤ_[p] T))
    (fun _ _ h => eq_of_forall_cong (p := p) h) hclosed

end Padic

end SectionConjecture.Standard.CompactRoots
