import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Congruence subgroups of `GL_d(ℤ_p)`

For `n : ℕ` let `Γ_n ⊆ GL_d(ℤ_p)` be the kernel of reduction modulo `p^n`, that is, the
matrices `x` with `x - 1 ∈ p^n M_d(ℤ_p)`. We prove the elementary facts about these groups
used to construct uniform subgroups of closed subgroups of `GL_d(ℤ_p)`:

* `Γ_n` is an open (hence closed) normal subgroup, and `⋂ Γ_n = 1`;
* `[Γ_a, Γ_b] ⊆ Γ_{a+b}`;
* for `n ≥ 2`, if `x = 1 + p^n X` then `x^p = 1 + p^{n+1} X'` with `X' ≡ X mod p`;
* for `n ≥ 2`, the power maps `x ↦ x^k` (`k ≠ 0`) are injective on `Γ_n`.

The matrix `X mod p ∈ M_d(𝔽_p)` is the *class* of `x` at level `n` (`HasClass`).
-/

namespace SectionConjecture.Congruence

open Matrix
open scoped commutatorElement

variable {p : ℕ} [hp : Fact p.Prime] {d : ℕ}

/-- `IsCong n A` says that all entries of `A` are divisible by `p^n`. -/
def IsCong (n : ℕ) (A : Matrix (Fin d) (Fin d) ℤ_[p]) : Prop :=
  ∃ X : Matrix (Fin d) (Fin d) ℤ_[p], A = ((p : ℤ_[p]) ^ n) • X

namespace IsCong

variable {n m : ℕ} {A B : Matrix (Fin d) (Fin d) ℤ_[p]}

theorem zero_left (A : Matrix (Fin d) (Fin d) ℤ_[p]) : IsCong 0 A := ⟨A, by simp⟩

theorem zero (n : ℕ) : IsCong n (0 : Matrix (Fin d) (Fin d) ℤ_[p]) := ⟨0, by simp⟩

theorem add (hA : IsCong n A) (hB : IsCong n B) : IsCong n (A + B) := by
  obtain ⟨X, rfl⟩ := hA
  obtain ⟨Y, rfl⟩ := hB
  exact ⟨X + Y, by rw [smul_add]⟩

theorem neg (hA : IsCong n A) : IsCong n (-A) := by
  obtain ⟨X, rfl⟩ := hA
  exact ⟨-X, by rw [smul_neg]⟩

theorem sub (hA : IsCong n A) (hB : IsCong n B) : IsCong n (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

theorem mul_left (B : Matrix (Fin d) (Fin d) ℤ_[p]) (hA : IsCong n A) : IsCong n (B * A) := by
  obtain ⟨X, rfl⟩ := hA
  exact ⟨B * X, by rw [Matrix.mul_smul]⟩

theorem mul_right (B : Matrix (Fin d) (Fin d) ℤ_[p]) (hA : IsCong n A) : IsCong n (A * B) := by
  obtain ⟨X, rfl⟩ := hA
  exact ⟨X * B, by rw [Matrix.smul_mul]⟩

theorem mul (hA : IsCong n A) (hB : IsCong m B) : IsCong (n + m) (A * B) := by
  obtain ⟨X, rfl⟩ := hA
  obtain ⟨Y, rfl⟩ := hB
  exact ⟨X * Y, by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_add]⟩

theorem smul (c : ℤ_[p]) (hA : IsCong n A) : IsCong n (c • A) := by
  obtain ⟨X, rfl⟩ := hA
  exact ⟨c • X, by rw [smul_comm]⟩

theorem mono (h : m ≤ n) (hA : IsCong n A) : IsCong m A := by
  obtain ⟨X, rfl⟩ := hA
  refine ⟨((p : ℤ_[p]) ^ (n - m)) • X, ?_⟩
  rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h]

theorem p_smul (hA : IsCong n A) : IsCong (n + 1) ((p : ℤ_[p]) • A) := by
  obtain ⟨X, rfl⟩ := hA
  exact ⟨X, by rw [smul_smul, pow_succ, mul_comm]⟩

/-- Cancellation of a power of `p`. -/
theorem of_pow_smul (h : IsCong (n + m) (((p : ℤ_[p]) ^ n) • A)) : IsCong m A := by
  obtain ⟨X, hX⟩ := h
  refine ⟨X, ?_⟩
  rw [pow_add, ← smul_smul] at hX
  have hp0 : ((p : ℤ_[p]) ^ n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  ext i j
  have := congrFun (congrFun hX i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this ⊢
  exact mul_left_cancel₀ hp0 this

theorem iff_dvd : IsCong n A ↔ ∀ i j, (p : ℤ_[p]) ^ n ∣ A i j := by
  constructor
  · rintro ⟨X, rfl⟩ i j
    exact ⟨X i j, by simp⟩
  · intro h
    choose X hX using h
    exact ⟨Matrix.of X, by ext i j; simp [hX i j]⟩

theorem iff_norm : IsCong n A ↔ ∀ i j, ‖A i j‖ ≤ (p : ℝ) ^ (-n : ℤ) := by
  simp only [iff_dvd, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]

theorem eq_zero (h : ∀ n, IsCong n A) : A = 0 := by
  ext i j
  by_contra hne
  have := (iff_dvd.1 (h ((A i j).valuation + 1))) i j
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation _ hne] at this
  omega

/-- Membership in `p M_d(ℤ_p)` is detected by reduction modulo `p`. -/
theorem one_iff_map : IsCong 1 A ↔ A.map PadicInt.toZMod = 0 := by
  rw [iff_dvd]
  constructor
  · intro h
    ext i j
    have := h i j
    rw [pow_one, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod] at this
    simpa using this
  · intro h i j
    have := congrFun (congrFun h i) j
    rw [pow_one, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod]
    simpa using this

end IsCong

section Matrices

variable {n v : ℕ} {X Y : Matrix (Fin d) (Fin d) ℤ_[p]}

theorem isCong_pow_sub_one (hX : IsCong n (X - 1)) (k : ℕ) : IsCong n (X ^ k - 1) := by
  induction k with
  | zero => simpa using IsCong.zero n
  | succ k ih =>
    have : X ^ (k + 1) - 1 = (X ^ k - 1) * X + (X - 1) := by
      rw [pow_succ, sub_mul, one_mul]; abel
    rw [this]
    exact (ih.mul_right X).add hX

/-- The binomial estimate `X^k ≡ 1 + k (X - 1) mod p^{2n}` for `X ≡ 1 mod p^n`. -/
theorem isCong_pow_sub (hX : IsCong n (X - 1)) (k : ℕ) :
    IsCong (n + n) (X ^ k - 1 - (k : ℤ_[p]) • (X - 1)) := by
  induction k with
  | zero => simpa using IsCong.zero (n + n)
  | succ k ih =>
    have : X ^ (k + 1) - 1 - ((k + 1 : ℕ) : ℤ_[p]) • (X - 1) =
        (X ^ k - 1 - (k : ℤ_[p]) • (X - 1)) * X + (k : ℤ_[p]) • ((X - 1) * (X - 1)) := by
      rw [pow_succ]
      push_cast
      simp only [add_smul, one_smul, smul_sub, Matrix.smul_mul, sub_mul, mul_sub, mul_one,
        one_mul]
      abel
    rw [this]
    exact (ih.mul_right X).add ((hX.mul hX).smul _)

/-- `X^k - Y^k ≡ k (X - Y) mod p^{v+n}` for `X ≡ Y ≡ 1 mod p^n` and `X ≡ Y mod p^v`. -/
theorem isCong_pow_sub_pow (hX : IsCong n (X - 1)) (hY : IsCong n (Y - 1))
    (hXY : IsCong v (X - Y)) (k : ℕ) :
    IsCong (v + n) (X ^ k - Y ^ k - (k : ℤ_[p]) • (X - Y)) := by
  induction k with
  | zero => simpa using IsCong.zero (v + n)
  | succ k ih =>
    have : X ^ (k + 1) - Y ^ (k + 1) - ((k + 1 : ℕ) : ℤ_[p]) • (X - Y) =
        (X ^ k - 1) * (X - Y) + (X ^ k - Y ^ k - (k : ℤ_[p]) • (X - Y)) +
          ((X ^ k - Y ^ k - (k : ℤ_[p]) • (X - Y)) + (k : ℤ_[p]) • (X - Y)) * (Y - 1) := by
      rw [pow_succ, pow_succ]
      push_cast
      simp only [add_smul, one_smul, smul_sub, Matrix.smul_mul, sub_mul, mul_sub, mul_one,
        one_mul, add_mul]
      abel
    rw [this]
    refine ((?_ : IsCong (v + n) _).add ih).add ?_
    · rw [add_comm]; exact (isCong_pow_sub_one hX k).mul hXY
    · exact ((ih.mono (Nat.le_add_right v n)).add (hXY.smul _)).mul hY

/-- Injectivity of power maps on `1 + p^n M_d(ℤ_p)` for exponents `p^a u` with `a < n`,
`p ∤ u`. -/
theorem eq_of_pow_eq (hX : IsCong n (X - 1)) (hY : IsCong n (Y - 1)) {a u : ℕ}
    (ha : a < n) (hu : ¬ p ∣ u) (h : X ^ (p ^ a * u) = Y ^ (p ^ a * u)) : X = Y := by
  suffices ∀ v, IsCong v (X - Y) from sub_eq_zero.1 (IsCong.eq_zero this)
  intro v
  induction v with
  | zero => exact IsCong.zero_left _
  | succ v ih =>
    have h1 := isCong_pow_sub_pow hX hY ih (p ^ a * u)
    rw [h, sub_self, zero_sub] at h1
    obtain ⟨E, hE⟩ := ih
    have h2 : IsCong (v + a + (n - a)) (((p : ℤ_[p]) ^ (v + a)) • ((u : ℤ_[p]) • E)) := by
      have : v + a + (n - a) = v + n := by omega
      rw [this]
      convert h1.neg using 1
      rw [neg_neg, hE, smul_smul, smul_smul, pow_add]
      push_cast
      ring_nf
    have h3 := ((IsCong.of_pow_smul h2).mono (by omega : 1 ≤ n - a))
    rw [IsCong.one_iff_map] at h3
    have h4 : E.map PadicInt.toZMod = 0 := by
      ext i j
      have := congrFun (congrFun h3 i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_natCast,
        Matrix.zero_apply, mul_eq_zero] at this ⊢
      refine this.resolve_left ?_
      rwa [ZMod.natCast_eq_zero_iff]
    obtain ⟨F, hF⟩ := IsCong.one_iff_map.2 h4
    exact ⟨F, by rw [hE, hF, pow_one, smul_smul, ← pow_succ]⟩

end Matrices

variable (p d) in
/-- The congruence subgroup `Γ_n = ker (GL_d(ℤ_p) → GL_d(ℤ/p^n))`. -/
def congruenceSubgroup (n : ℕ) : Subgroup (Matrix (Fin d) (Fin d) ℤ_[p])ˣ where
  carrier := {x | IsCong n (x.val - 1)}
  one_mem' := by simpa using IsCong.zero n
  mul_mem' {x y} hx hy := by
    have : (x * y).val - 1 = (x.val - 1) * (y.val - 1) + (x.val - 1) + (y.val - 1) := by
      rw [Units.val_mul]; simp only [sub_mul, mul_sub, mul_one, one_mul]; abel
    change IsCong n _ at hx hy ⊢
    rw [this]
    exact ((hx.mul_right _).add hx).add hy
  inv_mem' {x} hx := by
    have : (x⁻¹).val - 1 = -((x⁻¹).val * (x.val - 1)) := by
      rw [mul_sub, Units.inv_mul, mul_one]; abel
    change IsCong n _ at hx ⊢
    rw [this]
    exact (hx.mul_left _).neg

theorem mem_congruenceSubgroup {n : ℕ} {x : (Matrix (Fin d) (Fin d) ℤ_[p])ˣ} :
    x ∈ congruenceSubgroup p d n ↔ IsCong n (x.val - 1) := Iff.rfl

theorem congruenceSubgroup_antitone {m n : ℕ} (h : m ≤ n) :
    congruenceSubgroup p d n ≤ congruenceSubgroup p d m :=
  fun _ hx => IsCong.mono h hx

instance congruenceSubgroup_normal (n : ℕ) : (congruenceSubgroup p d n).Normal where
  conj_mem x hx g := by
    rw [mem_congruenceSubgroup] at hx ⊢
    have : (g * x * g⁻¹).val - 1 = g.val * (x.val - 1) * (g⁻¹).val := by
      simp only [Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
    rw [this]
    exact (hx.mul_left _).mul_right _

theorem commutator_mem_congruenceSubgroup {a b : ℕ} {x y : (Matrix (Fin d) (Fin d) ℤ_[p])ˣ}
    (hx : x ∈ congruenceSubgroup p d a) (hy : y ∈ congruenceSubgroup p d b) :
    ⁅x, y⁆ ∈ congruenceSubgroup p d (a + b) := by
  rw [mem_congruenceSubgroup] at hx hy ⊢
  have h1 : (x.val * y.val - y.val * x.val) * ((x⁻¹).val * (y⁻¹).val) =
      x.val * y.val * (x⁻¹).val * (y⁻¹).val - 1 := by
    rw [sub_mul, ← mul_assoc, ← mul_assoc, mul_assoc (y.val), Units.mul_inv, mul_one,
      Units.mul_inv]
  have h2 : x.val * y.val - y.val * x.val =
      (x.val - 1) * (y.val - 1) - (y.val - 1) * (x.val - 1) := by
    simp only [sub_mul, mul_sub, mul_one, one_mul]; abel
  rw [commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul, ← h1, h2]
  refine (IsCong.sub (hx.mul hy) ?_).mul_right _
  rw [add_comm]
  exact hy.mul hx

theorem eq_one_of_forall_mem {x : (Matrix (Fin d) (Fin d) ℤ_[p])ˣ}
    (h : ∀ n, x ∈ congruenceSubgroup p d n) : x = 1 :=
  Units.ext (sub_eq_zero.1 (IsCong.eq_zero h))

/-- For `n ≥ 2` the power maps `x ↦ x^k` with `k ≠ 0` are injective on `Γ_n`. -/
theorem pow_injective_congruenceSubgroup {n k : ℕ} (hn : 2 ≤ n) (hk : k ≠ 0)
    {x y : (Matrix (Fin d) (Fin d) ℤ_[p])ˣ}
    (hx : x ∈ congruenceSubgroup p d n) (hy : y ∈ congruenceSubgroup p d n)
    (h : x ^ k = y ^ k) : x = y := by
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk p hp.out.ne_one
  induction a generalizing x y with
  | zero =>
    refine Units.ext (eq_of_pow_eq (a := 0) hx hy (by omega) hu ?_)
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, h]
  | succ a ih =>
    have hxa := (congruenceSubgroup p d n).pow_mem hx (p ^ a * u)
    have hya := (congruenceSubgroup p d n).pow_mem hy (p ^ a * u)
    have h' : x ^ (p ^ a * u) = y ^ (p ^ a * u) := by
      refine Units.ext (eq_of_pow_eq (a := 1) hxa hya (by omega) hp.out.not_dvd_one ?_)
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul,
        pow_one, mul_one]
      convert congrArg Units.val h using 3 <;> ring
    exact ih hx hy (Nat.ne_of_gt (Nat.mul_pos (pow_pos hp.out.pos _)
      (Nat.pos_of_ne_zero (by rintro rfl; exact hu (dvd_zero p))))) h'

/-- `HasClass n x Y`: `x = 1 + p^n X` with `X ≡ Y mod p`; `Y` is the class of `x` at level
`n`. -/
def HasClass (n : ℕ) (x : (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (Y : Matrix (Fin d) (Fin d) (ZMod p)) : Prop :=
  ∃ X : Matrix (Fin d) (Fin d) ℤ_[p], x.val = 1 + ((p : ℤ_[p]) ^ n) • X ∧
    X.map PadicInt.toZMod = Y

namespace HasClass

variable {n : ℕ} {x z : (Matrix (Fin d) (Fin d) ℤ_[p])ˣ} {Y : Matrix (Fin d) (Fin d) (ZMod p)}

theorem mem (h : HasClass n x Y) : x ∈ congruenceSubgroup p d n := by
  obtain ⟨X, hX, -⟩ := h
  exact ⟨X, by rw [hX, add_sub_cancel_left]⟩

theorem exists_of_mem (h : x ∈ congruenceSubgroup p d n) : ∃ Y, HasClass n x Y := by
  obtain ⟨X, hX⟩ := h
  exact ⟨_, X, by rw [← hX, add_sub_cancel], rfl⟩

theorem pow_p (hn : 2 ≤ n) (h : HasClass n x Y) : HasClass (n + 1) (x ^ p) Y := by
  obtain ⟨X, hX, rfl⟩ := h
  have hx : IsCong n (x.val - 1) := ⟨X, by rw [hX, add_sub_cancel_left]⟩
  obtain ⟨W, hW⟩ := (isCong_pow_sub hx p).mono (by omega : n + 2 ≤ n + n)
  refine ⟨X + (p : ℤ_[p]) • W, ?_, ?_⟩
  · have e : (x ^ p).val = 1 + (p : ℤ_[p]) • (x.val - 1) + ((p : ℤ_[p]) ^ (n + 2)) • W := by
      rw [← hW, Units.val_pow_eq_pow_val]; abel
    rw [e, hX, add_sub_cancel_left, smul_add, smul_smul, smul_smul, add_assoc,
      show (p : ℤ_[p]) * p ^ n = p ^ (n + 1) by ring,
      show (p : ℤ_[p]) ^ (n + 1) * p = p ^ (n + 2) by ring]
  · ext i j
    simp

theorem pow_pow (hn : 2 ≤ n) (h : HasClass n x Y) (k : ℕ) :
    HasClass (n + k) (x ^ (p ^ k)) Y := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ, pow_mul, ← add_assoc]
    exact ih.pow_p (by omega)

theorem inv_mul_mem (hx : HasClass n x Y) (hz : HasClass n z Y) :
    x⁻¹ * z ∈ congruenceSubgroup p d (n + 1) := by
  obtain ⟨X, hX, hXY⟩ := hx
  obtain ⟨Z, hZ, rfl⟩ := hz
  have h0 : (Z - X).map PadicInt.toZMod = 0 := by
    ext i j
    have := congrFun (congrFun hXY i) j
    simp only [Matrix.map_apply] at this
    simp [this]
  obtain ⟨V, hV⟩ := IsCong.one_iff_map.2 h0
  have h1 : (x⁻¹ * z).val - 1 = (x⁻¹).val * (z.val - x.val) := by
    rw [mul_sub, Units.inv_mul, Units.val_mul]
  rw [mem_congruenceSubgroup, h1]
  refine IsCong.mul_left _ ⟨V, ?_⟩
  rw [hZ, hX, add_sub_add_left_eq_sub, ← smul_sub, hV, smul_smul, ← pow_add]

end HasClass

theorem isOpen_congruenceSubgroup (n : ℕ) :
    IsOpen (congruenceSubgroup p d n : Set (Matrix (Fin d) (Fin d) ℤ_[p])ˣ) := by
  have : (congruenceSubgroup p d n : Set (Matrix (Fin d) (Fin d) ℤ_[p])ˣ) =
      ⋂ i, ⋂ j, (fun x : (Matrix (Fin d) (Fin d) ℤ_[p])ˣ => (x.val - 1) i j) ⁻¹'
        Metric.closedBall 0 ((p : ℝ) ^ (-n : ℤ)) := by
    ext x
    simp [mem_congruenceSubgroup, IsCong.iff_norm]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  refine (IsUltrametricDist.isOpen_closedBall _ ?_).preimage ?_
  · exact (zpow_pos (Nat.cast_pos.2 hp.out.pos) _).ne'
  · exact (Units.continuous_val.sub continuous_const).matrix_elem i j

theorem isClosed_congruenceSubgroup (n : ℕ) :
    IsClosed (congruenceSubgroup p d n : Set (Matrix (Fin d) (Fin d) ℤ_[p])ˣ) :=
  Subgroup.isClosed_of_isOpen _ (isOpen_congruenceSubgroup n)

theorem totallyDisconnectedSpace_units :
    TotallyDisconnectedSpace (Matrix (Fin d) (Fin d) ℤ_[p])ˣ := by
  have : TotallyDisconnectedSpace (Matrix (Fin d) (Fin d) ℤ_[p]) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin d → Fin d → ℤ_[p]))
  rw [totallyDisconnectedSpace_iff]
  exact isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

end SectionConjecture.Congruence
