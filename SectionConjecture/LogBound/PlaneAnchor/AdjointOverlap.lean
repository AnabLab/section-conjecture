import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  (D : R →+ M) (mul : ∀ z w, D (z * w) = z • D w + w • D z)
  {x y t p q : R} {ω η : M} (xt : x * t = 1) (dx : D x = p • ω) (dy : D y = q • ω)

include mul xt dx dy

/-- Transition of the regular generators and of all low adjoints.
Here n is the degree of the plane curve minus three. -/
theorem adjoint_transition {n : ℕ} {r p' q' : R} (ty : t * y = r)
    (dt : D t = p' • η) (dr : D r = q' • η) (cop : IsCoprime p q)
    (hp : p' = t ^ (n + 2) * p) (hq : r * p' - t * q' = t ^ (n + 2) * q) :
    ω = -(t ^ n • η) ∧ ∀ a b : ℕ, a + b ≤ n →
      (x ^ a * y ^ b) • ω = (-(t ^ (n - (a + b)) * r ^ b)) • η := by
  have d1 : D 1 = 0 := by simpa using mul 1 1
  have e1 := mul x t
  rw [xt, d1, dt, dx, hp] at e1
  have e2 := mul t y
  rw [ty, dr, dt, dy] at e2
  have h1 : (t * p) • (ω + t ^ n • η) = 0 := by
    calc (t * p) • (ω + t ^ n • η) = ((x * t) * (t ^ (n + 1) * p)) • η + t • p • ω := by
          rw [xt]; module
      _ = x • (t ^ (n + 2) * p) • η + t • p • ω := by module
      _ = 0 := e1.symm
  have hpζ : p • (ω + t ^ n • η) = 0 := by
    calc p • (ω + t ^ n • η) = x • (t * p) • (ω + t ^ n • η) := by
          rw [smul_smul, ← mul_assoc, xt, one_mul]
      _ = 0 := by rw [h1, smul_zero]
  have h2 : (t ^ 2 * q) • (ω + t ^ n • η) = 0 := by
    calc (t ^ 2 * q) • (ω + t ^ n • η) =
          t • (t • q • ω + y • p' • η) - ((t * y) * p' - t ^ (n + 2) * q) • η := by module
      _ = t • (q' • η) - (r * p' - t ^ (n + 2) * q) • η := by rw [← e2, ty]
      _ = (t * q' - (r * p' - t ^ (n + 2) * q)) • η := by module
      _ = 0 := by rw [← hq, sub_sub_cancel, sub_self, zero_smul]
  have hqζ : q • (ω + t ^ n • η) = 0 := by
    calc q • (ω + t ^ n • η) = (x * t) • (x * t) • q • (ω + t ^ n • η) := by
          rw [xt, one_smul, one_smul]
      _ = x ^ 2 • (t ^ 2 * q) • (ω + t ^ n • η) := by module
      _ = 0 := by rw [h2, smul_zero]
  obtain ⟨u, v, huv⟩ := cop
  have hζ : ω + t ^ n • η = 0 := by
    calc ω + t ^ n • η = (u * p + v * q) • (ω + t ^ n • η) := by rw [huv, one_smul]
      _ = u • p • (ω + t ^ n • η) + v • q • (ω + t ^ n • η) := by module
      _ = 0 := by rw [hpζ, hqζ, smul_zero, smul_zero, add_zero]
  have hω : ω = -(t ^ n • η) := eq_neg_of_add_eq_zero_left hζ
  refine ⟨hω, fun a b hab => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left, hω, ← ty]
  calc (x ^ a * y ^ b) • -(t ^ (a + b + k) • η) =
        (-((x * t) ^ a * (t ^ k * (t * y) ^ b))) • η := by module
    _ = (-(t ^ k * (t * y) ^ b)) • η := by rw [xt, one_pow, one_mul]

/-- The two high adjoints differ by the prescribed primitive. The split
hypothesis is the homogeneous coefficient identity evaluated in the
overlap, with L evaluated at (x,y,1) and R' at (1,r,t). -/
theorem adjoint_primitive {a j n : ℕ} (ha : 0 < a) (hj : 0 < j)
    (transition : ω = -(t ^ n • η)) {L R' : R}
    (split : y ^ (j - 1) * ((a : R) * y * p - (j : R) * x * q) =
      x ^ (a + 1) * L + x ^ (n + a + 1) * R') :
    (-L) • ω - (-R') • η = D (t ^ a * y ^ j) := by
  have d1 : D 1 = 0 := by simpa using mul 1 1
  have e1 := mul x t
  rw [xt, d1, dx] at e1
  have hDt : D t = (-(t ^ 2 * p)) • ω := by
    calc D t = (x * t) • D t := by rw [xt, one_smul]
      _ = t • (x • D t + t • p • ω) + (-(t ^ 2 * p)) • ω := by module
      _ = (-(t ^ 2 * p)) • ω := by rw [← e1, smul_zero, zero_add]
  have hη : η = (-(x ^ n)) • ω := by
    calc η = ((x * t) ^ n) • η := by rw [xt, one_pow, one_smul]
      _ = (-(x ^ n)) • (-(t ^ n • η)) := by module
      _ = (-(x ^ n)) • ω := by rw [← transition]
  have hpow : ∀ (z : R) (m : ℕ), D (z ^ (m + 1)) = (((m : R) + 1) * z ^ m) • D z := by
    intro z m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ z (m + 1), mul, ih, Nat.cast_succ]
      module
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.cast_succ, Nat.cast_succ] at split
  have hxa : x ^ (a + 1 + 1) * t ^ (a + 1 + 1) = 1 := by rw [← mul_pow, xt, one_pow]
  have key : -(L + x ^ n * R') = t ^ (a + 1) * (((j : R) + 1) * y ^ j * q) +
      y ^ (j + 1) * (((a : R) + 1) * t ^ a * (-(t ^ 2 * p))) := by
    calc -(L + x ^ n * R') = -((x ^ (a + 1 + 1) * t ^ (a + 1 + 1)) * (L + x ^ n * R')) := by
          rw [hxa, one_mul]
      _ = -(t ^ (a + 1 + 1) * (x ^ (a + 1 + 1) * L + x ^ (n + (a + 1) + 1) * R')) := by ring
      _ = -(t ^ (a + 1 + 1) * (y ^ j * (((a : R) + 1) * y * p - ((j : R) + 1) * x * q))) := by
          rw [split]
      _ = (x * t) * (t ^ (a + 1) * (((j : R) + 1) * y ^ j * q)) +
          y ^ (j + 1) * (((a : R) + 1) * t ^ a * (-(t ^ 2 * p))) := by ring
      _ = _ := by rw [xt, one_mul]
  rw [mul, hpow, hpow, dy, hDt, hη]
  calc (-L) • ω - (-R') • (-(x ^ n)) • ω = (-(L + x ^ n * R')) • ω := by module
    _ = _ := by rw [key]; module

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
