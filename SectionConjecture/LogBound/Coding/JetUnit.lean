import SectionConjecture.LogBound.Coding.SharedTransmission
import SectionConjecture.LogBound.JointPlan.Centres.Simultaneous

/-!
# Keeping the entire common multiplier on the output jets

Pocode 162–176, trrank 185–195 and 220–227. In the two finite
transmissions the factor j^R is a germ. Each displacement has nilpotence
order at most the order of the jet. A finite geometric sum supplies
the inverse of the germ, with a coefficient bound in the ordinary
displacements required by `Conversion.ramp`.
-/

namespace SectionConjecture.LogBound.Coding.JetUnit

noncomputable section

open MvPolynomial Equations.Jet JointPlan.Centres
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ : Type} {d : ℕ} {x y : Ambient.Space ℂ σ d} {B D : ℝ}

/-- Norm bound on one polynomial representative, before projection. -/
def Bound (x : Ambient.Space ℂ σ d) (B : ℝ) : Prop :=
  ∃ p, Ambient.proj ℂ σ d p = x ∧ ‖p‖ ≤ B

theorem Bound.jet (h : Bound x B) (hB : B ≤ D) : JetBound D x := by
  obtain ⟨p, hp, h⟩ := h
  exact ⟨p, hp, fun i _ => (norm_coeff_le i p).trans (h.trans hB)⟩

theorem Bound.mul (h : Bound x B) (h' : Bound y D) : Bound (x * y) (B * D) := by
  obtain ⟨p, rfl, hp⟩ := h
  obtain ⟨q, rfl, hq⟩ := h'
  exact ⟨p * q, map_mul .., norm_mul_le_of_le hp hq⟩

theorem Bound.pow (h : Bound x B) (R : ℕ) : Bound (x ^ R) (B ^ R) := by
  obtain ⟨p, rfl, hp⟩ := h
  exact ⟨p ^ R, map_pow .., (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) hp R)⟩

theorem constant (z : ℂ) : Bound (algebraMap ℂ (Ambient.Space ℂ σ d) z) ‖z‖ := by
  refine ⟨C z, ?_, (norm_C _).le⟩
  simpa only [algebraMap_eq] using (Ambient.proj ℂ σ d).commutes z

theorem displacement (i : σ) : Bound (Ambient.delta ℂ σ d i) 1 :=
  ⟨X i, rfl, (norm_X _).le⟩

theorem series (h : Bound x B) (m : ℕ) :
    Bound (∑ l ∈ Finset.range m, x ^ l) (∑ l ∈ Finset.range m, B ^ l) := by
  obtain ⟨p, rfl, hp⟩ := h
  exact ⟨∑ l ∈ Finset.range m, p ^ l, by simp only [map_sum, map_pow],
    (norm_sum_le ..).trans (Finset.sum_le_sum fun l _ =>
      (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) hp l))⟩

theorem nil (i : σ) : Ambient.delta ℂ σ d i ^ d = 0 := by
  have h := Ideal.pow_mem_pow (Ambient.member ℂ σ d i) d
  rwa [Ambient.nilpotent, Ideal.mem_bot] at h

variable (d) (z : σ → ℂ) (i : σ)

/-- The full coordinate, as a unit at a nonzero centre. -/
def coord (hi : z i ≠ 0) : (Ambient.Space ℂ σ d)ˣ := by
  let a := algebraMap ℂ (Ambient.Space ℂ σ d)
  let t := Ambient.delta ℂ σ d i
  let b := a (z i)⁻¹
  let r := t * a (-(z i)⁻¹)
  refine Units.mkOfMulEqOne (Ambient.coord d z i) (b * ∑ l ∈ Finset.range d, r ^ l) ?_
  have h : Ambient.coord d z i * b = 1 - r := by
    change (t + a (z i)) * a (z i)⁻¹ = 1 - t * a (-(z i)⁻¹)
    rw [add_mul, ← map_mul, mul_inv_cancel₀ hi, map_one, map_neg]
    ring
  have hr : r ^ d = 0 := by rw [show r = t * _ from rfl, mul_pow, nil, zero_mul]
  rw [← mul_assoc, h, mul_neg_geom_sum, hr, sub_zero]

theorem coord_bound (hi : z i ≠ 0) : Bound (coord d z i hi).val (1 + ‖z i‖) := by
  obtain ⟨p, hp, h⟩ := displacement (d := d) i
  obtain ⟨q, hq, h'⟩ := constant (σ := σ) (d := d) (z i)
  exact ⟨p + q, by rw [map_add, hp, hq]; rfl, (norm_add_le ..).trans (add_le_add h h')⟩

/-- Inverse price of one displaced coordinate. -/
def inversePrice (d : ℕ) (x : ℂ) : ℝ :=
  ‖x⁻¹‖ * ∑ l ∈ Finset.range d, ‖x⁻¹‖ ^ l

theorem coord_inverse (hi : z i ≠ 0) :
    Bound (coord d z i hi)⁻¹.val (inversePrice d (z i)) := by
  have h := (displacement (d := d) i).mul (constant (-(z i)⁻¹))
  rw [norm_neg, one_mul] at h
  exact (constant (z i)⁻¹).mul (series h d)

end
end SectionConjecture.LogBound.Coding.JetUnit
