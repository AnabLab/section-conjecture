import SectionConjecture.LogBound.GeneratingLine.LineHoles
import Mathlib.Algebra.MvPolynomial.Funext

/-! The horizontal family over the ground field, with the two vertical
coordinates fixed to zero before division by the cusp factors. -/

set_option autoImplicit false

noncomputable section
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {E : Type} [Field E] [Algebra E ℂ] {ι : Type} [Fintype ι]

variable {c v : ι → E}

namespace Formula

local notation "σ" => (algebraMap E ℂ)
local notation "A" => MvPolynomial ι E
local notation "base" => (MvPolynomial.C : E →+* A)

open scoped Classical in
def onFace {R : Type} [Zero R] (l r : ι) (b : ι → R) : ι → R :=
  fun i => if i = l ∨ i = r then 0 else b i

omit [Fintype ι] in
theorem onFace_eq {R : Type} [Zero R] {l r : ι} {b : ι → R} (hl : b l = 0) (hr : b r = 0) :
    onFace l r b = b := by
  funext i
  rw [onFace]
  split
  · rename_i h
    rcases h with rfl | rfl <;> simp_all
  · rfl

def familyNum (P : Formula c v) (l r i : ι) : A[X] :=
  let z := onFace l r (MvPolynomial.X (R := E)) i
  (C z + X * C (base (v i))) * P.D.map base +
    X^2 * ((P.A i).map base + P.B.map base * C z)

def family (P : Formula c v) (l r : ι) (g : MvPolynomial ι E) : A[X] :=
  ∑ d ∈ g.support, C (base (g.coeff d)) *
    (P.D.map base) ^ (g.totalDegree - d.sum (fun _ e => e)) *
    ∏ i, P.familyNum l r i ^ d i

omit [Fintype ι] in
theorem map_aeval_C (p : E[X]) (b : ι → ℂ) :
    (p.map base).map (MvPolynomial.aeval (R := E) b).toRingHom = p.map σ := by
  rw [map_map]
  exact congrArg (fun f => p.map f) (RingHom.ext fun _ => MvPolynomial.aeval_C _ _)

omit [Fintype ι] in
theorem familyNum_map (P : Formula c v) (l r i : ι) (b : ι → ℂ) :
    (P.familyNum l r i).map (MvPolynomial.aeval (R := E) b).toRingHom =
      P.num (onFace l r b) i := by
  have he : (MvPolynomial.aeval (R := E) b) (onFace l r MvPolynomial.X i) =
      onFace l r b i := by
    simp only [onFace]
    split <;> simp
  simp only [familyNum, num, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_pow, map_aeval_C]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_C, he]

theorem family_map (P : Formula c v) (l r : ι) (g : MvPolynomial ι E) (b : ι → ℂ) :
    (P.family l r g).map (MvPolynomial.aeval (R := E) b).toRingHom =
      P.cleared (MvPolynomial.map σ g) (onFace l r b) := by
  have hd : (MvPolynomial.map σ g).totalDegree = g.totalDegree := by
    simp only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective _ (σ).injective]
  simp only [family, cleared, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_prod, Polynomial.map_C, map_aeval_C, familyNum_map,
    MvPolynomial.support_map_of_injective _ (σ).injective, hd, MvPolynomial.coeff_map]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_C]

/-- Divide before moving the horizontal input. -/
def residual (P : Formula c v) (l r : ι) (g : MvPolynomial ι E) : A[X] :=
  P.family l r g /ₘ X ^ 2

omit [Fintype ι] in
theorem vanish_ground {p : MvPolynomial ι E}
    (h : ∀ b : ι → ℂ, MvPolynomial.aeval b p = 0) : p = 0 := by
  apply MvPolynomial.map_injective _ (σ).injective
  apply MvPolynomial.funext
  intro b
  rw [_root_.map_zero, _root_.map_zero, MvPolynomial.eval_map]
  exact h b

omit [Fintype ι] in
theorem ground_ext (p q : A[X])
    (h : ∀ b : ι → ℂ, p.map (MvPolynomial.aeval (R := E) b).toRingHom =
      q.map (MvPolynomial.aeval (R := E) b).toRingHom) : p = q := by
  ext n : 1
  apply sub_eq_zero.mp
  apply vanish_ground
  intro b
  rw [_root_.map_sub, sub_eq_zero]
  simpa only [coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using congrArg (fun p : ℂ[X] => p.coeff n) (h b)

theorem family_eq (P : Formula c v) (l r : ι) (g : MvPolynomial ι E)
    (face : ∃ h, g = MvPolynomial.X l * MvPolynomial.X r * h) :
    P.family l r g = X ^ 2 * P.residual l r g := by
  obtain ⟨h, hg⟩ := face
  apply ground_ext
  intro b
  let z := onFace l r b
  have hd (i : ι) (hi : z i = 0) : X ∣ P.num z i := by
    rw [X_dvd_iff]
    simp [num, hi]
  have dvd : X ^ 2 ∣ P.cleared (MvPolynomial.map σ g) z := by
    rw [hg, _root_.map_mul, _root_.map_mul, MvPolynomial.map_X, MvPolynomial.map_X,
      mul_assoc, P.cleared_X_mul, P.cleared_X_mul, ← mul_assoc, sq]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (hd l (by simp [z, onFace]))
      (hd r (by simp [z, onFace]))) _
  rw [residual, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    map_divByMonic _ (monic_X_pow 2), Polynomial.map_pow, Polynomial.map_X, P.family_map]
  obtain ⟨q, hq⟩ := dvd
  unfold z at hq
  rw [hq, mul_divByMonic_cancel_left _ (monic_X_pow 2)]

omit [Fintype ι] in
/-- The complex points detect the degree bound over the ground field. -/
theorem degree_bound (p : A[X]) (d : ℕ)
    (h : ∀ b : ι → ℂ, (p.map (MvPolynomial.aeval (R := E) b).toRingHom).natDegree ≤ d) :
    p.natDegree ≤ d := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => vanish_ground fun b => ?_
  have hc := natDegree_le_iff_coeff_eq_zero.mp (h b) n hn
  rw [coeff_map] at hc
  exact hc

/-- Constant degree of the full pullback ensures that normalizing the
remaining quotient will not remove the reference point. -/
theorem residual_at (P : Formula c v) (l r : ι) (g : MvPolynomial ι E)
    (face : ∃ h, g = MvPolynomial.X l * MvPolynomial.X r * h)
    (x : ι → ℂ) (xl : x l = 0) (xr : x r = 0) {Q : ℂ[X]}
    (hQ : P.cleared (MvPolynomial.map σ g) x = X ^ 2 * Q)
    (hd : ∀ b, (P.cleared (MvPolynomial.map σ g) b).natDegree = Q.natDegree + 2)
    (hne : Q ≠ 0) :
    (P.residual l r g).map (MvPolynomial.aeval (R := E) x).toRingHom = Q ∧
      (P.residual l r g).natDegree = Q.natDegree := by
  have he : (P.residual l r g).map (MvPolynomial.aeval (R := E) x).toRingHom = Q := by
    rw [residual, map_divByMonic _ (monic_X_pow 2), Polynomial.map_pow, Polynomial.map_X,
      P.family_map, onFace_eq xl xr, hQ, mul_divByMonic_cancel_left _ (monic_X_pow 2)]
  refine ⟨he, le_antisymm ?_ (he ▸ natDegree_map_le)⟩
  have h : (P.family l r g).natDegree ≤ Q.natDegree + 2 :=
    degree_bound _ _ (fun b => by rw [P.family_map, hd])
  have hr : P.residual l r g ≠ 0 := by
    intro hz
    rw [hz, Polynomial.map_zero] at he
    exact hne he.symm
  rw [P.family_eq l r g face, natDegree_mul (pow_ne_zero 2 X_ne_zero) hr,
    natDegree_X_pow] at h
  omega

end Formula

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
