import SectionConjecture.LogBound.PlaneAnchor.FermatAction
import SectionConjecture.LogBound.PlaneAnchor.FermatRank
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The two affine readings of a compact Fermat fibre

A linear involution exchanges the last two homogeneous coordinates
up to powers of a root of minus one. It preserves the compact curve.
Consequently the simultaneous rotation in the first chart acts on
the second by rotating its abscissa alone.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.FermatGraph

open AlgebraicGeometry PSpace
open OAI.NumberTheory.Transcendence Analytic Betti

variable {d : ℕ} [NeZero d] {S : Scheme.{0}} {Z : PSpace.Embedded S (Fin 3)} {s : S.pt ℂ}

private theorem opposite_mul (i : ZMod d) :
    ζ d ^ i.val * ζ d ^ (-i).val = 1 := by
  have h : orderOf (ζ d) = d := (Complex.isPrimitiveRoot_exp d (NeZero.ne d)).eq_orderOf.symm
  rw [← pow_add, ← pow_mod_orderOf, h, ← ZMod.val_add, add_neg_cancel, ZMod.val_zero, pow_zero]

private theorem rotate_pair
    (hZ : ∀ {y : CP (Fin 3)} {v : Fin 3 → ℂ}, Rep y v →
      (y ∈ Z.image s ↔ v 2 ^ d + v 0 ^ d - v 1 ^ d = 0))
    (i : ZMod d) :
    ∃ r : C(Z.π.An s, Z.π.An s), ∀ x v, Rep (Z.incl x) v →
      Rep (Z.incl (r x)) ![ζ d ^ i.val * v 0, v 1, ζ d ^ i.val * v 2] := by
  let t := ζ d ^ i.val
  have ht : t ≠ 0 := left_ne_zero_of_mul (show t * ζ d ^ (-i).val ≠ 0 from
    (opposite_mul i).trans_ne one_ne_zero)
  refine fermat_action hZ (fun v => ![t * v 0, v 1, t * v 2]) ?_ ?_ ?_ ?_
  · apply continuous_pi
    intro k
    fin_cases k <;> simp <;> fun_prop
  · intro a v
    funext k
    fin_cases k <;> simp [mul_left_comm]
  · intro v nv e
    apply nv
    funext k
    have h := congrFun e k
    fin_cases k <;> simpa [ht] using h
  · intro v e
    simpa [mul_pow, t, ζ_pow_pow] using e

private theorem interchange
    (hZ : ∀ {y : CP (Fin 3)} {v : Fin 3 → ℂ}, Rep y v →
      (y ∈ Z.image s ↔ v 2 ^ d + v 0 ^ d - v 1 ^ d = 0))
    (a : ℂ) (ha : a ^ d = -1) :
    ∃ u : C(Z.π.An s, Z.π.An s), u.comp u = ContinuousMap.id _ ∧
      ∀ x v, Rep (Z.incl x) v → Rep (Z.incl (u x)) ![v 0, a * v 2, a⁻¹ * v 1] := by
  have nz : a ≠ 0 := by
    intro e
    rw [e, zero_pow (NeZero.ne d)] at ha
    exact (neg_ne_zero.mpr one_ne_zero) ha.symm
  let f : (Fin 3 → ℂ) → Fin 3 → ℂ := fun v => ![v 0, a * v 2, a⁻¹ * v 1]
  have twice (v) : f (f v) = v := by
    funext k
    fin_cases k <;> simp [f, nz]
  have cont : Continuous f := by
    apply continuous_pi
    intro k
    fin_cases k <;> simp [f] <;> fun_prop
  have scalar (c : ℂ) (v) : f (c • v) = c • f v := by
    funext k
    fin_cases k <;> simp [f, mul_left_comm]
  have ne (v) (hv : v ≠ 0) (h : f v = 0) : False := by
    apply hv
    rw [← twice v, h]
    funext k
    fin_cases k <;> simp [f]
  have eq (v : Fin 3 → ℂ) (h : v 2 ^ d + v 0 ^ d - v 1 ^ d = 0) :
      f v 2 ^ d + f v 0 ^ d - f v 1 ^ d = 0 := by
    change (a⁻¹ * v 1) ^ d + v 0 ^ d - (a * v 2) ^ d = 0
    rw [mul_pow, mul_pow, inv_pow, ha, inv_neg, inv_one]
    linear_combination h
  obtain ⟨u, hu⟩ := fermat_action hZ f cont scalar ne eq
  refine ⟨u, ?_, hu⟩
  apply ContinuousMap.ext
  intro x
  obtain ⟨v, hv⟩ := exists_rep (Z.incl x)
  have h := hu _ _ (hu x v hv)
  rw [twice] at h
  exact Z.injective_incl s (h.unique hv)

/-- Restriction to just the usual affine chart suffices. Obtain the
second injective restriction by exchanging the last two coordinates. -/
theorem compact_rank [FiniteDimensional ℚ (cohom ℚ (Z.π.An s) 1)]
    (hd : 3 ≤ d)
    (hZ : ∀ {y : CP (Fin 3)} {v : Fin 3 → ℂ}, Rep y v →
      (y ∈ Z.image s ↔ v 2 ^ d + v 0 ^ d - v 1 ^ d = 0))
    (j : C(Curve d, Z.π.An s)) (hj : ∀ q, Rep (Z.incl (j q)) ![q.val.2, 1, q.val.1])
    (inj : Function.Injective ((pull ℚ j).H 1)) :
    Module.finrank ℚ (cohom ℚ (Z.π.An s) 1) ≤ (d - 1) * (d - 2) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (Nat.pos_of_ne_zero (NeZero.ne d))
  obtain ⟨u, twice, hu⟩ := interchange hZ a ha
  choose r hr using rotate_pair hZ
  refine projective_rank hd j (u.comp j) r inj ?_ ?_ ?_
  · have left : Function.LeftInverse ((pull ℚ u).H 1) ((pull ℚ u).H 1) := by
      intro v
      have eq := congrArg (fun f => (pull ℚ f).H 1 v) twice
      simpa only [pull_comp, pull_id, Cx.Hom.comp_H, Cx.Hom.id_H,
        AddMonoidHom.id_apply, AddMonoidHom.comp_apply] using eq
    rw [pull_comp, Cx.Hom.comp_H]
    exact inj.comp left.injective
  · intro i
    apply ContinuousMap.ext
    intro q
    apply Z.injective_incl s
    exact (hr i _ _ (hj q)).unique (hj (rot d i.val i.val q))
  · intro i
    apply ContinuousMap.ext
    intro q
    apply Z.injective_incl s
    refine (hr i _ _ (hu _ _ (hj q))).unique ?_
    have ne : ζ d ^ i.val ≠ 0 := left_ne_zero_of_mul ((opposite_mul i).trans_ne one_ne_zero)
    have h := CP.rep_smul (hu _ _ (hj (rot d (-i).val 0 q))) ne
    have same : ![ζ d ^ i.val * q.val.2, a * q.val.1, ζ d ^ i.val * (a⁻¹ * 1)] =
        ζ d ^ i.val • ![ζ d ^ 0 * q.val.2, a * (ζ d ^ (-i).val * q.val.1), a⁻¹ * 1] := by
      funext k
      fin_cases k
      · simp
      · change a * q.val.1 = ζ d ^ i.val * (a * (ζ d ^ (-i).val * q.val.1))
        rw [mul_left_comm, ← mul_assoc (ζ d ^ i.val), opposite_mul i, one_mul]
      · rfl
    change Rep _ ![ζ d ^ i.val * q.val.2, a * q.val.1, ζ d ^ i.val * (a⁻¹ * 1)]
    rw [same]
    exact h

end SectionConjecture.LogBound.PlaneAnchor.FermatGraph
