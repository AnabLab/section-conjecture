import OAI.NumberTheory.Transcendence.Deep.Artin.IntegralProof
import OAI.NumberTheory.Transcendence.Geo.Betti.CoeffH
import OAI.NumberTheory.Transcendence.Geo.Betti.Path
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Dyadic cohomology readings

Integral lifts and a finite dual family of loops detect degree-one cohomology modulo
powers of two, as required in C2.16 of the plan on issue #2721 (issue #3390).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open Module OAI.NumberTheory.Transcendence Betti

variable {Y : Type} [TopologicalSpace Y]

/-- Integral degree-one classes are determined by their rationalizations. -/
private theorem rationalize_one_injective : Function.Injective (extendH ℤ ℚ Y 1) := by
  intro u v huv
  apply loopValue_ext
  intro x p
  apply Int.cast_injective (α := ℚ)
  simpa [extendH_apply] using congrArg (loopValue p) huv

/-- The integral representatives expand every integral class with its loop readings. -/
private theorem integral_expansion
    {ι : Type} [Fintype ι] [DecidableEq ι] {x : Y} (p : ι → Path x x)
    (b : Basis ι ℚ (cohom ℚ Y 1)) (d : ι → cohom ℤ Y 1)
    (lift : ∀ j, (post Y (Int.castRingHom ℚ).toAddMonoidHom).H 1 (d j) = b j)
    (dual : ∀ i j, loopValue (p i) (d j) = if j = i then 1 else 0)
    (w : cohom ℤ Y 1) : w = ∑ i, loopValue (p i) w • d i := by
  have hb (i j : ι) : loopValue (p i) (b j) = if j = i then (1 : ℚ) else 0 := by
    rw [← lift j, loopValue_post, dual]
    split_ifs <;> rfl
  have coord (i : ι) : b.repr (extendH ℤ ℚ Y 1 w) i = ((loopValue (p i) w : ℤ) : ℚ) := by
    have he := congrArg (loopValue (p i)) (b.sum_repr (extendH ℤ ℚ Y 1 w))
    simp only [map_sum, loopValue_smul, hb] at he
    simpa [extendH_apply] using he
  apply rationalize_one_injective
  rw [map_sum]
  calc
    extendH ℤ ℚ Y 1 w = ∑ i, b.repr (extendH ℤ ℚ Y 1 w) i • b i :=
      (b.sum_repr _).symm
    _ = ∑ i, extendH ℤ ℚ Y 1 (loopValue (p i) w • d i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [coord i, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
      congr 1
      exact (lift i).symm

/-- If rationalization is injective in degree two, every degree-one
class modulo a power of two lifts to an integral class. -/
theorem dyadic_lift (hY : Function.Injective (extendH ℤ ℚ Y 2)) (n : ℕ) :
    Function.Surjective (extendH ℤ (ZMod (2 ^ n)) Y 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let s := SS.shortExact_post (sing Y) (BettiBockstein.incl_inj 2 n)
    (BettiBockstein.red_exact 2 n) (BettiBockstein.red_surj 2 n)
  intro u
  let z : cohom ℤ Y 2 := s.δ (i := 1) (j := 2) rfl u
  have hk : (post Y (BettiBockstein.incl 2 n)).H 2 z = 0 :=
    ((s.exact_left (i := 1) (j := 2) rfl) z).mpr ⟨u, rfl⟩
  change (post Y (DistribSMul.toAddMonoidHom ℤ ((2 ^ n : ℕ) : ℤ))).H 2 z = 0 at hk
  rw [post_smul, Cx.smulMap_H_apply] at hk
  have hk' : (2 ^ n : ℕ) • z = 0 := by
    exact (@Nat.cast_smul_eq_nsmul ℤ (cohom ℤ Y 2) _ _
      (Cx.moduleH (R := ℤ)) _ z).symm.trans hk
  have hq : (2 : ℚ) ^ n • extendH ℤ ℚ Y 2 z = 0 := by
    simpa only [map_nsmul, map_zero, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow,
      Nat.cast_ofNat] using congrArg (extendH ℤ ℚ Y 2) hk'
  have hz : z = 0 := by
    apply hY
    rw [map_zero]
    exact (smul_eq_zero.mp hq).resolve_left (pow_ne_zero _ (by norm_num))
  exact ((s.exact_right (i := 1) (j := 2) rfl) u).mp hz

/-- Loops dual to integral representatives of a rational basis
detect all degree-one classes modulo every power of two. -/
theorem dyadic_loop_ext (hY : Function.Injective (extendH ℤ ℚ Y 2))
    {ι : Type} [Fintype ι] [DecidableEq ι] {x : Y} (p : ι → Path x x)
    (b : Basis ι ℚ (cohom ℚ Y 1)) (d : ι → cohom ℤ Y 1)
    (lift : ∀ j, (post Y (Int.castRingHom ℚ).toAddMonoidHom).H 1 (d j) = b j)
    (dual : ∀ i j, loopValue (p i) (d j) = if j = i then 1 else 0)
    {n : ℕ} {u v : cohom (ZMod (2 ^ n)) Y 1}
    (h : ∀ i, loopValue (p i) u = loopValue (p i) v) : u = v := by
  have expand (a : cohom (ZMod (2 ^ n)) Y 1) :
      a = ∑ i, loopValue (p i) a • extendH ℤ (ZMod (2 ^ n)) Y 1 (d i) := by
    obtain ⟨w, rfl⟩ := dyadic_lift hY n a
    conv_lhs => rw [integral_expansion p b d lift dual w]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [map_zsmul, extendH_apply, loopValue_post]
    exact (Int.cast_smul_eq_zsmul (ZMod (2 ^ n)) _ _).symm
  calc
    u = ∑ i, loopValue (p i) u • extendH ℤ (ZMod (2 ^ n)) Y 1 (d i) := expand u
    _ = ∑ i, loopValue (p i) v • extendH ℤ (ZMod (2 ^ n)) Y 1 (d i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [h i]
    _ = v := (expand v).symm

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
