import SectionConjecture.LogBound.PathLifts.Cut
import SectionConjecture.LogBound.PeriodFlags.PathBlock

/-!
# Cutting both marked ends of a transported division fibre

For #2720, choose the carried marking once at the long level.
Multiplication on points gives the same origin and cycle tests at
every shorter level, including the level with no retained bits.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open Marking PathCoordinates
open scoped Matrix

variable {V : Type} [AddCommGroup V] {x : V} {h n M N : ℕ}

private lemma point_cut_map (a : Mark h n x) (e : n = M * N) (hm : M ≠ 0) (hn : N ≠ 0)
    (σ : ZMod n →+* ZMod N) (z : Records h n) :
    (PathLifts.cut a e hm hn).point (fun i => σ (z i)) = M • a.point z := by
  have eq : (fun i => σ (z i)) = reduce N (reps z) := by
    funext i
    have hz := congrFun (reduce_reps z) i
    change (reps z i : ZMod n) = z i at hz
    exact (congrArg σ hz.symm).trans (map_intCast σ (reps z i))
  rw [eq, PathLifts.point, reduce_reps]

/-- Restriction commutes with the signed first row and the cycle rows. -/
theorem PathPoints.cut_map {a c : Mark h n x}
    {T : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) (ZMod n)}
    (p : PathPoints a c T) (e : n = M * N) (hm : M ≠ 0) (hn : N ≠ 0)
    (σ : ZMod n →+* ZMod N) :
    PathPoints (PathLifts.cut a e hm hn) (PathLifts.cut c e hm hn) (T.map σ) := by
  have transport (z w : Records h n) (hw : a.point z = c.point w) :
      (PathLifts.cut a e hm hn).point (fun j => σ (z j)) =
        (PathLifts.cut c e hm hn).point (fun j => σ (w j)) := by
    rw [point_cut_map a e hm hn σ z, point_cut_map c e hm hn σ w, hw]
  constructor
  · have zero : (fun j => σ ((0 : Records h n) j)) = 0 := funext fun _ => map_zero σ
    simpa only [Matrix.map_apply, map_neg, zero] using transport _ _ p.origin
  · intro i
    have single : (fun j => σ ((Pi.single i 1 : Records h n) j)) = Pi.single i 1 := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    simpa only [Matrix.map_apply, map_sub, single] using transport _ _ (p.basis i)

/-- Use the very cuts of the two long marks used in `Sources.chart`,
with the same integral arithmetic transport on each band. -/
theorem PathPoints.cut {b l : ℕ} {a c : Mark h (2 ^ b) x}
    {T : GL (Unit ⊕ Fin h) ℤ_[2]}
    (p : PathPoints a c (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow b) T).val)
    (hl : l ≤ b) :
    let e : 2 ^ b = 2 ^ (b - l) * 2 ^ l := by rw [← pow_add, Nat.sub_add_cancel hl]
    PathPoints (PathLifts.cut a e (by positivity) (by positivity))
      (PathLifts.cut c e (by positivity) (by positivity))
      (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow l) T).val := by
  intro e
  let σ := ZMod.castHom (pow_dvd_pow 2 hl) (ZMod (2 ^ l))
  have eq : (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow b) T).val.map σ =
      (Matrix.GeneralLinearGroup.map (PadicInt.toZModPow l) T).val := by
    apply Matrix.ext
    intro i j
    exact PadicInt.cast_toZModPow l b hl (T.val i j)
  rw [← eq]
  exact p.cut_map e (by positivity) (by positivity) σ

end SectionConjecture.LogBound.PeriodFlags
