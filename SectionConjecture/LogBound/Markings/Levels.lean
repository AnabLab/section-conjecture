import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Action.Defs

/-!
# Compatible torsion bases in Proposition 12.1

Use a single basis of the full n-torsion at every lower level. When
n = M D the map from D-coordinates is multiplication by M on any
integral lifts, independently of their choice.
-/

namespace SectionConjecture.LogBound.Marking

noncomputable section

variable {h n M D : ℕ}

/-- Record space at level n in rank h. -/
abbrev Records (h n : ℕ) := Fin h → ZMod n

theorem killed (z : Records h n) : n • z = 0 := by
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]

/-- Integer coordinates reduced at the full level. -/
def reduce (n : ℕ) (z : Fin h → ℤ) : Records h n := fun i => z i

/-- Integer lifts for recording an offset. -/
def reps (z : Records h D) (i : Fin h) : ℤ := (z i).cast

theorem reduce_reps (z : Records h D) : reduce D (reps z) = z :=
  funext fun i => ZMod.intCast_zmod_cast (z i)

private def step (e : n = M * D) : ZMod D →+ ZMod n :=
  ZMod.lift D ⟨(AddMonoidHom.mulLeft (M : ZMod n)).comp (Int.castAddHom (ZMod n)), by
    change (M : ZMod n) * ((D : ℤ) : ZMod n) = 0
    rw [Int.cast_natCast, ← Nat.cast_mul, ← e, ZMod.natCast_self]⟩

private theorem step_cast (e : n = M * D) (z : ℤ) :
    step e (z : ZMod D) = M • (z : ZMod n) := by
  rw [step, ZMod.lift_coe, nsmul_eq_mul]
  rfl

private theorem step_injective (e : n = M * D) (hm : M ≠ 0) : Function.Injective (step e) := by
  apply (ZMod.lift_injective D).mpr
  intro z hz
  change (M : ZMod n) * (z : ZMod n) = 0 at hz
  rw [← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd, e, Nat.cast_mul] at hz
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd z D).mpr
    (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hm) hz)

private theorem step_covers (e : n = M * D) (hd : D ≠ 0) (x : ZMod n) (hx : D • x = 0) :
    ∃ z, step e z = x := by
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective x
  rw [nsmul_eq_mul, ← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd,
    e, Nat.cast_mul, mul_comm (M : ℤ)] at hx
  obtain ⟨z, rfl⟩ := Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hd) hx
  exact ⟨z, by rw [step_cast, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]⟩

/-- Inclusion of the short torsion group in the full one. -/
def up (e : n = M * D) : Records h D →+ Records h n where
  toFun x i := step e (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem up_reduce (e : n = M * D) (ν : Fin h → ℤ) :
    up e (reduce D ν) = M • reduce n ν := funext fun i => step_cast e (ν i)

theorem up_injective (e : n = M * D) (hm : M ≠ 0) :
    Function.Injective (up (h := h) e) :=
  fun _ _ he => funext fun i => step_injective e hm (congrFun he i)

theorem up_covers (e : n = M * D) (hd : D ≠ 0) (x : Records h n) (hx : D • x = 0) :
    ∃ z, up e z = x := by
  choose z hz using fun i => step_covers e hd (x i) (congrFun hx i)
  exact ⟨z, funext hz⟩

/-- A full basis written as an embedding with image the n-torsion. -/
structure Basis (h n : ℕ) (A : Type) [AddCommGroup A] where
  map : Records h n →+ A
  inj : Function.Injective map
  onto : ∀ x : A, n • x = 0 → ∃ z, map z = x

namespace Basis

variable {A : Type} [AddCommGroup A] (b : Basis h n A)

/-- Induced basis, including the basis b_N of (12.4). -/
def restrict (e : n = M * D) (hm : M ≠ 0) (hd : D ≠ 0) : Basis h D A where
  map := b.map.comp (up e)
  inj := b.inj.comp (up_injective e hm)
  onto x hx := by
    obtain ⟨z, rfl⟩ := b.onto x (by rw [e, mul_smul, hx, smul_zero])
    have hz : D • z = 0 := b.inj (by rw [map_nsmul, hx, map_zero])
    obtain ⟨w, rfl⟩ := up_covers e hd z hz
    exact ⟨w, rfl⟩

theorem annihilate (z : Records h n) : n • b.map z = 0 := by
  rw [← map_nsmul, killed, map_zero]

/-- Every point in the indicated fiber has a unique record. -/
theorem fiber (x y : A) (hy : n • y = n • x) : ∃! z, x + b.map z = y := by
  obtain ⟨z, hz⟩ := b.onto (y - x) (by rw [smul_sub, hy, sub_self])
  exact ⟨z, by dsimp; rw [hz, add_comm, sub_add_cancel], fun w hw =>
    b.inj (by rw [hz, ← hw, add_comm, add_sub_cancel_right])⟩

end Basis
end
end SectionConjecture.LogBound.Marking
