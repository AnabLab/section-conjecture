import SectionConjecture.AbelianVarieties.ReductionKernel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Finite differences on a nilpotent thickening

For multiplication by an odd prime on a formal ball (draft §4, l.229–247),
we use a ring of functions on the eight vertices of a cube. The ring is spanned
by products of functions in the individual coordinates. Their third differences
are products of three elements of the reduction kernel. If these vanish, the
sequence of values of a function on successive multiples of a point is quadratic.
-/

namespace SectionConjecture.ReductionKernel

variable {S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S')

private def cubeProduct (a b c : joined g Bool) : Bool × Bool × Bool → S :=
  fun v => pr g v.1 a * pr g v.2.1 b * pr g v.2.2 c

private def cubeGenerators : Set (Bool × Bool × Bool → S) :=
  {r | ∃ a b c : joined g Bool, cubeProduct g a b c = r}

private theorem cubeProduct_mem (a b c : joined g Bool) :
    cubeProduct g a b c ∈ AddSubgroup.closure (cubeGenerators g) :=
  AddSubgroup.subset_closure ⟨a, b, c, rfl⟩

/-- The subring of functions on the Boolean cube generated additively by products of three
functions from `joined g Bool`, one for each coordinate. -/
def cube : Subring (Bool × Bool × Bool → S) where
  carrier := AddSubgroup.closure (cubeGenerators g)
  zero_mem' := (AddSubgroup.closure (cubeGenerators g)).zero_mem
  add_mem' := (AddSubgroup.closure (cubeGenerators g)).add_mem
  neg_mem' := (AddSubgroup.closure (cubeGenerators g)).neg_mem
  one_mem' := by
    change 1 ∈ AddSubgroup.closure (cubeGenerators g)
    convert cubeProduct_mem g 1 1 1 using 1
    ext v
    simp [cubeProduct]
  mul_mem' {x y} hx hy := by
    refine AddSubgroup.closure_induction₂
      (p := fun x y _ _ => x * y ∈ AddSubgroup.closure (cubeGenerators g))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · rintro _ _ ⟨a₁, b₁, c₁, rfl⟩ ⟨a₂, b₂, c₂, rfl⟩
      convert cubeProduct_mem g (a₁ * a₂) (b₁ * b₂) (c₁ * c₂) using 1
      ext v
      simp only [cubeProduct, Pi.mul_apply, map_mul]
      ac_rfl
    · intro x hx
      simpa only [zero_mul] using (AddSubgroup.closure (cubeGenerators g)).zero_mem
    · intro x hx
      simpa only [mul_zero] using (AddSubgroup.closure (cubeGenerators g)).zero_mem
    · intro x y z hx hy hz hxz hyz
      rw [add_mul]
      exact (AddSubgroup.closure (cubeGenerators g)).add_mem hxz hyz
    · intro y z x hy hz hx hxy hxz
      rw [mul_add]
      exact (AddSubgroup.closure (cubeGenerators g)).add_mem hxy hxz
    · intro x y hx hy hxy
      rw [neg_mul]
      exact (AddSubgroup.closure (cubeGenerators g)).neg_mem hxy
    · intro x y hx hy hxy
      rw [mul_neg]
      exact (AddSubgroup.closure (cubeGenerators g)).neg_mem hxy

/-- Evaluation at a vertex of the cube. -/
def evalCube (i j k : Bool) : cube g →+* S :=
  (Pi.evalRingHom (fun _ : Bool × Bool × Bool => S) (i, j, k)).comp (cube g).subtype

/-- The diagonal map sending an element to the constant function on the cube. -/
def cubeDiag : S →+* cube g :=
  (RingHom.pi fun _ : Bool × Bool × Bool => RingHom.id S).codRestrict (cube g) fun x => by
    change (fun _ : Bool × Bool × Bool => x) ∈ AddSubgroup.closure (cubeGenerators g)
    convert cubeProduct_mem g (diag g Bool x) 1 1 using 1
    ext v
    simp [cubeProduct, show pr g v.1 (diag g Bool x) = x from rfl]

/-- Pull a joined pair back along the first coordinate of the cube. -/
def cubeFst : joined g Bool →+* cube g :=
  (RingHom.pi fun v : Bool × Bool × Bool => pr g v.1).codRestrict (cube g) fun x => by
    change (fun v : Bool × Bool × Bool => pr g v.1 x) ∈ AddSubgroup.closure (cubeGenerators g)
    convert cubeProduct_mem g x 1 1 using 1
    ext v
    simp [cubeProduct]

/-- Pull a joined pair back along the second coordinate of the cube. -/
def cubeSnd : joined g Bool →+* cube g :=
  (RingHom.pi fun v : Bool × Bool × Bool => pr g v.2.1).codRestrict (cube g) fun x => by
    change (fun v : Bool × Bool × Bool => pr g v.2.1 x) ∈ AddSubgroup.closure (cubeGenerators g)
    convert cubeProduct_mem g 1 x 1 using 1
    ext v
    simp [cubeProduct]

/-- Pull a joined pair back along the third coordinate of the cube. -/
def cubeThd : joined g Bool →+* cube g :=
  (RingHom.pi fun v : Bool × Bool × Bool => pr g v.2.2).codRestrict (cube g) fun x => by
    change (fun v : Bool × Bool × Bool => pr g v.2.2 x) ∈ AddSubgroup.closure (cubeGenerators g)
    convert cubeProduct_mem g 1 1 x using 1
    ext v
    simp [cubeProduct]

/-- Evaluating the diagonal retrieves the original element. -/
@[simp] theorem evalCube_cubeDiag (i j k : Bool) (x : S) :
    evalCube g i j k (cubeDiag g x) = x := rfl

/-- Evaluation of a function pulled back along the first coordinate. -/
@[simp] theorem evalCube_cubeFst (i j k : Bool) (x : joined g Bool) :
    evalCube g i j k (cubeFst g x) = pr g i x := rfl

/-- Evaluation of a function pulled back along the second coordinate. -/
@[simp] theorem evalCube_cubeSnd (i j k : Bool) (x : joined g Bool) :
    evalCube g i j k (cubeSnd g x) = pr g j x := rfl

/-- Evaluation of a function pulled back along the third coordinate. -/
@[simp] theorem evalCube_cubeThd (i j k : Bool) (x : joined g Bool) :
    evalCube g i j k (cubeThd g x) = pr g k x := rfl

/-- The vertices of a cube have a common image under `g`. -/
theorem agree_cube (r : cube g) (i j k : Bool) :
    g (evalCube g i j k r) = g (evalCube g false false false r) := by
  obtain ⟨r, hr⟩ := r
  change g (r (i, j, k)) = g (r (false, false, false))
  change r ∈ AddSubgroup.closure (cubeGenerators g) at hr
  induction hr using AddSubgroup.closure_induction with
  | mem _ hr =>
    obtain ⟨a, b, c, rfl⟩ := hr
    simp only [cubeProduct, map_mul, agree g a i false, agree g b j false, agree g c k false]
  | zero => rfl
  | add _ _ _ _ ha hb => simp only [Pi.add_apply, map_add, ha, hb]
  | neg _ _ ha => simp only [Pi.neg_apply, map_neg, ha]

/-- The third finite difference of a cube vanishes when the kernel of `g` has cube zero. -/
theorem thirdDifference_cube
    (h3 : ∀ a b c, g a = 0 → g b = 0 → g c = 0 → a * b * c = 0) (r : cube g) :
    evalCube g true true true r - evalCube g true true false r - evalCube g true false true r -
      evalCube g false true true r + evalCube g true false false r + evalCube g false true false r +
      evalCube g false false true r - evalCube g false false false r = 0 := by
  obtain ⟨r, hr⟩ := r
  change r (true, true, true) - r (true, true, false) - r (true, false, true) -
    r (false, true, true) + r (true, false, false) + r (false, true, false) +
      r (false, false, true) - r (false, false, false) = 0
  change r ∈ AddSubgroup.closure (cubeGenerators g) at hr
  induction hr using AddSubgroup.closure_induction with
  | mem _ hr =>
    obtain ⟨a, b, c, rfl⟩ := hr
    simp only [cubeProduct]
    linear_combination h3 _ _ _ (sub_mem_ker g a true false) (sub_mem_ker g b true false)
      (sub_mem_ker g c true false)
  | zero => simp
  | add _ _ _ _ ha hb =>
    simp only [Pi.add_apply]
    linear_combination ha + hb
  | neg _ _ ha =>
    simp only [Pi.neg_apply]
    linear_combination -ha

/-- If `p` kills the square of the kernel of `g`, it kills the second finite difference on
the face with third coordinate `false`. -/
theorem mul_secondDifference_cube (p : ℕ)
    (hp2 : ∀ a b, g a = 0 → g b = 0 → (p : S) * a * b = 0) (r : cube g) :
    (p : S) * (evalCube g true true false r - evalCube g true false false r -
      evalCube g false true false r + evalCube g false false false r) = 0 := by
  obtain ⟨r, hr⟩ := r
  change (p : S) * (r (true, true, false) - r (true, false, false) -
    r (false, true, false) + r (false, false, false)) = 0
  change r ∈ AddSubgroup.closure (cubeGenerators g) at hr
  induction hr using AddSubgroup.closure_induction with
  | mem _ hr =>
    obtain ⟨a, b, c, rfl⟩ := hr
    simp only [cubeProduct]
    linear_combination pr g false c * hp2 _ _ (sub_mem_ker g a true false) (sub_mem_ker g b true false)
  | zero => simp
  | add _ _ _ _ ha hb =>
    simp only [Pi.add_apply]
    linear_combination ha + hb
  | neg _ _ ha =>
    simp only [Pi.neg_apply]
    linear_combination -ha

/-- If the third difference of `a : ℕ → S` vanishes and an odd number `p` kills the second
difference of `a` at zero, then `a p - a 0` is `p` times the first difference at zero. -/
theorem odd_index_of_third_difference {S : Type} [CommRing S] (a : ℕ → S) {p : ℕ} (hp : Odd p)
    (h₃ : ∀ n : ℕ, a (n + 3) - 3 * a (n + 2) + 3 * a (n + 1) - a n = 0)
    (h₂ : (p : S) * (a 2 - 2 * a 1 + a 0) = 0) :
    a p - a 0 = (p : S) * (a 1 - a 0) := by
  -- The second difference is constant.
  have hD : ∀ n : ℕ, a (n + 2) - 2 * a (n + 1) + a n = a 2 - 2 * a 1 + a 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change a (n + 3) - 2 * a (n + 2) + a (n + 1) = a 2 - 2 * a 1 + a 0
      linear_combination h₃ n + ih
  have hd (n : ℕ) :
      a (n + 1) - a n = a 1 - a 0 + n * (a 2 - 2 * a 1 + a 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      linear_combination hD n + ih
  have key (k : ℕ) :
      a (2 * k + 1) - a 0 = (2 * (k : S) + 1) * (a 1 - a 0) +
        (2 * (k : S) + 1) * k * (a 2 - 2 * a 1 + a 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hd (2 * k + 1)
      have h' := hd (2 * k + 2)
      rw [show 2 * k.succ + 1 = 2 * k + 3 by omega, Nat.cast_succ]
      push_cast at h h'
      linear_combination ih + h + h'
  obtain ⟨k, rfl⟩ := hp
  push_cast at h₂ ⊢
  linear_combination key k + (k : S) * h₂

end SectionConjecture.ReductionKernel
