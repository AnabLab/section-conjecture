import SectionConjecture.LogBound.Markings.Carries
import SectionConjecture.LogBound.JointPlan.Centres.DigitIngress

/-!
# Cyclic preparation of the actual last restriction

Trmark 301–319, 372–379. In the adjusted integral lattice the joint
read map is onto. Reduce the very section specified by the splitting
of the restriction. On the band this gives the lifts of the cyclic
generators, with a separate register for the kernel.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.Restriction

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet
open MarkedWires

variable (K : Region)

/-- The prescribed coordinates of a whole band of output columns. -/
def columnRoll (J : Type) [Fintype J] [DecidableEq J] : CyclicCoordinates (Columns J K) where
  Ix := J
  n := fun _ => K.len
  roll := AddEquiv.refl _

private theorem column_sum {J : Type} [Fintype J] [DecidableEq J] (x : Columns J K) :
    (columnRoll K J).sumUp (columnRoll K J).gen x = x := by
  classical
  funext j
  change (∑ i, (x i).val • (Pi.single i 1 : Columns J K)) j = x j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [nsmul_eq_mul]
  · intro i _ hij
    simp [Ne.symm hij]
  · simp

namespace Basis

variable {W : FI} {h d R : ℕ} {u : Restriction W h d R} (b : u.Basis)

local notation "Y" => Request h d ⊕ Coeff h d R
local notation "A" => Columns (Y) K
local notation "N" => Columns u.forgotten.α K

/-- The ordinary and duplicated readings, as one additive quotient. -/
def joint : b.allowed K →+ A where
  toFun := b.jointRead K
  map_zero' := by funext i; simp [jointRead]
  map_add' := by intro x y; funext i; simp [jointRead]

/-- Read the output first and retain the kernel as the second register. -/
def prepared : b.allowed K ≃+ A × N where
  toFun x := (b.jointRead K x, fun j => (b.coords K).symm x (.inl j))
  invFun p := b.coords K (Sum.elim p.2 p.1)
  left_inv x := by
    apply (b.coords K).symm.injective
    rw [AddEquiv.symm_apply_apply]
    funext j
    cases j <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext j
      simp [jointRead]
    · funext j
      simp
  map_add' x y := by
    apply Prod.ext
    · exact (b.joint K).map_add x y
    · funext j
      simp

/-- Kernel columns in the chosen basis. -/
def forgottenIn : N →+ b.allowed K where
  toFun x := (b.prepared K).symm (0, x)
  map_zero' := (b.prepared K).symm.map_zero
  map_add' x y := by
    simpa using (b.prepared K).symm.map_add ((0 : A), x) ((0 : A), y)

/-- The additive lift furnished by the integral splitting. -/
def outputIn : A →+ b.allowed K where
  toFun y := (b.prepared K).symm (y, 0)
  map_zero' := (b.prepared K).symm.map_zero
  map_add' x y := by
    simpa using (b.prepared K).symm.map_add (x, (0 : N)) (y, (0 : N))

/-- The lift is a section of the reduction of the integral read. -/
theorem joint_outputIn (y : A) : b.joint K (b.outputIn K y) = y :=
  congrArg Prod.fst ((b.prepared K).apply_symm_apply (y, 0))

/-- The forgotten register is exactly the kernel of the read. -/
theorem forgotten_exact : Function.Exact (b.forgottenIn K) (b.joint K) := by
  intro x
  constructor
  · intro hx
    refine ⟨(b.prepared K x).2, ?_⟩
    change (b.prepared K).symm (0, _) = _
    apply (b.prepared K).symm_apply_eq.mpr
    exact Prod.ext hx.symm rfl
  · rintro ⟨k, rfl⟩
    exact congrArg Prod.fst ((b.prepared K).apply_symm_apply (0, k))

/-- The marked integral section gives the cyclic chart with least
residues. The choice of lift is made on the prescribed output columns. -/
theorem prepared_cyclic :
    Cyclic.Chart (columnRoll K (Y)) (b.forgottenIn K) (b.joint K)
      (fun i => b.outputIn K ((columnRoll K (Y)).gen i)) (b.prepared K).toEquiv := by
  let D := columnRoll K (Y)
  let s := fun i => b.outputIn K (D.gen i)
  have hi : Function.Injective (b.forgottenIn K) := by
    intro x y eq
    exact congrArg Prod.snd ((b.prepared K).symm.injective eq)
  obtain ⟨e, he⟩ := Cyclic.chart D (b.forgottenIn K) (b.joint K) s hi
    (fun x => ⟨_, b.joint_outputIn K x⟩) (b.forgotten_exact K)
    (fun i => b.joint_outputIn K _)
  have hsum (x : A) : D.sumUp s x = b.outputIn K x := by
    have eq := congrArg (b.outputIn K) (column_sum K x)
    simpa only [CyclicCoordinates.sumUp, map_sum, map_nsmul] using eq
  have eq : e.symm = (b.prepared K).toEquiv.symm := by
    ext1 p
    obtain ⟨y, k⟩ := p
    rw [he.inverse, hsum]
    change (b.prepared K).symm (0, k) + (b.prepared K).symm (y, 0) =
      (b.prepared K).symm (y, k)
    rw [← map_add]
    simp
  have heq : e = (b.prepared K).toEquiv := by
    exact congrArg Equiv.symm eq
  rw [← heq]
  exact he

end Basis
end SectionConjecture.LogBound.JointPlan.Centres.Restriction
