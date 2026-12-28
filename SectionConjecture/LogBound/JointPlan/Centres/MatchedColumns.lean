import SectionConjecture.LogBound.JointPlan.Centres.DuplicateFrame
import SectionConjecture.LogBound.JointPlan.Centres.MovingAdapted
import SectionConjecture.LogBound.JointPlan.Centres.ScalarSlice

/-!
# The matched columns of the two blocks

Insert the moving coefficient reading into the independent scalar copy.
This identifies the preliminary restrictions with direct products. The
scalar-only row forgets the whole moving graph and also the equations.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open FlagInterpolation MarkedWires Restriction MeasuredFlags Equations.Jet Matrix
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ} {band : CentralBand} {a : WireSide W h d R band}
    {M : BlockFrame W.α} (ha : a.MovingAdapted M)

local notation "Z" => systems W h d R I X O
local notation "L" => LongScalar (systems W h d R I X O)

private theorem adapted_origin {J : Type} [Fintype J] [DecidableEq J]
    (U : BlockFrame J) : Adapted U.mat {0} := by
  refine ⟨∅, fun x => ?_⟩
  change U.mat *ᵥ x = 0 ↔ _
  constructor
  · intro e i _
    have h : x = 0 := Matrix.mulVec_injective_of_isUnit U.unit
      (e.trans (Matrix.mulVec_zero _).symm)
    exact congrFun h i
  · intro hx
    rw [show x = 0 from funext fun i => hx i (by simp), mulVec_zero]

namespace MovingAdapted

/-- Zero away from the duplicated coefficient rows. -/
def insertCopy (I X O : FI) : Matrix (LongScalar (systems W h d R I X O)) W.α ℂ :=
  Matrix.of fun l j => match l with
    | .inl (.inl i) => ha.copyMatrix i j
    | _ => 0

theorem insertCopy_apply (v : W.α → ℂ) : ha.insertCopy I X O *ᵥ v =
    scalarVector (W := W) (I := I) (X := X) (O := O)
      (ha.copyMatrix *ᵥ v) 0 0 0 0 0 := by
  funext l
  rcases l with ((l | l) | ⟨⟩ | l | l | l)
  · rfl
  all_goals simp [insertCopy, mulVec, dotProduct] <;> rfl

private theorem add_scalar (D : Coeff h d R → ℂ) (i : I.α → ℂ) (t : ℂ)
    (x n : X.α → ℂ) (o : O.α → ℂ) :
    scalarVector (W := W) (I := I) (X := X) (O := O) D 0 0 0 0 0 +
      scalarVector (W := W) (h := h) (d := d) (R := R) 0 i t x n o =
        scalarVector (W := W) D i t x n o := by
  funext l
  rcases l with ((l | l) | ⟨⟩ | l | l | l)
  · exact add_zero (D l)
  · exact zero_add (i l)
  · exact zero_add t
  · exact zero_add (x l)
  · exact zero_add (n l)
  · exact zero_add (o l)

set_option maxHeartbeats 400000 in
private theorem paired_eq (w : ℕ) (u : W.α → ℂ) (v : L → ℂ)
    (z : a.source.forgotten.α → ℂ) (P : Request h d → ℂ) (D : Coeff h d R → ℂ)
    (i : I.α → ℂ) (t : ℂ) (x n : X.α → ℂ) (o : O.α → ℂ) :
    Sum.elim u (ha.insertCopy I X O *ᵥ u + v) ∘ (listOrder Z).symm =
      (a.presentation I X O w).vector z P D i t x n o ↔
        u = a.basis.movingVector z P D ∧
          v = scalarVector (W := W) (h := h) (d := d) (R := R) 0 i t x n o := by
  rw [a.vector_eq]
  constructor
  · intro eq
    have ef := (listOrder Z).symm.surjective.injective_comp_right eq
    have hu : u = a.basis.movingVector z P D := funext fun l => congrFun ef (.inl l)
    have hv : ha.insertCopy I X O *ᵥ u + v = scalarVector (W := W) D i t x n o :=
      funext fun l => congrFun ef (.inr l)
    refine ⟨hu, ?_⟩
    rw [insertCopy_apply, hu, ha.copyMatrix_vector, ← add_scalar (W := W) D i t x n o] at hv
    exact add_left_cancel hv
  · rintro ⟨rfl, rfl⟩
    rw [insertCopy_apply, ha.copyMatrix_vector, add_scalar (W := W)]

variable {H : Ranks.Hodge h d R} {A : HodgeData (systems W h d R I X O).shape H}
    {arc : Bool} {p : Location A arc} (E : Extension p)

local notation "frame" => duplicateFrame Z M (splitScalarFrame E) (MovingAdapted.insertCopy ha I X O)

set_option maxHeartbeats 400000 in
theorem matched_kernel (w : ℕ) :
    Adapted (frame).mat (Set.range fun z => (a.presentation I X O w).vector z 0 0 0 0 0 0 0) := by
  refine duplicateFrame_adapted Z M (splitScalarFrame E) (ha.insertCopy I X O)
    ha.kernel (adapted_origin (splitScalarFrame E)) ?_
  intro u v
  have ez : scalarVector (W := W) (h := h) (d := d) (R := R)
      (I := I) (X := X) (O := O) 0 0 0 0 0 0 = 0 := by
    funext l
    rcases l with ((l | l) | ⟨⟩ | l | l | l) <;> rfl
  constructor
  · rintro ⟨z, h⟩
    obtain ⟨hu, hv⟩ := (ha.paired_eq (I := I) (X := X) (O := O) w u v z 0 0 0 0 0 0 0).mp h.symm
    exact ⟨⟨z, hu.symm⟩, hv.trans ez⟩
  · rintro ⟨⟨z, hu⟩, hv⟩
    change v = 0 at hv
    exact ⟨z, ((ha.paired_eq (I := I) (X := X) (O := O) w u v z 0 0 0 0 0 0 0).mpr
      ⟨hu.symm, hv.trans ez.symm⟩).symm⟩

private theorem poly_test (mode : Preliminary)
    (z : a.source.forgotten.α → ℂ) (P : Request h d → ℂ)
    (D : Coeff h d R → ℂ) (i : I.α → ℂ) :
    mode ≠ .scalar → ((match mode with
      | .full => True
      | .constant => ∃ t, P = Pi.single (DigitBlocks.origin h d) t
      | .zero => P = 0
      | .scalar => z = 0 ∧ P = 0 ∧ D = 0 ∧ i = 0) ↔ P ∈ mode.polySpace h d) := by
  intro hm
  cases mode with
  | full => exact ⟨fun _ => Submodule.mem_top, fun _ => trivial⟩
  | zero => exact (Submodule.mem_bot ℂ).symm
  | scalar => exact (hm rfl).elim
  | constant =>
    change (∃ t, P = Pi.single (DigitBlocks.origin h d) t) ↔ P ∈ constantLine h d
    rw [constantLine, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, by rw [ht, ← Pi.single_smul', smul_eq_mul, mul_one]⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, by rw [← ht, ← Pi.single_smul', smul_eq_mul, mul_one]⟩

set_option maxHeartbeats 400000 in
theorem matched_preliminary (w : ℕ) (mode : Preliminary) (ki kt kx kn : Bool) :
    Adapted (frame).mat ((a.presentation I X O w).preliminary mode ki kt kx kn) := by
  by_cases hm : mode = .scalar
  · subst mode
    refine duplicateFrame_adapted Z M (splitScalarFrame E) (ha.insertCopy I X O)
      (adapted_origin M) (splitScalarFrame_adapted E false kt kx kn) ?_
    intro u v
    have ez : a.basis.movingVector 0 0 0 = 0 := by
      have e : Sum.elim (0 : a.source.forgotten.α → ℂ)
          (Sum.elim (0 : Request h d → ℂ) (0 : Coeff h d R → ℂ)) = 0 := by
        funext i
        rcases i with i | i | i <;> rfl
      rw [Basis.movingVector, e, Matrix.mulVec_zero]
    constructor
    · rintro ⟨z, P, D, i, t, x, n, o, eq, ⟨rfl, rfl, rfl, rfl⟩, _, ht, hx, hn⟩
      obtain ⟨hu, hv⟩ := (ha.paired_eq w u v 0 0 0 0 t x n o).mp eq
      exact ⟨hu.trans ez, 0, t, x, n, o, hv, fun _ => rfl, ht, hx, hn⟩
    · rintro ⟨hu, i, t, x, n, o, hv, hi, ht, hx, hn⟩
      change u = 0 at hu
      specialize hi rfl
      subst i
      exact ⟨0, 0, 0, 0, t, x, n, o,
        (ha.paired_eq w u v 0 0 0 0 t x n o).mpr ⟨hu.trans ez.symm, hv⟩,
        ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl, ht, hx, hn⟩
  · refine duplicateFrame_adapted Z M (splitScalarFrame E) (ha.insertCopy I X O)
      (ha.rows mode hm) (splitScalarFrame_adapted E ki kt kx kn) ?_
    intro u v
    constructor
    · rintro ⟨z, P, D, i, t, x, n, o, eq, hp, hs⟩
      obtain ⟨hu, hv⟩ := (ha.paired_eq w u v z P D i t x n o).mp eq
      exact ⟨⟨z, P, D, hu, (poly_test (a := a) (I := I) mode z P D i hm).mp hp⟩,
        i, t, x, n, o, hv, hs⟩
    · rintro ⟨⟨z, P, D, hu, hp⟩, i, t, x, n, o, hv, hs⟩
      exact ⟨z, P, D, i, t, x, n, o, (ha.paired_eq w u v z P D i t x n o).mpr ⟨hu, hv⟩,
        (poly_test (a := a) (I := I) mode z P D i hm).mpr hp, hs⟩

end MovingAdapted

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
