import SectionConjecture.LogBound.AbelianPanel.CommonCycleShift
import SectionConjecture.LogBound.AbelianPanel.OddDivisionRoot
import SectionConjecture.LogBound.AbelianPanel.ShiftedGrowth
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-!
# The integral offset of a marked lift of the torsion origin

Fix one rational logarithm of T. A global logarithm need not take this
value at each lift. Its discrepancy at a chosen lift is an integral
cycle. The same cycle corrects the period row on the whole local chart
and reads the canonical odd division at every level.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies AGp Cell Module Matrix
open FlagInterpolation (push push_mul std)

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {h n : ℕ} [ExpTheory]
    {E : G.VecExt} (m : G.Mark (base H) (Fin h)) (hm : m.Integral)
    {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E.total.Lie (base H))}
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    (hg : G.AbVar) (o : H.Mark) (L₀ : E.total.Lie (base H))
    (ho : E.total.exp (base H) L₀ = atMark E.total Z o)

include hL in
set_option maxHeartbeats 400000 in
/-- For a torsion endpoint, equality after projecting to the abelian
variety already suffices to identify the lift of the rational period. -/
theorem origin_log_of_projection (h₀ : L₀ ∈ E.total.latticeQ (base H))
    (hn : 0 < n) (ht : n • atMark E.total Z o = 0)
    (e : G.exp (base H) (E.p.d (base H) L₀) = atMark G (E.p.pt _ Z) o) :
    E.total.exp (base H) L₀ = atMark E.total Z o := by
  have ht' : L o ∈ E.total.latticeQ (base H) :=
    torsion_lattice E hn (by rw [hL, ht])
  let w : E.total.latticeQ (base H) := ⟨L₀ - L o, sub_mem h₀ ht'⟩
  let x : G.lattice (base H) := ⟨E.p.d (base H) L₀ - E.p.d (base H) (L o),
    AGp.exp_eq_exp.mp (e.trans (project_log E Z o (L o) (hL o)).symm)⟩
  have proj : E.p.dQ (base H) w = G.incQ (base H) x :=
    Subtype.ext (map_sub (E.p.d (base H)) L₀ (L o))
  have eq : w = E.total.incQ (base H) (E.liftZ (base H) x) :=
    (E.liftQ_dQ w).symm.trans ((congrArg (E.liftQ (base H)) proj).trans (E.liftQ_incQ x))
  have val : L₀ - L o = (E.liftZ (base H) x).val := congrArg Subtype.val eq
  exact (AGp.exp_eq_exp.mpr (show L₀ - L o ∈ E.total.lattice (base H) by
    rw [val]; exact (E.liftZ (base H) x).property)).trans (hL o)

/-- The offset is chosen at the initial mark, independently of the later
sample, the division level and the arithmetic route. -/
def originOffset : Fin h → ℤ :=
  divisionRecord E m hm (commonCycle hL o L₀ ho)

theorem originOffset_lift :
    (E.liftZ (base H) (m.int hm (originOffset m hm hL o L₀ ho))).val = L o - L₀ := by
  rw [originOffset, liftZ_divisionRecord] <;> rfl

theorem originOffset_project :
    (m.int hm (originOffset m hm hL o L₀ ho)).val = E.p.d (base H) (L o - L₀) := by
  rw [originOffset, int_divisionRecord, dZ_val] <;> rfl

section Period

variable [PreconnectedSpace (G.pt (base H))]
    {K : C(H.Mark, E.total.Lie (base H))}

include hg in
set_option maxHeartbeats 400000 in
/-- The absolute period matrix can be taken from either standard panel.
This identity includes all the coordinates of the vector extension. -/
theorem originOffset_period (A : Standard E Z m.betti K) :
    A.Ω.valᵀ *ᵥ (fun i => (originOffset m hm hL o L₀ ho i : ℂ)) =
      (extendBasis (base H) A.b).equivFun (L o - L₀) := by
  funext j
  have eq := integral_lift_period E m hm hg A.absolute A.b.coord A.match_d
    (originOffset m hm hL o L₀ ho) j
  rw [originOffset_lift, extend_coord, Basis.coord_apply] at eq
  exact eq

include hg in
set_option maxHeartbeats 400000 in
/-- The geometric logarithm on the new chart is the increment based at o. -/
theorem originOffset_increment (A : Standard E Z m.betti K) (v : H.Mark) :
    (extendBasis (base H) A.b).equivFun (L v - L₀) -
        A.Ω.valᵀ *ᵥ (fun i => (originOffset m hm hL o L₀ ho i : ℂ)) =
      (extendBasis (base H) A.b).equivFun (L v - L o) := by
  rw [originOffset_period m hm hL hg o L₀ ho A, ← map_sub, sub_sub_sub_cancel_right]

variable (A : Standard E Z m.betti (subtractOrigin E L L₀))

include hg in
set_option maxHeartbeats 400000 in
/-- Change the Betti coordinates of the already shifted global panel
at the chosen lift, leaving all de Rham columns untouched. -/
theorem originOffset_row (v : H.Mark) :
    Matrix.fromBlocks 1
      (Matrix.of fun (_ : Unit) j => (extendBasis (base H) A.b).equivFun (L v - L o) j)
      0 A.Ω.val =
    cycleShift (fun i => -(originOffset m hm hL o L₀ ho i : ℂ)) * (A.F.P.P v).val := by
  rw [A.row, subtractOrigin_apply, cycleShift, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  congr 1
  ext u j
  have eq := congrFun (originOffset_increment m hm hL hg o L₀ ho A v) j
  simpa only [Module.Basis.equivFun_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, neg_mul, mul_neg, Finset.sum_neg_distrib,
    sub_eq_add_neg, mul_comm] using eq.symm

include hg in
set_option maxHeartbeats 400000 in
theorem originOffset_filtration (v : H.Mark) :
    push (cycleShift (fun i => -(originOffset m hm hL o L₀ ho i : ℂ))) (A.F.P.fiber v).F =
      push (Matrix.fromBlocks 1
        (Matrix.of fun (_ : Unit) j => (extendBasis (base H) A.b).equivFun (L v - L o) j)
        0 A.Ω.val) (std (relativeGrade A.support)) := by
  rw [A.filtration, ← push_mul, originOffset_row m hm hL hg o L₀ ho A v]

end Period

variable (num : Fin h → ℤ) (hn : Odd n)
    (hz : n • L₀ = (E.liftZ (base H) (m.int hm num)).val)

include hz in
theorem originOffset_numerator :
    n • L o =
      (E.liftZ (base H) (m.int hm (num + n • originOffset m hm hL o L₀ ho))).val := by
  rw [map_add, map_nsmul, map_add, map_nsmul]
  change n • L o = (E.liftZ (base H) (m.int hm num)).val +
    n • (E.liftZ (base H) (m.int hm (originOffset m hm hL o L₀ ho))).val
  rw [← hz, originOffset_lift, ← smul_add, add_comm L₀, sub_add_cancel]

theorem splitMod_add_nsmul (z : Fin h → ℤ) (l : ℕ) :
    splitMod (num + n • z) hn l = splitMod num hn l + Marking.reduce (2 ^ l) z := by
  have unit : IsUnit (n : ZMod (2 ^ l)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hn.coprime_two_left.pow_left l).symm
  funext i
  apply unit.mul_left_cancel
  rw [Pi.add_apply, mul_add, splitMod_mul, splitMod_mul]
  simp [Marking.reduce, nsmul_eq_mul]

include hz in
set_option maxHeartbeats 400000 in
/-- In the globally chosen labels, this fixed integer vector gives
the canonical odd division plus the small division of the increment. -/
theorem originOffset_point (l : ℕ) (v : H.Mark) :
    (shiftedDivisionMark E Z hg m hm L hL num hn l v).point
      (Marking.reduce (2 ^ l) (originOffset m hm hL o L₀ ho)) =
      PathLifts.split n (2 ^ l) (atMark G (E.p.pt _ Z) o) +
        G.exp (base H) (((2 ^ l : ℕ) : ℂ)⁻¹ • E.p.d (base H) (L v - L o)) := by
  rw [shiftedDivisionMark_point m hm num hn E Z hg L hL L₀ hz,
    project_log E Z o L₀ ho, originOffset_project, ← map_sub, sub_sub_sub_cancel_right]

include hz in
set_option maxHeartbeats 400000 in
theorem originOffset_split (l : ℕ) :
    (shiftedDivisionMark E Z hg m hm L hL num hn l o).point
      (Marking.reduce (2 ^ l) (originOffset m hm hL o L₀ ho)) =
      PathLifts.split n (2 ^ l) (atMark G (E.p.pt _ Z) o) := by
  rw [originOffset_point m hm hL hg o L₀ ho num hn hz, sub_self, map_zero, smul_zero,
    map_zero, add_zero]

include hz in
set_option maxHeartbeats 400000 in
theorem originOffset_shift (l : ℕ) (v : H.Mark)
    (q : PathCoordinates.Mark h (2 ^ l) (atMark G (E.p.pt _ Z) v))
    (hq : q.root = PathLifts.split n (2 ^ l) (atMark G (E.p.pt _ Z) o) +
      G.exp (base H) (((2 ^ l : ℕ) : ℂ)⁻¹ • E.p.d (base H) (L v - L o))) :
    (shiftedDivisionMark E Z hg m hm L hL num hn l v).shift q =
      Marking.reduce (2 ^ l) (originOffset m hm hL o L₀ ho) := by
  let p := shiftedDivisionMark E Z hg m hm L hL num hn l v
  apply p.injective
  rw [originOffset_point m hm hL hg o L₀ ho num hn hz, ← hq]
  change p.root - p.basis.map (p.shift q) = q.root
  exact sub_eq_iff_eq_add.mpr (p.shift_eq q).symm

end SectionConjecture.LogBound.AbelianPanel
