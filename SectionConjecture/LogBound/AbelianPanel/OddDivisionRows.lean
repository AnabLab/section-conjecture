import SectionConjecture.LogBound.AbelianPanel.OddBettiTranslation
import SectionConjecture.LogBound.AbelianPanel.DivisionLevel
import SectionConjecture.LogBound.PeriodFlags.FinitePathPoints

/-!
# Finite labels for an odd-order reference point

A translation of the absolute Betti lifts by c changes a signed row
(1,−z−c) into (1,−z). Thus the new origin in the same division fibre
is the old point with label c.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems AGp Matrix

namespace SectionConjecture.LogBound.AbelianPanel

open PeriodFlags

variable {h N n : ℕ} {V : Type} [AddCommGroup V] {Y : V}

/-- A change of origin, keeping the same cycle marking. -/
def shiftDivision (k : PathCoordinates.Mark h N Y) (c : Fin h → ZMod N) :
    PathCoordinates.Mark h N Y :=
  ⟨k.point c, k.over_point c, k.basis⟩

theorem shiftDivision_point (k : PathCoordinates.Mark h N Y) (c z : Fin h → ZMod N) :
    (shiftDivision k c).point z = k.point (z + c) := by
  change k.root - k.basis.map c - k.basis.map z = k.root - k.basis.map (z + c)
  rw [map_add]
  abel

theorem divisionVec_shift {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    (z c : ι → R) : divisionVec (z + c) ᵥ* cycleShift c = divisionVec z := by
  rw [cycleShift, Matrix.vecMul_fromBlocks, Matrix.vecMul_one, Matrix.vecMul_one,
    Matrix.vecMul_zero, add_zero]
  funext j
  rcases j with u | j
  · rfl
  · simp [divisionVec, Matrix.vecMul, dotProduct, Fintype.sum_unique, neg_add_rev] <;> abel

theorem translated_division_row {T U : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) (ZMod N)}
    (c : Fin h → ZMod N) (sq : T * cycleShift c = cycleShift c * U)
    {z w : Fin h → ZMod N} (row : divisionVec (z + c) = divisionVec (w + c) ᵥ* T) :
    divisionVec z = divisionVec w ᵥ* U := by
  rw [← divisionVec_shift z c, row, Matrix.vecMul_vecMul, sq,
    ← Matrix.vecMul_vecMul, divisionVec_shift]

/-- At arbitrary labels, recover the first-degree row from the two tests
and the fixed boundary column. The equality on points fixes the label. -/
theorem division_row_of_points {a b : PathCoordinates.Mark h N Y}
    {T : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) (ZMod N)}
    (pts : PathPoints a b T) (col : ∀ i, T i (.inl ()) = if i = .inl () then 1 else 0)
    {z w : Fin h → ZMod N} (eq : a.point z = b.point w) :
    divisionVec z = divisionVec w ᵥ* T := by
  have hz : z = a.pull b w := a.injective (eq.trans (a.point_pull b w).symm)
  funext j
  rcases j with u | j
  · cases u
    simp [Matrix.vecMul, dotProduct, col, divisionVec, mul_ite, Fintype.sum_sum_type]
  · have hj : z j = (∑ i, T (.inr i) (.inr j) * w i) + -T (.inl ()) (.inr j) := by
      rw [hz, ← a.eval_coords b w j, ← pts.coords]
      simp [jetSubstitution, ShortTranslations.affine, Matrix.mulVec, dotProduct]
    simp only [divisionVec, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
      Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr, one_mul,
      neg_mul, Finset.sum_neg_distrib, hj, neg_add_rev, neg_neg]
    simp_rw [mul_comm (w _)]

theorem shifted_path_points {a b : PathCoordinates.Mark h N Y}
    {T U : Matrix (Unit ⊕ Fin h) (Unit ⊕ Fin h) (ZMod N)}
    (pts : PathPoints a b T) (col : ∀ i, T i (.inl ()) = if i = .inl () then 1 else 0)
    (c : Fin h → ZMod N) (sq : T * cycleShift c = cycleShift c * U) :
    PathPoints (shiftDivision a c) (shiftDivision b c) U := by
  apply PathPoints.of_source_rows
  intro z
  let w := (shiftDivision b c).pull (shiftDivision a c) z
  have eq : (shiftDivision a c).point z = (shiftDivision b c).point w :=
    ((shiftDivision b c).point_pull (shiftDivision a c) z).symm
  refine ⟨w, eq, translated_division_row c sq (division_row_of_points pts col ?_)⟩
  rw [shiftDivision_point, shiftDivision_point] at eq
  exact eq

variable (num : Fin h → ℤ) (hn : Odd n)

private theorem eq_of_division_data (a b : PathCoordinates.Mark h N Y)
    (hr : a.root = b.root) (hb : a.basis = b.basis) : a = b := by
  rcases a with ⟨x, _, f⟩
  rcases b with ⟨y, _, g⟩
  change x = y at hr
  change f = g at hb
  subst y
  subst g
  rfl

/-- Changing the splitting once at the longest level works on every band. -/
theorem cut_shiftDivision {l b : ℕ} (hl : l ≤ b)
    (a : PathCoordinates.Mark h (2 ^ b) Y) :
    let e : 2 ^ b = 2 ^ (b - l) * 2 ^ l := by rw [← pow_add, Nat.sub_add_cancel hl]
    PathLifts.cut (shiftDivision a (splitMod num hn b)) e (by positivity) (by positivity) =
      shiftDivision (PathLifts.cut a e (by positivity) (by positivity)) (splitMod num hn l) := by
  intro e
  refine eq_of_division_data _ _ ?_ rfl
  change (2 ^ (b - l) : ℕ) • a.point (splitMod num hn b) =
    (PathLifts.cut a e (by positivity) (by positivity)).point (splitMod num hn l)
  let z := Marking.reps (splitMod num hn b)
  have hz : Marking.reduce (2 ^ b) z = splitMod num hn b := Marking.reduce_reps _
  have short : Marking.reduce (2 ^ l) z = splitMod num hn l := by
    let σ := ZMod.castHom (pow_dvd_pow 2 hl) (ZMod (2 ^ l))
    funext i
    have hi : (z i : ZMod (2 ^ b)) = splitMod num hn b i := congrFun hz i
    exact (map_intCast σ (z i)).symm.trans
      ((congrArg σ hi).trans (PadicInt.cast_toZModPow l b hl (splitZ num hn i)))
  rw [← short, PathLifts.point, hz]

theorem splitMod_nsmul (l : ℕ) :
    n • splitMod num hn l = Marking.reduce (2 ^ l) num := by
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul]
  exact splitMod_mul num hn l i

variable {H : Hall} {G : AGp (Sp H.E)} [ExpTheory]
    (m : G.Mark (base H) (Fin h)) (hm : m.Integral) (hg : G.Good)

/-- The shifted root differs from the divided increment by an n-torsion
point. In particular the new origin over the reference point has odd order. -/
theorem shiftDivision_root_nsmul (l : ℕ) {X : G.pt (base H)}
    (L : G.Lie (base H)) (e : G.exp (base H) L = X)
    (L₀ : G.Lie (base H)) (h₀ : (m.int hm num).val = n • L₀) :
    n • (shiftDivision (markOfLog m hm hg (2 ^ l) L e) (splitMod num hn l)).root =
      n • G.exp (base H) (((2 ^ l : ℕ) : ℂ)⁻¹ • (L - L₀)) := by
  change n • (G.exp (base H) (((2 ^ l : ℕ) : ℂ)⁻¹ • L) -
    (cycleBasis m hm hg (2 ^ l)).map (splitMod num hn l)) = _
  rw [smul_sub, ← map_nsmul, ← map_nsmul, splitMod_nsmul, cycleBasis_reduce, AGp.divide,
    h₀, ← map_sub, ← map_nsmul, smul_sub, smul_sub, smul_comm n (((2 ^ l : ℕ) : ℂ)⁻¹) L₀]

theorem shiftDivision_reference (l : ℕ) (L₀ : G.Lie (base H))
    (h₀ : (m.int hm num).val = n • L₀) :
    n • (shiftDivision (markOfLog m hm hg (2 ^ l) L₀ rfl) (splitMod num hn l)).root = 0 := by
  rw [shiftDivision_root_nsmul num hn m hm hg l L₀ rfl L₀ h₀, sub_self, smul_zero,
    map_zero, smul_zero]

end SectionConjecture.LogBound.AbelianPanel
