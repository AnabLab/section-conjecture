import SectionConjecture.LogBound.PeriodFlags.JetOrdinary
import SectionConjecture.LogBound.PeriodFlags.TorusBoundaryKernel
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-!
# The common path relations of the coordinate Kummer panels

Trperiod 1035–1157, step 7a. Given the coordinate inclusions of the Kummer
panels into `X`, the differences of the path columns at `j` and at `a` form
one map from a weight-zero panel. Its rational image is the kernel of
`torusTotal`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence MatrixApprox
open Matrix Function
open scoped Kronecker
open PeriodBounds MarkedSystems FormalFlags
open KummerPanel

variable {H : Hall} {h : ℕ}

/-- Project the weight-zero panel onto one of its coordinates. -/
private def powersEntry {L : Type} [DecidableEq L] [Fintype L] (j : L) :
    (Panel.powers 2 H L 0).Map (Panel.tate 2 H 0) where
  β := Matrix.single () j 1
  dR := Matrix.single () j 1
  ar _ _ _ := by
    simp only [Panel.tate, Panel.powers_toRail, HodgeSystem.powers_toRod,
      ArithmeticSystem.powers_tr, zpow_zero, _root_.map_one, Units.val_one,
      Matrix.one_mul, Matrix.mul_one]
  morph _ := isHom_of_intertwine _ (fun t ↦ by
    simp only [Panel.tate, Panel.powers_toRail, HodgeSystem.powers_fiber, neg_zero,
      Groups.MHS.step_action, Groups.hodgeChar_apply, zpow_zero, mul_one, one_smul,
      Matrix.mul_one, Matrix.one_mul])
  comm _ := by
    simp only [Panel.tate, Panel.powers_P, neg_zero, zpow_zero, _root_.map_one, Units.val_one,
      Matrix.one_mul, Matrix.mul_one, Matrix.map_single]

/-- Finitely many maps with rational de Rham matrices add up to one such map. -/
private theorem exists_sum_map {n m κ : Type} [DecidableEq n] [Fintype n]
    [DecidableEq m] [Fintype m] {P : Panel 2 H n} {Q : Panel 2 H m}
    (g : κ → P.Map Q) (hg : ∀ j, (g j).dR = (g j).β.map (algebraMap ℚ H.A))
    (s : Finset κ) :
    ∃ f : P.Map Q, f.β = ∑ j ∈ s, (g j).β ∧ f.dR = f.β.map (algebraMap ℚ H.A) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨f, hβ, hdR⟩ := ih
    refine ⟨g j + f, by simp [hβ, Finset.sum_insert hj], ?_⟩
    rw [Panel.Map.add_dR, Panel.Map.add_β, Matrix.map_add _ (map_add _), hg j, hdR]

/-- Present all path identifications by one map of panels. -/
theorem path_relations {y : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    (hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j))
    (a : Fin h) (X : Panel 2 H (Fin h × Fin 2))
    (incl : ∀ j : Fin h, ∃ f : (kummerPanel (hz j)).Map X,
      (∀ k l, f.β k l = if k = (j, l) then 1 else 0) ∧
      f.dR = f.β.map (algebraMap ℚ H.A)) :
    ∃ f : (Panel.powers 2 H (Fin h) 0).Map X, f.dR = f.β.map (algebraMap ℚ H.A) ∧
      (torusTotal h).mulVecLin.ker = f.β.mulVecLin.range := by
  choose ι hι hιdR using incl
  -- The path column of the `k`-th coordinate, placed in column `j`.
  let g (k j : Fin h) : (Panel.powers 2 H (Fin h) 0).Map X :=
    (ι k).comp ((unitMap (hz k)).comp (powersEntry j))
  have hgβ (k j : Fin h) (q : Fin h × Fin 2) (i : Fin h) :
      (g k j).β q i = if q = (k, 1) ∧ i = j then 1 else 0 := by
    simp only [g, Panel.Map.comp_β, unitMap, powersEntry, Matrix.mul_apply, hι, pathCol,
      Matrix.of_apply, Matrix.single_apply, Fin.sum_univ_two, Finset.univ_unique,
      Finset.sum_singleton]
    rcases q with ⟨q, l⟩
    fin_cases l <;> by_cases hq : q = k <;> by_cases hi : i = j <;> simp [hq, hi, @eq_comm _ j i]
  have hgdR (k j : Fin h) : (g k j).dR = (g k j).β.map (algebraMap ℚ H.A) := by
    simp only [g, Panel.Map.comp_dR, Panel.Map.comp_β, Matrix.map_mul, hιdR]
    congr 2
    · exact (map_pathCol _).symm
    · simp [powersEntry, Matrix.map_single]
  obtain ⟨f, hfβ, hfdR⟩ := exists_sum_map (fun j => g j j + -g a j)
    (fun j => by
      rw [Panel.Map.add_dR, Panel.Map.neg_dR, Panel.Map.add_β, Panel.Map.neg_β,
        Matrix.map_add _ (map_add _), Matrix.map_neg _ (map_neg _), hgdR, hgdR])
    Finset.univ
  refine ⟨f, hfdR, ?_⟩
  rw [Matrix.range_mulVecLin, (torus_boundary_kernel a).2]
  congr 2
  funext i q
  change _ = f.β q i
  symm
  have hx (k x : Fin h) : (if q = (k, 1) ∧ i = x then (1 : ℚ) else 0) =
      if i = x then (if q = (k, 1) then 1 else 0) else 0 := by
    by_cases hx : i = x <;> simp [hx]
  simp only [hfβ, Matrix.sum_apply, Panel.Map.add_β, Panel.Map.neg_β, Matrix.add_apply,
    Matrix.neg_apply, hgβ, Finset.sum_add_distrib, Finset.sum_neg_distrib, hx,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.sub_apply, Pi.single_apply]
  simp [sub_eq_add_neg]

end SectionConjecture.LogBound.PeriodFlags
