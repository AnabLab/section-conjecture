import SectionConjecture.LogBound.PeriodFlags.JetKummerFlag
import SectionConjecture.LogBound.JointPlan.Centres.Lift.Marking

/-!
# The first Hodge index on the abelian polynomial power

In the ordered de Rham basis, precisely the first half of the
absolute coordinates have degree one. Strict signed multiplication
counts these factors, including in the presence of the boundary
coordinate of degree zero.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
open FlagInterpolation KummerPanel Matrix JointPlan.Centres

variable {H : Hall} {h d : ℕ} {A : Panel 2 H (Unit ⊕ Fin h)}
    {V : Panel 2 H (Request h d)}

/-- The boundary and the nonholomorphic letters have degree zero. -/
def holomorphicGrade (h : ℕ) : Unit ⊕ Fin h → ℤ :=
  Sum.elim (fun _ => 0) (fun i => if i.val < h / 2 then 1 else 0)

/-- Count the holomorphic variables of each monomial with multiplicity. -/
def firstGrade (ν : Request h d) : ℤ := (symmetricBidegree ν).1

private theorem productMatrix_first {m : ℕ} (ν : Request h (m + 1))
    (r : Request h m × (Unit ⊕ Fin h))
    (nz : (productMatrix h m).map (algebraMap ℚ ℂ) ν r ≠ 0) :
    firstGrade ν = firstGrade r.1 + holomorphicGrade h r.2 := by
  rcases r with ⟨μ, b | j⟩
  · have e : ν.exp = μ.exp := by
      by_contra hne
      exact nz (by simp [productMatrix, hne])
    simp [firstGrade, symmetricBidegree, holomorphicGrade, e]
  · have e : ν.exp = μ.exp + Pi.single j 1 := by
      by_contra hne
      exact nz (by simp [productMatrix, hne])
    have add (i : Fin h) :
        (if i.val < h / 2 then ν.exp i else 0) =
          (if i.val < h / 2 then μ.exp i else 0) +
            (Pi.single j (if j.val < h / 2 then 1 else 0) : Fin h → ℕ) i := by
      by_cases hi : i = j
      · subst i
        by_cases hj : j.val < h / 2 <;> simp [hj, e]
      · simp [e, hi]
    simp only [firstGrade, symmetricBidegree, add, Finset.sum_add_distrib, holomorphicGrade,
      Sum.elim_inr]
    by_cases hj : j.val < h / 2 <;> simp [hj]

private lemma eval_frame {I J : Type} (v : H.Mark) (M : Matrix I J ℚ) :
    (M.map (algebraMap ℚ H.A)).map (H.eval v) = M.map (algebraMap ℚ ℂ) := by
  rw [Matrix.map_map, ← RingHom.coe_comp,
    Subsingleton.elim ((H.eval v).comp (algebraMap ℚ H.A)) (algebraMap ℚ ℂ)]

set_option maxHeartbeats 400000 in
/-- The de Rham flag on the abelian symmetric power. -/
theorem PolynomialPower.holomorphic_drape (pow : PolynomialPower A d V) (v : H.Mark)
    (base : ∀ k, A.drape v k = std (holomorphicGrade h) k) (k : ℤ) :
    V.drape v k = std firstGrade k := by
  induction pow generalizing k with
  | zero =>
    rw [Panel.drape, Panel.powers_P, neg_zero, zpow_zero, map_one]
    ext x
    rw [mem_glSub, inv_inv, Units.val_one, Matrix.one_mulVec, mem_std]
    change x ∈ stepF (Request h 0 → ℂ) (-0) k ↔ _
    have deg (ν : Request h 0) : firstGrade ν = 0 := by
      have hle : (symmetricBidegree ν).1 ≤ ν.degree := by
        rw [← symmetricBidegree_weight]
        exact Nat.le_add_right _ _
      unfold firstGrade
      exact_mod_cast Nat.eq_zero_of_le_zero (hle.trans ν.degree_le)
    simp only [stepF, neg_zero, deg]
    split
    · exact ⟨fun _ _ h => by omega, fun _ => trivial⟩
    · rw [Submodule.mem_bot]
      exact ⟨fun e i _ => congrFun e i, fun f => funext fun i => f i (by omega)⟩
  | @succ m P Q prev f epi betti dr ih =>
    have onto : Function.Surjective ((productMatrix h m).map (algebraMap ℚ ℂ)).mulVec := by
      rw [← betti]
      exact (Matrix.surjective_mulVec_map_iff ..).mpr epi
    have e := f.strict v k
    rw [dr, eval_frame, (mat_range_eq_top _).mpr onto, top_inf_eq] at e
    have tens : (P.tensor A).drape v k = std
        (fun r : Request h m × (Unit ⊕ Fin h) =>
          firstGrade r.1 + holomorphicGrade h r.2) k := by
      have hp : P.drape v = std firstGrade := funext ih
      have hb : A.drape v = std (holomorphicGrade h) := funext base
      rw [Panel.tensor_drape, hp, hb]
      exact congrFun (tensor_std (k := ℂ) (fun ν : Request h m => firstGrade ν)
        (holomorphicGrade h)) k
    rw [← e, tens]
    exact map_std_of_surjective _ _ _ onto productMatrix_first k

end SectionConjecture.LogBound.PeriodFlags
