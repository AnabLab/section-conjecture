import SectionConjecture.LogBound.PlaneAnchor.Joins
import OAI.NumberTheory.Transcendence.Deep.Leading.Extract
import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps

/-!
# Regular projective differentials from affine period columns (C2.8)

Step C2.8 of the plan on issue #2721. On one marked fibre, a regular differential on the
complete curve agrees with the chosen affine representative after restriction to the affine
part. The cycles of the readings detect classes restricted from the complete family, so the
equality holds already on the complete curve. As the differential is regular, the matching
column of the period matrix lies in the first Hodge step.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies

namespace ProjectiveColumn

/-- The cycles dual to the marked basis detect the classes restricted along `j`: restriction
is injective on the complex Betti cohomology of the marked fibre. -/
theorem injective_restrict [Geo.Comparison]
    {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {X U : Cell (SchFT H.A)} {j : U ⟶ X} {m : Marking H n X 1}
    (C : Cycles j m) (s : H.Mark) :
    Function.Injective (Cell.pullB (Sp.pt (H.eval s)) ℂ 1 j) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  -- Read the marked basis at the point where the cycles are defined.
  let b : Basis n ℚ (X.HB (Sp.pt (H.eval s)) ℚ 1) := m.b s
  have dual (l k : n) : C.atCycle s l (Cell.pullB (Sp.pt (H.eval s)) ℂ 1 j
      (X.castB (Sp.pt (H.eval s)) 1 ℚ ℂ (b k))) = if k = l then 1 else 0 := C.dual s l k
  obtain ⟨c, hc⟩ := (cast_basis b).bijective_linearCombination.2 x
  rw [Fintype.linearCombination_apply] at hc
  have h0 (l : n) : c l = 0 := by
    have h := congrArg (C.atCycle s l) hx
    simpa only [← hc, map_sum, map_smul, Function.comp_apply, dual, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_zero] using h
  rw [← hc]
  exact Finset.sum_eq_zero fun l _ => by rw [h0, zero_smul]

end ProjectiveColumn

/-- A regular differential agreeing with the affine reading in cohomology
represents the chosen projective class and gives a first-step column. -/
theorem Realizes.projective_column [Geo.Comparison] [Geo.Extraction]
    {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {X U : Cell (SchFT H.A)} {j : U ⟶ X} {m : Marking H n X 1}
    {a : n → U.HN 1} {r : Readings j m a} {P : Panel 2 H n}
    (R : Realizes j m a r P) (s : H.Mark) (k : n)
    (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π]
    (v : Cell.Along (Cell.single Y) X (Sp.map (H.eval s))) (hv : v.IsCart)
    (i : (r.fib s).Y ⟶ Y) (sq : (r.fib s).v.Comm v (Cell.singleMap i) j)
    (η : Y.AlgForms.E 1)
    (restrict : Cell.pullD 1 (Cell.singleMap i) (Y.formsD 1 (Y.AlgForms.cl η)) =
      (r.fib s).Y.formsD 1 ((r.fib s).Y.AlgForms.cl (r.forms s k).ω)) :
    (Cell.single Y).fromN 1 (v.pullN 1 (R.basis k)) = Y.formsD 1 (Y.AlgForms.cl η) ∧
      (P.P s).val.col k ∈ (P.fiber s).F 1 := by
  have e := (r.fib s).h
  have he : (Cell.single Y).fromN 1 (v.pullN 1 (R.basis k)) =
      Y.formsD 1 (Y.AlgForms.cl η) := by
    apply (Cell.single Y).injective_period (RingHom.id ℂ) 1
    -- Descend the period of `η` to the marked fibre and compare after restriction along `j`.
    obtain ⟨x, hx⟩ := (hv.bijective_pullB ℂ 1 e).2
      ((Cell.single Y).period (RingHom.id ℂ) 1 (Y.formsD 1 (Y.AlgForms.cl η)))
    have hj : Cell.pullN 1 j (R.basis k) = a k := by rw [R.reps, r.restrict]
    have key : x = X.periodN (H.eval s) 1 (R.basis k) := by
      apply ProjectiveColumn.injective_restrict r.cycles s
      apply ((r.fib s).cart.bijective_pullB ℂ 1 e).1
      rw [← sq.pullB ℂ 1 e, hx, ← Cell.period_pullD, restrict,
        ← IteratedPeriods.periodN_pullN_vertical, hj, Cell.Along.pullB_periodN_complex]
      exact congrArg _ (r.forms s k).rep.symm
    rw [← hx, key, Cell.Along.pullB_periodN_complex]
  refine ⟨he, ?_⟩
  have := IsProjective.isQuasiProjective Y.π
  have hl := SFT.extendsLog_of_projective (RingHom.id ℂ) Y η
  have hF := Cell.period_mem_F (Cell.single Y) (RingHom.id ℂ) 1
    (hl.mem_FD (hl.cycle (RingHom.id ℂ)))
  have hm : FitsMHS (Sp.pt (H.eval s)) (m.b s) (P.fiber s) := R.frame.mhs s
  have hp : FitsPeriod (Sp.pt (H.eval s)) (m.b s) R.basis (P.P s) := R.frame.period s
  rw [(hm (RingHom.id ℂ) v e hv).2 1, Submodule.mem_comap, LinearMap.comp_apply,
    hp (RingHom.id ℂ) v e hv k, he]
  exact hF

end SectionConjecture.LogBound.PlaneTest
