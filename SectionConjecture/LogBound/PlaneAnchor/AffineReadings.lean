import SectionConjecture.LogBound.PlaneAnchor.Joins
import OAI.NumberTheory.Transcendence.Geo.Log.SecInto
import OAI.NumberTheory.Transcendence.Deep.Leading.DlogD

/-!
# Unit test for the period matrix on one affine fibre

C2, steps 3–7 of the plan on issue #2721 (issue #3328). Let `r` be the readings of lifted
classes on a complete curve `X` along an open part `U`, and let `s` be a mark whose fibre is
affine. If the classes of the chosen forms on that one fibre are linearly independent, then the
period matrix of `r` at `s` is a unit.

A vector in the kernel of the matrix gives a combination of the periods of the lifted classes on
which all lifted cycles vanish. The cycles are dual to the marked Betti basis of `X`, so this
combination is zero (`AffineReadings.eq_zero_of_atCycle`). Restricted to the affine fibre it is
the period of the same combination of the chosen forms. The period map of the fibre is injective,
and so is the map from global closed forms modulo exact forms to algebraic de Rham cohomology,
since the fibre is smooth and affine (`AffineReadings.formsD_injective`).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry CategoryTheory Opposite Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo

/-- On a smooth affine complex scheme the cohomology of the complex of global algebraic forms
injects into algebraic de Rham cohomology. -/
theorem AffineReadings.formsD_injective [Comparison] (Y : SchFT ℂ) [Smooth Y.π] [IsAffine Y.X]
    (i : ℤ) : Function.Injective (Y.formsD i) := by
  have q : ((dRforms ℂ).app (op Y)).Qiso := by
    rw [dRforms, Cx.NatX.comp_app]
    exact (qiso_dRunit (RingHom.id ℂ) Y).comp (Ninto_qiso_affine Y)
  intro x y h
  have e := congrArg (Cell.singleD i Y) h
  rw [SFT.singleD_formsD, SFT.singleD_formsD] at e
  exact (q i).injective e

/-- A Betti class on the complete curve is zero if all lifted cycles vanish on its restriction. -/
theorem AffineReadings.eq_zero_of_atCycle [Comparison]
    {H : Hall} {X U : Cell (SchFT H.A)} {n : Type} [Fintype n] [DecidableEq n]
    {j : U ⟶ X} {m : Marking H n X 1} (C : Cycles j m) (s : H.Mark)
    (z : X.HB (Sp.pt (H.eval s)) ℂ 1)
    (hz : ∀ i, C.atCycle s i (Cell.pullB (Sp.pt (H.eval s)) ℂ 1 j z) = 0) : z = 0 := by
  let b₀ : Basis n ℚ (X.HB (Sp.pt (H.eval s)) ℚ 1) := m.b s
  obtain ⟨b, hb⟩ : FormsBasis ℂ (X.castB (Sp.pt (H.eval s)) 1 ℚ ℂ ∘ b₀) := cast_basis b₀
  have e (i : n) : (C.atCycle s i).comp (Cell.pullB (Sp.pt (H.eval s)) ℂ 1 j) = b.coord i := by
    refine b.ext fun k => Eq.trans ?_ ((C.dual s i k).trans ?_)
    · exact congrArg (fun x => C.atCycle s i (Cell.pullB (Sp.pt (H.eval s)) ℂ 1 j x))
        (congrFun hb k)
    · rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  exact b.forall_coord_eq_zero_iff.mp fun i => by rw [← e i]; exact hz i

/-- A combination of classes on the complete curve has zero period if the same combination of
the columns of period entries is zero. -/
theorem AffineReadings.sum_periodN_eq_zero [Comparison]
    {H : Hall} {X U : Cell (SchFT H.A)} {n : Type} [Fintype n] [DecidableEq n]
    {j : U ⟶ X} {m : Marking H n X 1} {a : n → U.HN 1} {C : Cycles j m} {s : H.Mark}
    (F : Fibre j m C s) (w : ∀ k, FormAt j m a C F k) (z : n → X.HN 1)
    (hz : ∀ k, Cell.pullN 1 j (z k) = a k) (c : n → ℂ)
    (hc : ∀ i, ∑ k, c k * value j m a C F (w k) i = 0) :
    ∑ k, c k • X.periodN (H.eval s) 1 (z k) = 0 := by
  refine eq_zero_of_atCycle C s _ fun i => ?_
  simp only [map_sum, map_smul]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (hc i)
  rw [before_basis j m a C F (w k) (z k) (hz k) i, smul_eq_mul]

/-- The period of a class on the complete curve restricts on the affine fibre to the period of
the chosen form. -/
theorem AffineReadings.pullB_periodN [Comparison]
    {H : Hall} {X U : Cell (SchFT H.A)} {n : Type} [Fintype n] [DecidableEq n]
    {j : U ⟶ X} {m : Marking H n X 1} {a : n → U.HN 1} {C : Cycles j m} {s : H.Mark}
    (F : Fibre j m C s) {k : n} (w : FormAt j m a C F k) (z : X.HN 1)
    (hz : Cell.pullN 1 j z = a k) :
    F.v.pullB ℂ 1 F.h (Cell.pullB (Sp.pt (H.eval s)) ℂ 1 j (X.periodN (H.eval s) 1 z)) =
      (Cell.single F.Y).period (RingHom.id ℂ) 1
        (F.Y.formsD 1 (((NΓ ℂ).obj (op F.Y)).cl w.ω)) := by
  rw [← IteratedPeriods.periodN_pullN_vertical, hz]
  refine (Cell.Along.pullB_periodN_complex F.v (a k)).trans ?_
  rw [w.rep]

/-- A relation between the periods on the complete curve gives the same relation between the
classes of the chosen forms on a smooth affine fibre. -/
theorem AffineReadings.sum_cl_eq_zero [Comparison]
    {H : Hall} {X U : Cell (SchFT H.A)} {n : Type} [Fintype n] [DecidableEq n]
    {j : U ⟶ X} {m : Marking H n X 1} {a : n → U.HN 1} {C : Cycles j m} {s : H.Mark}
    (F : Fibre j m C s) [IsAffine F.Y.X] (w : ∀ k, FormAt j m a C F k) (z : n → X.HN 1)
    (hz : ∀ k, Cell.pullN 1 j (z k) = a k) (c : n → ℂ)
    (hc : ∑ k, c k • X.periodN (H.eval s) 1 (z k) = 0) :
    ∑ k, c k • ((NΓ ℂ).obj (op F.Y)).cl (w k).ω = 0 := by
  let := F.smooth
  apply formsD_injective F.Y 1
  apply (Cell.single F.Y).injective_period (RingHom.id ℂ) 1
  have e := congrArg (fun z => F.v.pullB ℂ 1 F.h (Cell.pullB (Sp.pt (H.eval s)) ℂ 1 j z)) hc
  simp only [map_sum, map_smul, map_zero, fun k => pullB_periodN F (w k) (z k) (hz k)] at e
  simp only [map_sum, map_smul, map_zero]
  exact e

/-- Independence on the one smooth affine complex fibre suffices for
the unit test on the complete curve. No frame of its de Rham bundle
and no affine base change theorem over the parameter ring are assumed. -/
theorem Readings.isUnit_of_affine [Comparison]
    {H : Hall} {X U : Cell (SchFT H.A)} {n : Type} [Fintype n] [DecidableEq n]
    (j : U ⟶ X) (m : Marking H n X 1) (a : n → U.HN 1)
    (r : Readings j m a) (s : H.Mark) [IsAffine (r.fib s).Y.X]
    (hi : LinearIndependent ℂ fun k =>
      ((NΓ ℂ).obj (op (r.fib s).Y)).cl (r.forms s k).ω) :
    IsUnit (r.matrix j m a s) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin (r.matrix j m a s))).mpr fun c hc => ?_
  have hc' (i : n) : ∑ k, c k * value j m a r.cycles (r.fib s) (r.forms s k) i = 0 :=
    (Finset.sum_congr rfl fun k _ => mul_comm _ _).trans (congrFun hc i)
  have hz := AffineReadings.sum_periodN_eq_zero (r.fib s) (r.forms s) r.lift r.restrict c hc'
  exact funext (Fintype.linearIndependent_iff.mp hi c
    (AffineReadings.sum_cl_eq_zero (r.fib s) (r.forms s) r.lift r.restrict c hz))

end SectionConjecture.LogBound.PlaneTest
