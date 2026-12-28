import SectionConjecture.LogBound.SeedEstimates.PreparedJetSystem

/-!
# The rational equations and output of the marked columns

The moving columns give all integral solutions of the original rational
equations in the adjusted basis. On those columns the polynomial and
coefficient coordinates have one common rational scale.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Matrix JointPlan.Centres PeriodFlags Transport RationalRead

attribute [local instance] Clarity.holds

variable {h d R : ℕ}

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)}
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)}

/-- The part of the marking needed to read the moving flags. The same
calculation works before and after applying the common Tate twist. -/
structure DisplayColumns (p : CentralPlan ok D Y F s) where
  a : p.ArithmeticMarking
  m : ℕ
  n : ℕ
  hm : 0 < m
  W : FI
  b : Module.Basis W.α ℤ (a.adjusted m n)
  marker : W.α → ℝ
  u : Restriction W h d R
  allowed : u.U = (a.clear.equations.rangeRestrict.comp (a.adjusted m n).subtype).ker.map
    b.equivFun.toLinearMap
  reads : ∀ x : (a.clear.equations.rangeRestrict.comp (a.adjusted m n).subtype).ker,
    ∃ y : u.U, y.val = b.equivFun x.val ∧ (m : ℤ) • u.read y = a.clear.columns x.val.val
  cold : ColdCoordinates p (a.rationalColumns b)

/-- Forget the transport and weight bounds when only the two tapes are used. -/
def PreparedJet.displayColumns {H : Hall}
    {U : Panel 2 H (Request h d)} {V : Panel 2 H (Request h (R - 1))} {r : Pass D.1 H}
    {p : CentralPlan ok D ((jetSum (R := R) U V).pull r) F s}
    {j : ℕ} (a : PreparedJet p j) : DisplayColumns p :=
  ⟨a.a, a.m, a.n, a.hm, a.W, a.b, a.marker, a.u, a.allowed, a.reads, a.cold⟩

namespace DisplayColumns

private lemma moving_lift {W : FI} {u : Restriction W h d R}
    (b : u.Basis) (y : JointPlan.Centres.Source u.forgotten h d R → ℤ) :
    b.moving *ᵥ y = (b.lift y).val :=
  LinearMap.toMatrix'_mulVec (u.U.subtype.comp b.lift.toLinearMap) y

variable {p : CentralPlan ok D Y F s} (d₀ : DisplayColumns p)

set_option maxHeartbeats 400000 in
private lemma columns_apply (x : d₀.W.α → ℤ) :
    d₀.a.rationalColumns d₀.b *ᵥ (fun i => (x i : ℚ)) =
      fromFrame d₀.a.frame (d₀.b.equivFun.symm x).val := by
  have hx : integralColumns d₀.b *ᵥ x = (d₀.b.equivFun.symm x).val := by
    rw [integralColumns_eq]
    exact LinearMap.toMatrix'_mulVec _ _
  rw [CentralPlan.ArithmeticMarking.rationalColumns, ← Matrix.mulVec_mulVec, ← hx]
  exact congrArg d₀.a.frame.val.mulVec
    (funext ((algebraMap ℤ ℚ).map_mulVec (integralColumns d₀.b) x)).symm

set_option maxHeartbeats 400000 in
private lemma allowed_iff (x : d₀.W.α → ℤ) :
    x ∈ d₀.u.U ↔ d₀.b.equivFun.symm x ∈
      (d₀.a.clear.equations.rangeRestrict.comp (d₀.a.adjusted d₀.m d₀.n).subtype).ker := by
  rw [d₀.allowed, Submodule.mem_map_equiv]

set_option maxHeartbeats 400000 in
/-- The integral kernel consists exactly of the moving columns in this splitting. -/
theorem test_columns (b : d₀.u.Basis) (x : d₀.W.α → ℤ) :
    (p.read.test * d₀.a.rationalColumns d₀.b) *ᵥ (fun i => (x i : ℚ)) = 0 ↔
      ∃ y : JointPlan.Centres.Source d₀.u.forgotten h d R → ℤ, b.moving *ᵥ y = x := by
  have test : (p.read.test * d₀.a.rationalColumns d₀.b) *ᵥ (fun i => (x i : ℚ)) = 0 ↔
      x ∈ d₀.u.U := by
    rw [← Matrix.mulVec_mulVec, d₀.columns_apply, d₀.allowed_iff]
    change fromFrame d₀.a.frame (d₀.b.equivFun.symm x).val ∈ p.read.space ↔
      (d₀.b.equivFun.symm x).val ∈ d₀.a.clear.equations.rangeRestrict.ker
    rw [LinearMap.ker_rangeRestrict, d₀.a.clear.allowed]
  rw [test]
  constructor
  · intro hx
    refine ⟨b.lift.symm ⟨x, hx⟩, ?_⟩
    rw [moving_lift, LinearEquiv.apply_symm_apply]
  · rintro ⟨y, rfl⟩
    rw [moving_lift]
    exact (b.lift y).property

set_option maxHeartbeats 400000 in
private lemma columns_read (x : d₀.u.U) :
    d₀.a.clear.columns (d₀.b.equivFun.symm x.val).val = (d₀.m : ℤ) • d₀.u.read x := by
  have hx := (d₀.allowed_iff x.val).mp x.property
  obtain ⟨w, hw, eq⟩ := d₀.reads ⟨_, hx⟩
  have ew : w = x := Subtype.ext (hw.trans (d₀.b.equivFun.apply_symm_apply x.val))
  subst w
  exact eq.symm

set_option maxHeartbeats 400000 in
/-- The same ratio of the lattice adjustment to the clearing denominator
multiplies every retained coordinate, including the duplicate coefficients. -/
theorem out_columns (b : d₀.u.Basis) (y : JointPlan.Centres.Source d₀.u.forgotten h d R → ℤ) :
    (p.read.out * d₀.a.rationalColumns d₀.b) *ᵥ
        (fun i => ((b.moving *ᵥ y) i : ℚ)) =
      fun i => ((d₀.a.clear.d : ℚ)⁻¹ * (d₀.m : ℚ)) * (y (.inr i) : ℚ) := by
  rw [moving_lift, ← Matrix.mulVec_mulVec, d₀.columns_apply]
  have hc := d₀.a.clear.out (d₀.b.equivFun.symm (b.lift y).val).val
  rw [d₀.columns_read (b.lift y), map_zsmul] at hc
  have hd : (d₀.a.clear.d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr d₀.a.clear.ne
  funext i
  have hi := congrFun hc i
  change (d₀.m : ℤ) • (d₀.u.read (b.lift y) i : ℚ) =
    d₀.a.clear.d • (p.read.out *ᵥ fromFrame d₀.a.frame
      (d₀.b.equivFun.symm (b.lift y).val).val) i at hi
  simp only [b.read, zsmul_eq_mul, Int.cast_natCast] at hi
  rw [mul_assoc, hi, inv_mul_cancel_left₀ hd]

end DisplayColumns

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
