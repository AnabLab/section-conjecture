import SectionConjecture.LogBound.MarkedLimits.HorizontalPeriods
import SectionConjecture.LogBound.MarkedLimits.AssignedPaths
import SectionConjecture.LogBound.TraceCharts.TargetEvaluation

/-!
# Read the assigned logarithms in the Lie algebra of the geometric target

Trperiod 1046–1089. Both logarithms are those of the chosen lifts.
Their projected values come from the same working box at the
embedding of the assigned path.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedLimits.SharedBox

noncomputable section

open SAV AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open AV Vertical Projection Projection.Geometry Counterexample.Coordinates
open JointPlan.Centres.PeriodMarking Matrix
open scoped MonObj

attribute [local instance] completedAlgebra pullbackGrpObj PathReadings.base

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
    {G : AbVar k} (P : Projector G p)

set_option maxHeartbeats 400000 in
/-- The Cartesian arrow on the actual abelian groups. The group law
on the geometric target is the one from the pullback adjunction. -/
def targetGroup : AGp.Cart (Sp.map P.incl) (model (target P)) (model P.A) where
  alg := TraceCharts.targetCart P
  additive := by
    intro R _ s t e x y
    subst t
    let f : (model (target P)).pt s → (Over.mk s.hom ⟶ (Over.pullback (ground P)).obj P.A.sch) :=
      ((model (target P)).evalOver s).symm
    have h (z : (model (target P)).pt s) :
        (model P.A).evalOver ((Sp.map P.incl).pt s)
          (((Over.mapPullbackAdj (ground P)).homEquiv _ _).symm (f z)) =
          AGp.cartRaw (model (target P)) (model P.A) (TraceCharts.targetCart P) rfl z := by
      apply AGp.pt.ext
      apply Scheme.pt.ext
      erw [AGp.evalOver_val, pullback_homEquiv_symm_left]
    have hm : f (x + y) = f x * f y := rfl
    rw [← h, ← h, ← h, hm, pullbackGrpObj_mul]
    rfl

variable [Algebra P.F ℂ] (ψ : k →ₐ[P.F] ℂ)

theorem at_ground : (Sp.map P.incl).pt (Sp.pt ψ.toRingHom) = base P.F ℂ := by
  rw [Sp.map_pt, Sp.toRingHom_pt]
  exact congrArg Sp.pt (RingHom.ext fun x => ψ.commutes x)

theorem at_point : (base k k).map ψ.toRingHom = Sp.pt ψ.toRingHom := by
  rw [Vertical.base, Sp.pt_map]
  exact congrArg Sp.pt (RingHom.ext fun _ => rfl)

variable (W : Vertical.Universal (target P) P.a)

local notation "s₀" => Sp.pt ψ.toRingHom
local notation "e₀" => at_ground P ψ

omit [Algebra P.F ℂ] in
/-- The full Lie frame has twice the dimension of the abelian target.
Use a frame adapted to the scalar Lie entries when they are specified. -/
theorem exists_frame (s : (Sp k).pt ℂ) :
    Nonempty (Module.Basis (Fin (2 * P.a)) k W.E.total.ratLie) := by
  have h := target_dim P
  rw [model_dimension] at h
  have hd : (model (target P)).dim = P.a := by exact_mod_cast h
  have hW : Module.finrank k W.E.total.ratLie = 2 * P.a :=
    (W.double s).trans (congrArg (2 * ·) hd)
  exact ⟨Module.finBasisOfFinrankEq k W.E.total.ratLie hW⟩

/-- Read the actual point at this embedding, before projection. -/
def pointAt : W.family.B k →+ W.E.total.pt s₀ :=
  W.E.total.map ψ.toRingHom (at_point P ψ)

set_option maxHeartbeats 400000 in
/-- The arithmetic projection of an assigned root is the projection
on complex points of the same geometric vector extension. -/
theorem over_project (X : W.family.B k) :
    (targetGroup P).pt e₀ (W.E.p.pt s₀ (pointAt P ψ W X)) =
      points P.A ℂ (P.A.map ψ (PathReadings.proj P W.family X)) := by
  let y := W.family.π k X
  have hy : W.E.p.pt (base k k) X = points (target P) k y :=
    ((points (target P) k).apply_symm_apply _).symm
  erw [pointAt, W.E.p.naturality, hy]
  apply AGp.pt.ext
  apply Scheme.pt.ext
  change (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ (Additive.toMul y).left) ≫
    pullback.fst P.A.sch.hom (ground P) =
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
        (Additive.toMul (PathReadings.arithmetic P y)).left
  rw [PathReadings.arithmetic_left, Category.assoc]

variable (c : PeriodBoxes.Coordinates P.A (2 * P.a))
    (v : Trace.Space P.a ≃ₗ[ℂ] (model P.A).Lie (base P.F ℂ))
    (D : Module.Basis (Fin (2 * P.a)) k W.E.total.ratLie)
    {N M : ℕ} {reads : Trace.Space P.a → Trace.Space P.a → Prop}

local notation "B₀" => (Classical.choose (PeriodBoxes.Coordinates.periods c v))
local notation "H₀" => (AGp.extendBasis s₀ D)
local notation "Ω" => omega c v (targetGroup P) e₀ W D
local notation "inv" => inverse c v (targetGroup P) e₀ W D
local notation "ev" => even_two_mul P.a
local notation "graded" => periods ev (fromBox B₀)

/-- The common and arc logarithms in the full algebraic Lie frame,
including the path numerator required on every lower marking. -/
def Horizontal (logs : BoxLogs P.a N M B₀ reads) (R T Y : W.family.B k) : Prop :=
    ∃ r t : W.E.total.Lie s₀,
      W.E.total.exp s₀ r = pointAt P ψ W R ∧
      W.E.total.exp s₀ (N • r) = pointAt P ψ W Y ∧
      W.E.total.exp s₀ t = pointAt P ψ W T ∧
      (targetGroup P).d e₀ (W.E.p.d s₀ r) = v logs.rootLog ∧
      (targetGroup P).d e₀ (W.E.p.d s₀ t) = v logs.arcLog ∧
      ∀ lower, let path := logs.path B₀ lower
        Ω *ᵥ (fun j => (path.numerator j : ℂ)) = M • (H₀).equivFun t ∧
        ∀ i : Fin (2 * P.a / 2),
          (graded *ᵥ (inv *ᵥ (H₀).equivFun (N • r))) (holomorphic ev i) = path.log false i ∧
          (graded *ᵥ (inv *ᵥ (H₀).equivFun t)) (holomorphic ev i) = path.log true i

set_option maxHeartbeats 400000 in
/-- Use the assigned root and torsion endpoint before selecting the lower
rows. The two exponential hypotheses are the first and last entries
of the assigned logarithm's values. The integer numerator is the one
in the actual path, even in the full algebraic Lie basis. -/
theorem horizontal_logs (logs : BoxLogs P.a N M B₀ reads)
    (R T Y : W.family.B k) (hR : N • R = Y) (hT : M • T = 0)
    (hr : (model P.A).exp (base P.F ℂ) (v logs.rootLog) =
      points P.A ℂ (P.A.map ψ (PathReadings.proj P W.family R)))
    (ht : (model P.A).exp (base P.F ℂ) (v logs.arcLog) =
      points P.A ℂ (P.A.map ψ (PathReadings.proj P W.family T))) :
    Horizontal P ψ W c v D logs R T Y := by
  obtain ⟨r, ⟨hr₁, hr₂⟩, _⟩ := exists_log v (targetGroup P) e₀ W
    (pointAt P ψ W R) logs.rootLog (hr.trans (over_project P ψ W R).symm)
  obtain ⟨t, ⟨ht₁, ht₂⟩, _⟩ := exists_log v (targetGroup P) e₀ W
    (pointAt P ψ W T) logs.arcLog (ht.trans (over_project P ψ W T).symm)
  unfold Horizontal
  refine ⟨r, t, hr₁, ?_, ht₁, hr₂, ht₂, ?_⟩
  · rw [map_nsmul, hr₁, ← map_nsmul, hR]
  intro lower path
  obtain ⟨_, hB, hc, ha, _, hm⟩ := logs.spec B₀ lower
  change path.basis true = fromBox B₀ at hB
  change path.log false = _ at hc
  change path.log true = _ at ha
  change path.multiple = M at hm
  constructor
  · apply torsion_numerator c v (targetGroup P) e₀ W D (pointAt P ψ W T)
      (by rw [← map_nsmul, hT, map_zero]) t ht₁ logs.arcLog ht₂
    have hperiod := path.period
    rw [hB, hm, ha] at hperiod
    exact hperiod
  intro i
  have hr₃ : (targetGroup P).d e₀ (W.E.p.d s₀ (N • r)) = v (N • logs.rootLog) := by
    rw [map_nsmul, map_nsmul, hr₂, map_nsmul]
  rw [hol_inverse, hol_inverse, hr₃, ht₂, v.symm_apply_apply, v.symm_apply_apply, hc, ha]
  exact ⟨rfl, rfl⟩

end
end SectionConjecture.LogBound.MarkedLimits.SharedBox
