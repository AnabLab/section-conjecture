import SectionConjecture.LogBound.CurveAnchor.HomComparison
import SectionConjecture.LogBound.CurveAnchor.HomTransport
import SectionConjecture.LogBound.CurveAnchor.HomInertia

/-!
# A single rational quotient on each marked ray

Choose both shifts by comparison with the prescribed Kummer logarithm.
The same rational matrix then works for inertia and for every arithmetic
route between any two of these rays.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor.Legendre

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Coefficients LegendreFamily Matrix Filter PeriodLemmas.Kummer KummerPanel
open scoped unitInterval Topology Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {V : Panel 2 (line E).H Ix}
    {D U : Hall} {e : Edge D.A U.A} {f g : Pass U (line E).H} {s t : D.Pt}

local notation "ι" => algebraMap ℚ ℚ_[2]
local notation "j" => algebraMap ℚ ℂ

/-- The two changes and their comparison on an arbitrary marked ray. -/
structure RayQuotient (F : Frame V) (C : Coordinate e f) (C' : Coordinate e g)
    (a : MarkedRay U e s.toRingHom) (z : ℂ) where
  A : GL Ix ℚ
  B : GL Ix ℚ
  log : ℂ
  first : Complex.exp log = s (e.base C.u)
  second : Complex.exp (log + z) = s (e.base C'.u)
  left : F.A.Changes a f (C.value a) log A
  right : F.A.Changes a g (C'.value a) (log + z) B
  cmp : Tendsto (fun i => (projection F.N A B).map j *
    (action (V.P (f.lift (a.lift i))) (V.P (g.lift (a.lift i)))).val)
    (𝓝[>] 0) (𝓝 ((periodGL z).val * tracePair (-num 0)))

private lemma product_formula (C : Coordinate e f) (a : MarkedRay U e s.toRingHom) :
    ∀ᶠ i in 𝓝[>] (0 : I), coord (f.lift (a.lift i)) = a.ray.point i e.t * C.value a i := by
  filter_upwards [self_mem_nhdsWithin] with i hi
  rw [Coordinate.value, ← map_mul, a.loc i hi, RingHom.comp_apply, C.product,
    coord, f.eval_lift, RingHom.comp_apply]

/-- Choose the two shifts together, with any prescribed logarithm of
the face ratio. The first multiplier can use any branch. -/
theorem rayQuotient (F : Frame V) (C : Coordinate e f) (C' : Coordinate e g)
    (y : D.Aˣ) (hu : e.base C'.u = e.base C.u * y)
    (a : MarkedRay U e s.toRingHom) (z : ℂ) (hz : Complex.exp z = s y) :
    Nonempty (RayQuotient F C C' a z) := by
  let c := Complex.log (s (e.base C.u))
  have h : Complex.exp c = s (e.base C.u) :=
    Complex.exp_log ((C.unit.map e.base).map s).ne_zero
  have h' : Complex.exp (c + z) = s (e.base C'.u) := by
    rw [Complex.exp_add, h, hz, hu, map_mul]
  obtain ⟨A,B,u,v,H⟩ := compare F a f g (C.value a) (C'.value a) c z
    (C.value_cont a) (C'.value_cont a) ((C.value_zero a).trans h.symm)
    ((C'.value_zero a).trans h'.symm) (product_formula C a) (product_formula C' a)
  exact ⟨⟨A,B,c,h,h',u,v,F.comparison A B (fun i => V.P (f.lift (a.lift i)))
    (fun i => V.P (g.lift (a.lift i))) z H⟩⟩

namespace RayQuotient

variable {F : Frame V} {C : Coordinate e f} {C' : Coordinate e g}
    {a : MarkedRay U e s.toRingHom} {b : MarkedRay U e t.toRingHom} {z w : ℂ}
    (P : RayQuotient F C C' a z)

/-- The rational matrix used at the marked ray. -/
def β : Matrix Ix PairIx ℚ := projection F.N P.A P.B

theorem onto : Function.Surjective P.β.mulVec := F.onto P.A P.B

variable [Current]

theorem turn (R : Operator ℚ)
    (hr : (action ((V.toArithmeticSystem.pull f).tr _ _ a.inertia)
      ((V.toArithmeticSystem.pull g).tr _ _ a.inertia)).val = R.map ι) :
    P.β * R = P.β ∧ ∀ k : ℕ, (LinearMap.ker ((R.map j - 1)^k).mulVecLin).map
      (P.β.map j).mulVecLin ≤ kW ((k : ℤ) - 1) :=
  F.turn C C' a P.first P.second P.left P.right R hr

theorem ar (Q : RayQuotient F C C' b w) (le : E ≤ D.E)
    (y : D.Aˣ) (hu : e.base C'.u = e.base C.u * y)
    (hz : Complex.exp z = s y) (hw : Complex.exp w = t y) (r : D.Route s t) :
    let χ : ℚ_[2] := (((scale 2 r)⁻¹ : ℤ_[2]ˣ) : ℤ_[2])
    !![χ, 0; -χ * (shift 2 y z w r : ℚ_[2]), 1] * P.β.map ι =
      Q.β.map ι * (action ((V.toArithmeticSystem.pull f).tr _ _ (a.up b r))
        ((V.toArithmeticSystem.pull g).tr _ _ (a.up b r))).val :=
  arithmetic le F C C' y hu a b P.first Q.first hz hw P.left Q.left P.right Q.right r

end RayQuotient
end SectionConjecture.LogBound.CurveAnchor.Legendre
