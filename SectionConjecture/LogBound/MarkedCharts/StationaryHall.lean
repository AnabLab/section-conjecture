import SectionConjecture.LogBound.MarkedCharts.ChartHall

/-!
# The hall on the rational chart before adding a moving coordinate

For the ordinary Kummer panels the ring is the chart ring itself. Apply the
geometric integrality result for a moving chart to the affine line over it.
Its constant polynomials still inject after every field extension.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.RationalChart

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Polynomial
open scoped TensorProduct

variable {k E : Type} [Field k] [CharZero k] [CommRing E] {g : ℕ}
  {f : MvPolynomial (Fin g) k →+* E} (A : RationalChart f)

/-- Add a free coordinate, with zero section, without shrinking the chart. -/
private def cylinder : MovingChart A (RingHom.id E[X]) (evalRingHom 0) where
  R := A.R[X]
  param := Algebra.id _
  etale := inferInstance
  incl := mapRingHom A.incl
  inj := map_injective _ A.inj
  comm _ := rfl
  baseChange := by
    let := (mapRingHom A.incl).toAlgebra
    refine ⟨Algebra.TensorProduct.rid A.R[X] E[X] E[X], fun a b => ?_⟩
    change b • a = a * mapRingHom A.incl b
    rw [Algebra.smul_def, mul_comm]
    rfl
  ev := evalRingHom 0
  zero := rfl
  section_eq := by
    ext z <;> simp

/-- The number field of the chart acts through its given parameters. -/
@[instance_reducible]
def chartAlg (σ : k →+* ℂ) : Algebra (A.field σ) A.R :=
  letI := A.param
  ((algebraMap (MvPolynomial (Fin g) A.F) A.R).comp
    (MvPolynomial.C.comp
      (IntermediateField.equivMap A.F σ.toRatAlgHom).symm.toAlgHom.toRingHom)).toAlgebra

theorem smooth_chartAlg (σ : k →+* ℂ) :
    letI := A.chartAlg σ
    Algebra.Smooth (A.field σ) A.R := by
  let := A.param
  let := A.chartAlg σ
  refine RingHom.smooth_algebraMap.mp (RingHom.Smooth.stableUnderComposition _ _ ?_
    ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp
      (RingHom.etale_algebraMap.mpr A.param_etale)).2)
  refine RingHom.Smooth.stableUnderComposition _ _ ?_
    (show (MvPolynomial.C : A.F →+* MvPolynomial (Fin g) A.F).Smooth from
      RingHom.smooth_algebraMap.mpr inferInstance)
  exact ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp
    (RingHom.Etale.of_bijective
      (IntermediateField.equivMap A.F σ.toRatAlgHom).symm.bijective)).2

theorem geometric_chartAlg [IsAlgClosed k] [IsDomain E] (σ : k →+* ℂ) :
    letI := A.chartAlg σ
    ∀ (K : Type) [Field K] [Algebra (A.field σ) K], IsDomain (A.R ⊗[A.field σ] K) := by
  let := A.chartAlg σ
  let := A.cylinder.hallAlg σ
  intro K _ _
  let : Algebra k E[X] := (C.comp (f.comp MvPolynomial.C)).toAlgebra
  have := A.cylinder.geo σ (fun Ω _ _ => isDomain_tensor_of_isAlgClosed Ω) K
  let u : A.R →ₐ[A.field σ] A.cylinder.R := ⟨(C : A.R →+* A.R[X]), fun _ => rfl⟩
  let v := Algebra.TensorProduct.map u (AlgHom.id (A.field σ) K)
  exact Function.Injective.isDomain v.toRingHom
    (Module.Flat.rTensor_preserves_injective_linearMap (M := K) u.toLinearMap C_injective)

/-- Keep the actual chart ring and the complex point obtained by restricting
the given evaluation. In particular the hall uses no auxiliary coordinate. -/
def stationary [IsAlgClosed k] [IsDomain E] (σ : k →+* ℂ)
    (χ : E →+* k) (hχ : ∀ t : k, χ (f (MvPolynomial.C t)) = t) : Hall :=
  letI := A.param
  letI := A.chartAlg σ
  haveI := A.smooth_chartAlg σ
  letI := ((algebraMap (A.field σ) A.R).comp (algebraMap ℚ (A.field σ))).toAlgebra
  { E := A.field σ
    A := A.R
    geometric := A.geometric_chartAlg σ
    a := ⟨(σ.comp χ).comp A.incl, fun r => by
      let e := IntermediateField.equivMap A.F σ.toRatAlgHom
      change σ (χ (A.incl (algebraMap (MvPolynomial (Fin g) A.F) A.R
        (MvPolynomial.C (e.symm r))))) = _
      rw [A.incl_algebraMap, MvPolynomial.map_C, hχ]
      exact congrArg Subtype.val (e.apply_symm_apply r)⟩ }

end SectionConjecture.LogBound.MarkedCharts.RationalChart
