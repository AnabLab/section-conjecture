import SectionConjecture.LogBound.TorusLevels.AssignedRows

/-!
# Extending the horizontal readings to every period polynomial

Trperiod 1050–1096. Choose the lifts of the conjugate rows using the
same horizontal translation as on the holomorphic rows. The resulting
identities are polynomial, so they also apply to the jet algebras.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres.PeriodMarking

noncomputable section

open MvPolynomial ShortTranslations Matrix
variable {h : ℕ} (e : Even h) (B : (Fin h → ℝ) ≃ₗ[ℝ] (Fin (h / 2) → ℂ))

private theorem relative_full (l : Fin (h / 2) → ℂ) (offset : Fin h → ℝ) (c : Fin h → ℂ)
    (hc : ∀ i, c (holomorphic e i) = B offset i - l i) :
    (relative e B l offset c).coord = affineEquiv c (periods_unit e B) := by
  change affineEquiv (fun j => if hj : j.val < h / 2 then
    B offset ⟨j.val, hj⟩ - l ⟨j.val, hj⟩ else c j) (periods_unit e B) = _
  apply congrArg (fun z => affineEquiv z (periods_unit e B))
  funext j
  split
  · rename_i hj
    exact (hc ⟨j.val, hj⟩).symm
  · rfl

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- Evaluate a marked polynomial after subtracting the base logarithm
in period coordinates. The argument can itself be a family of jets. -/
theorem aeval_affine_sub (v : Fin h → ℂ) (x : Fin h → R) (P : MvPolynomial (Fin h) ℂ) :
    aeval x (affineEquiv (-(periods e B *ᵥ v)) (periods_unit e B) P) =
      aeval (fun i => ∑ j, periods e B i j • (x j - algebraMap ℂ R (v j))) P := by
  have H : (aeval x).comp (affineEquiv (-(periods e B *ᵥ v)) (periods_unit e B)).toAlgHom =
      aeval (fun i => ∑ j, periods e B i j • (x j - algebraMap ℂ R (v j))) := by
    apply algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, affineEquiv_X, aeval_X]
    simp [affine, Matrix.mulVec, dotProduct, Algebra.smul_def, mul_add, Finset.sum_add_distrib,
      sub_eq_add_neg]
  exact DFunLike.congr_fun H P

end
end SectionConjecture.LogBound.JointPlan.Centres.PeriodMarking

namespace SectionConjecture.LogBound.MarkedLimits.BoxLogs

noncomputable section

open MvPolynomial Matrix JointPlan.Centres JointPlan.Centres.PeriodMarking

variable {g N M : ℕ} {B : Trace.Basis g} {reads : Trace.Space g → Trace.Space g → Prop}
  (logs : BoxLogs g N M B reads)

local notation "ev" => even_two_mul g
local notation "graded" => periods ev (fromBox B)

/-- The lower lifts giving the same base change on every generator.
At the torsion point the displacement has already removed the constant. -/
def lifts (B : Trace.Basis g) (v : Fin (2 * g) → ℂ) (b : Bool) : Fin (2 * g) → ℂ :=
  if b then 0 else -(periods (even_two_mul g) (fromBox B) *ᵥ v)

/-- Both identifications are of the whole polynomial automorphism,
before any specialisation to the relative logarithm. -/
theorem full_pair (v : Fin (2 * g) → ℂ)
    (hv : ∀ i, (graded *ᵥ v) (holomorphic ev i) = logFromBox (N • logs.rootLog) i) :
    let p := logs.paths (lifts B v)
    ∀ b : Bool, (p.marking ev b).coord =
      affineEquiv (lifts B v b) (periods_unit ev (fromBox B)) := by
  intro p b
  obtain ⟨hc, ha, hl, _, hlower, _⟩ := logs.spec B (lifts B v)
  change p.basis false = _ at hc
  change p.basis true = _ at ha
  change p.log false = _ at hl
  change p.lower = _ at hlower
  have ht := displacement_log (p.basis true) (p.log true) p.numerator p.nonzero p.period
  rw [ha] at ht
  unfold TorusSamples.Reserved.Paths.marking pair
  rw [hlower]
  cases b with
  | false =>
    rw [hc, hl]
    apply relative_full
    intro i
    simp [lifts, hv]
  | true =>
    rw [ha]
    apply relative_full
    intro i
    simp [lifts, ht]

/-- Use the same chart translations at every polynomial degree and
jet order. At the arc the logarithm is already translated. -/
theorem eval_pair (v : Fin (2 * g) → ℂ)
    (hv : ∀ i, (graded *ᵥ v) (holomorphic ev i) = logFromBox (N • logs.rootLog) i)
    {R : Type} [CommRing R] [Algebra ℂ R]
    (b : Bool) (x : Fin (2 * g) → R) (P : MvPolynomial (Fin (2 * g)) ℂ) :
    let p := logs.paths (lifts B v)
    let shift := if b then 0 else v
    aeval x ((p.marking ev b).coord P) =
      aeval (fun i => ∑ j, graded i j • (x j - algebraMap ℂ R (shift j))) P := by
  intro p shift
  have h : lifts B v b = -(graded *ᵥ shift) := by cases b <;> simp [lifts, shift]
  rw [full_pair logs v hv b, h]
  exact aeval_affine_sub ev (fromBox B) shift x P

end
end SectionConjecture.LogBound.MarkedLimits.BoxLogs
