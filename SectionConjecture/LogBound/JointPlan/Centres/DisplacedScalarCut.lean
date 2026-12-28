import SectionConjecture.LogBound.JointPlan.Centres.DisplacedScalar
import SectionConjecture.LogBound.JointPlan.Centres.CopiedCut
import SectionConjecture.LogBound.JointPlan.Centres.EffectCut

/-!
# Reading the displaced equation from the common scalar tape

The full correction at the largest order solves every smaller jet.
The physical equation uses the displaced Lie slots and the original
time corrections throughout.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open MarkedWires Equations.Jet FactorialColumns FlagInterpolation Matrix
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData (Restriction.systems W h d R I X O).shape H} {arc : Bool}
    (b : Location A arc) {i j : Fin R}

local notation "L" => LongScalar (Restriction.systems W h d R I X O)

theorem cut_physicalColumn (hij : i.val ≤ j.val) (pt : A.jets.pointVariables.α → ℂ) (a : L) :
    Ambient.cutJoint hij (physicalColumn b j pt a) = physicalColumn b i pt a := by
  rcases a with ((g | g) | ⟨⟩ | g | g | g) <;> simp only [physicalColumn]
  · exact map_zero _
  · cases arc <;> simp [Location.displacedEquation, A.jets.cut_timeCorrection hij,
      JetArc.cut_polynomialColumn]
  · rw [JetArc.constantColumn, JetArc.constantColumn, JetArc.cut_pointColumn, AlgHom.commutes]
  · unfold Location.displacedInput
    rw [map_smul]
    cases A.jets.inputColumns g <;>
      simp only [JetArc.cut_polynomialColumn, JetArc.cut_timePower]
  · exact b.cut_negative hij g
  · exact map_zero _

theorem cut_physicalJoint (hij : i.val ≤ j.val) (pt : A.jets.pointVariables.α → ℂ)
    (v : L → ℂ) :
    Ambient.cutJoint hij (physicalJoint b j pt v) = physicalJoint b i pt v := by
  simp only [physicalJoint, Fintype.linearCombination_apply, map_sum, map_smul,
    cut_physicalColumn b hij]

variable (τ : ℂˣ) (y : A.outputVariables.α → ℂˣ) (Y : A.outputVariables.α → ℂ)
    (u f : A.outputVariables.α)

local notation "T" => torusAt b τ y Y u f

private theorem cut_physical_ramp (hij : i.val ≤ j.val) :
    Ambient.cut (Nat.succ_le_succ hij) ((T).ramp j).val = ((T).ramp i).val :=
  cut_rampAt (Nat.succ_le_succ hij) y u f R

theorem cut_displacedMultiplier (hij : i.val ≤ j.val) (μ : Request h d) :
    Ambient.cut (Nat.succ_le_succ hij) (displacedMultiplier b j τ y Y u f μ) =
      displacedMultiplier b i τ y Y u f μ := by
  rw [displacedMultiplier, displacedMultiplier, map_mul, cut_physical_ramp b τ y Y u f hij,
    A.cut_includeJet hij, JetArc.cut_polynomialColumn]

/-- The entire uncut scalar equation, with the endpoint polynomial
on the independent copy and with the output added once. -/
def physicalScalarJet (i : Fin R) (v : L → ℂ) :
    Ambient.Space ℂ A.outputVariables.α (i.val + 1) :=
  outJet T i (scalarIn v) +
    (((T).ramp i).val * A.includeJet i (physicalJoint b i (pointValues A y) v) +
      ∑ μ : Request h d, displacedMultiplier b i τ y Y u f μ *
        (T).outputChange i (Ambient.taylor (i.val + 1) (T).output
          (endpointPolynomial A μ (scalarIn v))))

set_option maxHeartbeats 400000 in
theorem outJet_displacedScalarCorrection (i : Fin R) (v : L → ℂ) :
    outJet T i (scalarIn (v + scalarPure (displacedScalarCorrection b i τ y Y u f v))) =
      physicalScalarJet b τ y Y u f i v := by
  rw [map_add, scalarIn_pure, map_add, displacedScalarCorrection_apply, scalarJetLift,
    map_add, map_add, outJet_outJetSection, map_sum, map_sum, physicalScalarJet]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  exact outJet_readPoly_mul T i (displacedMultiplier b i τ y Y u f μ)
    (endpointPolynomial A μ (scalarIn v)) (endpointPolynomial_degree A μ _)

set_option maxHeartbeats 400000 in
/-- In the logarithmic chart the copy is the product of the marked
Lie polynomial with the Taylor jet of the full endpoint input. -/
theorem physicalScalarJet_log (i : Fin R) (v : L → ℂ) :
    ((T).outputChange i).symm (physicalScalarJet b τ y Y u f i v) =
      Ambient.taylor (i.val + 1) Y (Extension.out A (Param.output (scalarIn v))) +
        (normalizedJoint A i τ y u f (physicalJoint b i (pointValues A y) v) +
          ∑ μ : Request h d, logTaylor i.val τ y (sharedPolynomial A u f (liePolynomial A μ)) *
            Ambient.taylor (i.val + 1) Y (endpointPolynomial A μ (scalarIn v))) := by
  have ho : outJet T i (scalarIn v) = (T).outputChange i
      (Ambient.taylor (i.val + 1) Y (Extension.out A (Param.output (scalarIn v)))) := rfl
  rw [physicalScalarJet, ho, map_add, AlgEquiv.symm_apply_apply, map_add, map_sum]
  refine congrArg (_ + ·) (congrArg ((normalizedJoint A i τ y u f
    (physicalJoint b i (pointValues A y) v)) + ·) ?_)
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_mul, displacedMultiplier_log, AlgEquiv.symm_apply_apply] <;> rfl

set_option maxHeartbeats 400000 in
theorem cut_physicalScalarJet (hij : i.val ≤ j.val) (v : L → ℂ) :
    Ambient.cut (Nat.succ_le_succ hij) (physicalScalarJet b τ y Y u f j v) =
      physicalScalarJet b τ y Y u f i v := by
  let U := fun l : Fin R => rampAt y u f R (l.val + 1)
  rw [physicalScalarJet, physicalScalarJet, map_add, map_add, map_mul,
    cut_physical_ramp b τ y Y u f hij, A.cut_includeJet hij, cut_physicalJoint b hij,
    map_sum]
  have ho (l : Fin R) (q : Ambient.Space ℂ A.outputVariables.α (l.val + 1)) :
      (T).outputChange l q = logChange l.val τ (fun k => some (y k)) q := rfl
  have he : Ambient.cut (Nat.succ_le_succ hij) (outJet T j (scalarIn v)) =
      outJet T i (scalarIn v) :=
    Extension.ofTorus_cut_outJet b τ y Y U hij (scalarIn v)
  simp only [he, map_mul, cut_displacedMultiplier b τ y Y u f hij, ho,
    cut_logChange hij, Ambient.cut_taylor]

theorem outJet_displacedScalarCorrection_cut (hij : i.val ≤ j.val) (v : L → ℂ) :
    outJet T i (scalarIn (v + scalarPure (displacedScalarCorrection b j τ y Y u f v))) =
      physicalScalarJet b τ y Y u f i v := by
  let U := fun l : Fin R => rampAt y u f R (l.val + 1)
  refine (Extension.ofTorus_cut_outJet b τ y Y U hij _).symm.trans ?_
  exact (congrArg (Ambient.cut (k := ℂ) (σ := A.outputVariables.α) (Nat.succ_le_succ hij))
    (outJet_displacedScalarCorrection b τ y Y u f j v)).trans
      (cut_physicalScalarJet b τ y Y u f hij v)

section Tape

theorem mem_liftScalarMatrix_iff (C : (L → ℂ) →ₗ[ℂ] (O.α → ℂ))
    (kill : ∀ o, C (scalarPure o) = 0) (F : Tape ℂ L) (k : ℤ) (v : L → ℂ) :
    v ∈ push (liftScalarMatrix C) F k ↔ v + scalarPure (C v) ∈ F k := by
  change v ∈ (F k).map (liftScalarMatrix C).mulVecLin ↔ _
  simp only [Submodule.mem_map, Matrix.mulVecLin_apply, liftScalarMatrix,
    LinearMap.toMatrix'_mulVec, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [map_sub, kill, sub_zero, sub_add_cancel]
  · intro hv
    refine ⟨_, hv, ?_⟩
    rw [map_add, kill, add_zero, add_sub_cancel_right]

theorem splitScalarFrame_mem_jet {p : Location A arc} (E : Extension p) (i : Fin R) (v : L → ℂ) :
    v ∈ (splitScalarFrame E).tape ((i.val : ℤ) + 1) ↔ outJet E i (scalarIn v) = 0 := by
  obtain ⟨D, g, t, x, n, o, rfl⟩ := exists_scalarVector v
  rw [splitScalarFrame_mem, outJet_eq_zero_iff, scalarIn_vector, Param.output_mk]
  exact ⟨fun hv => hv.2.2, fun ho => ⟨fun _ _ hlt => by omega, fun hlt => by omega, ho⟩⟩

set_option maxHeartbeats 400000 in
/-- The corrected split basis reads the physical equations on the full
scalar list at each order up to the order used for the shear. -/
theorem mem_alignedScalar_physical {arc' : Bool} {p : Location A arc'} (E : Extension p)
    (hij : i.val ≤ j.val) (v : L → ℂ) :
    v ∈ push (alignedScalarMatrix E T j (displacedScalarCorrection b j τ y Y u f))
        (centredScalarTape E j) ((i.val : ℤ) + 1) ↔
      physicalScalarJet b τ y Y u f i v = 0 := by
  have kill := displacedScalarCorrection_pure b j τ y Y u f
  rw [alignedScalarMatrix_push E T j _ kill, mem_liftScalarMatrix_iff _ kill,
    splitScalarFrame_mem_jet, outJet_displacedScalarCorrection_cut b τ y Y u f hij]

end Tape
end SectionConjecture.LogBound.JointPlan.Centres.WireSide
