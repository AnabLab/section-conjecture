import SectionConjecture.LogBound.JointPlan.Centres.ActiveScalarVariation

/-!
# Using the same centred scalar tape at two centres

Factor each active frame as the split basis times a shear in centred
coordinates. Compare the two split bases after moving just the difference
of those shears onto the displaced side. This needs no size bound on the
original scalar correction. In particular an arbitrarily large stationary
term which agrees in centred coordinates drops out.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open FlagInterpolation MarkedWires Restriction Matrix
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ}

local notation "L" => LongScalar (systems W h d R I X O)

theorem liftScalarMatrix_zero :
    liftScalarMatrix (0 : (L → ℂ) →ₗ[ℂ] (O.α → ℂ)) = 1 := by
  rw [liftScalarMatrix, LinearMap.comp_zero, sub_zero, LinearMap.toMatrix'_id]

theorem liftScalarMatrix_mul (C D : (L → ℂ) →ₗ[ℂ] (O.α → ℂ))
    (kill : ∀ o, C (scalarPure o) = 0) :
    liftScalarMatrix C * liftScalarMatrix D = liftScalarMatrix (C + D) := by
  rw [liftScalarMatrix, liftScalarMatrix, liftScalarMatrix, ← LinearMap.toMatrix'_comp]
  apply congrArg (fun f : (L → ℂ) →ₗ[ℂ] (L → ℂ) => LinearMap.toMatrix' f)
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub, kill,
    map_zero, sub_zero, LinearMap.add_apply, map_add]
  abel

variable {H : Ranks.Hodge h d R} {A : HodgeData (systems W h d R I X O).shape H}
    {arc arc' : Bool} {p : Location A arc} {p' : Location A arc'}
    (E : Extension p) (E' : Extension p') (j : Fin R)

private theorem scalarRecentre_pure (z : Fin h → ℂ) (y : A.outputVariables.α → ℂ) (o : O.α → ℂ) :
    scalarRecentre A z y (scalarPure o) = scalarPure (centredOut A y o) := by
  change scalarRecentre A z y (scalarVector (W := W) 0 0 0 0 0 o) = _
  rw [scalarRecentre_vector, map_zero] <;> rfl

/-- Coordinates of the actual contribution when both the input and
output are in the centred bases. -/
def centredScalarCorrection (C : (L → ℂ) →ₗ[ℂ] (O.α → ℂ)) :
    (L → ℂ) →ₗ[ℂ] (O.α → ℂ) :=
  centredOut A E.output ∘ₗ C ∘ₗ scalarRecentre A (-E.endpoint) (-E.output)

theorem centredScalarCorrection_pure (C : (L → ℂ) →ₗ[ℂ] (O.α → ℂ))
    (kill : ∀ o, C (scalarPure o) = 0) (o : O.α → ℂ) :
    centredScalarCorrection E C (scalarPure o) = 0 := by
  simp only [centredScalarCorrection, LinearMap.comp_apply, scalarRecentre_pure, kill, map_zero]

theorem centredScalarCorrection_ideal_pure (o : O.α → ℂ) :
    centredScalarCorrection E (scalarCorrectionMap E j) (scalarPure o) = 0 := by
  refine centredScalarCorrection_pure E _ ?_ o
  intro v
  rw [scalarCorrectionMap, LinearMap.comp_apply, scalarIn_pure, polynomialCorrection_pure]

set_option maxHeartbeats 400000 in
theorem liftScalarMatrix_centre (C : (L → ℂ) →ₗ[ℂ] (O.α → ℂ)) :
    liftScalarMatrix C * (splitScalarFrame E).mat =
      (splitScalarFrame E).mat * liftScalarMatrix (centredScalarCorrection E C) := by
  change liftScalarMatrix C * LinearMap.toMatrix' (scalarRecentre A (-E.endpoint) (-E.output)) =
    LinearMap.toMatrix' (scalarRecentre A (-E.endpoint) (-E.output)) *
      liftScalarMatrix (centredScalarCorrection E C)
  rw [liftScalarMatrix, liftScalarMatrix, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp]
  apply congrArg (fun f : (L → ℂ) →ₗ[ℂ] (L → ℂ) => LinearMap.toMatrix' f)
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
    centredScalarCorrection, scalarRecentre_pure]
  let w := scalarRecentre A (-E.endpoint) (-E.output) v
  exact congrArg (fun o : O.α → ℂ => w - scalarPure o)
    (centredOut_neg_centredOut A E.output (C w)).symm

/-- Keep the ideal shear in the common tape. The remaining change of
frame depends only on the difference of the two centred corrections. -/
def alignedScalarMatrix (C : (L → ℂ) →ₗ[ℂ] (O.α → ℂ)) : Matrix L L ℂ :=
  (splitScalarFrame E').mat * liftScalarMatrix
    (centredScalarCorrection E' C - centredScalarCorrection E (scalarCorrectionMap E j))

/-- The shared tape includes the full correction of the ideal branch. -/
def centredScalarTape : Tape ℂ L :=
  push (liftScalarMatrix (centredScalarCorrection E (scalarCorrectionMap E j)))
    (std (splitScalarDegree A))

theorem alignedScalarMatrix_push (C : (L → ℂ) →ₗ[ℂ] (O.α → ℂ))
    (kill : ∀ o, C (scalarPure o) = 0) :
    push (alignedScalarMatrix E E' j C) (centredScalarTape E j) =
      push (liftScalarMatrix C) (splitScalarFrame E').tape := by
  have zero (o : O.α → ℂ) :
      (centredScalarCorrection E' C - centredScalarCorrection E (scalarCorrectionMap E j))
        (scalarPure o) = 0 := by
    rw [LinearMap.sub_apply, centredScalarCorrection_pure E' C kill,
      centredScalarCorrection_ideal_pure, sub_zero]
  rw [alignedScalarMatrix, centredScalarTape, push_mul, ← push_mul _ _ (std _),
    liftScalarMatrix_mul _ _ zero, sub_add_cancel, ← push_mul, ← liftScalarMatrix_centre, push_mul] <;> rfl

theorem splitScalarFrame_centred_push :
    push (splitScalarFrame E).mat (centredScalarTape E j) =
      push (LinearMap.toMatrix' (scalarTransport E j).symm.toLinearMap) (splitScalarFrame E).tape := by
  rw [centredScalarTape, ← push_mul, ← liftScalarMatrix_centre, liftScalarMatrix_ideal, push_mul] <;> rfl

/-- Only the small difference of the centred corrections is multiplied
by the split frame, whose entries have the polynomial centring price. -/
theorem alignedScalarMatrix_entry_sub_le (C : (L → ℂ) →ₗ[ℂ] (O.α → ℂ))
    {B δ η : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hy : ∀ l, ‖E.output l‖ ≤ B) (hy' : ∀ l, ‖E'.output l‖ ≤ B)
    (dy : ∀ l, ‖E'.output l - E.output l‖ ≤ δ)
    (diff : ∀ a l, ‖centredScalarCorrection E' C (Pi.single a 1) l -
      centredScalarCorrection E (scalarCorrectionMap E j) (Pi.single a 1) l‖ ≤ η)
    (l a : L) :
    ‖alignedScalarMatrix E E' j C l a - (splitScalarFrame E).mat l a‖ ≤
      Fintype.card L * (splitScalarPrice h R (Fintype.card O.α) B * η) +
      splitScalarError h R (Fintype.card O.α) B δ := by
  let D := centredScalarCorrection E' C - centredScalarCorrection E (scalarCorrectionMap E j)
  have hD : ∀ u v, ‖(liftScalarMatrix D - 1) u v‖ ≤ η := by
    intro u v
    rw [← liftScalarMatrix_zero (W := W) (h := h) (d := d) (R := R) (I := I) (X := X) (O := O)]
    refine liftScalarMatrix_diff hη ?_ u v
    intro a l
    simp only [LinearMap.zero_apply, Pi.zero_apply, sub_zero, D, LinearMap.sub_apply, Pi.sub_apply]
    exact diff a l
  have eq : alignedScalarMatrix E E' j C - (splitScalarFrame E).mat =
      (splitScalarFrame E').mat * (liftScalarMatrix D - 1) +
        ((splitScalarFrame E').mat - (splitScalarFrame E).mat) := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_add_sub_cancel] <;> rfl
  rw [← Matrix.sub_apply, eq, Matrix.add_apply]
  exact (norm_add_le _ _).trans (add_le_add
    (transport_entry_mul_le (fun u v => (splitScalarFrame_bounded E' hB hy' u v).1) hD l a)
    (splitScalarFrame_entry_sub_le E' E hB hδ hy' hy dy l a).1)

variable {E j} {b : CentralBand} {a : WireSide W h d R b}
    {Q : BlockBases (systems W h d R I X O)}

set_option maxHeartbeats 400000 in
/-- The ideal member of the comparison is the full scalar tape
nominated by the ordinary readings, before imposing the diagonal. -/
theorem BlockBases.Readings.centredScalar_tape (q : Q.Readings a E) (j : Fin R)
    (full : ∀ (k : ℤ) (D : Coeff h d R → ℂ) (i : I.α → ℂ) (t : ℂ)
      (x n : X.α → ℂ) (o : O.α → ℂ), scalarVector (W := W) (h := h) (d := d) (R := R)
        (I := I) (X := X) (O := O) D i t x n o ∈ Q.scalar.tape k ↔
      polynomialShear E j (Param.mk 0 D i t x n o) ∈ dormantBox E k) :
    push (splitScalarFrame E).mat (centredScalarTape E j) = Q.scalar.tape := by
  rw [splitScalarFrame_centred_push, q.splitScalar_tape]
  funext k
  apply Submodule.ext
  intro v
  rw [q.scalarTransport_iff j full k v]
  change v ∈ (Q.dormantScalar.tape k).map
    (LinearMap.toMatrix' (scalarTransport E j).symm.toLinearMap).mulVecLin ↔ _
  simp only [Submodule.mem_map, Matrix.mulVecLin_apply, LinearMap.toMatrix'_mulVec]
  constructor
  · rintro ⟨w, hw, eq⟩
    change (scalarTransport E j).symm w = v at eq
    rw [← eq, LinearEquiv.apply_symm_apply]
    exact hw
  · intro hv
    exact ⟨scalarTransport E j v, hv, (scalarTransport E j).symm_apply_apply v⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
