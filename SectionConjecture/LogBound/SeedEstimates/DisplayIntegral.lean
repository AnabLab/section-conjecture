import SectionConjecture.LogBound.SeedEstimates.CirclePattern
import SectionConjecture.LogBound.JointPlan.Centres.ProbePairing

/-!
# Reading in the integral display basis

The full product already contains the sources of all the subquotients.
A fixed integral change of basis and a fixed dyadic change at the output
act on the measured target. They leave the source page unchanged.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid PadCalculus Wire Wire.Register ValuedLattice
open JointPlan.ProbePairing (pull_eq_push)

variable [M : World] [Arith M] [BandRules M]
    {I J : Type} [Fintype I] [DecidableEq I] [FrameIx I] [Fintype J] [DecidableEq J] [FrameIx J]
    {k β : ★ℝ} {a : ★ Arena} {t : Temp} {v : ℕ} {N : ℕ → ℕ}
    {b : RegisterModel (sLog k) a t} {μ : Measure k β v N b.toValuedLattice}
    {K : Band} {A : Matrix J I (★ℤ)} {B : Matrix I J (★ℤ)}
    {L : Type} {U : Wire} {x : L → U.Register a}

/-- Measurement in the new integral basis. Use one pair of inverse matrices
on both flags and the very same pair on the real gauges. -/
theorem integral_measure (valid : Valid k K) (ab : A * B = 1) (ba : B * A = 1)
    {X : Case I} {Y : Case J} (gx : X.Good k) (gy : Y.Good k)
    (act : Y.F = FlagInterpolation.push ((A.map zReal).map cxMap) X.F)
    (dorm : Y.G = FlagInterpolation.push ((A.map zReal).map cxMap) X.G)
    (fwd : ComparisonGauge (Subpower k) X.D Y.D (A.map zReal))
    (rev : ComparisonGauge (Subpower k) Y.D X.D (B.map zReal)) :
    push (K.zMap A) (μ.run K X) = μ.run K Y := by
  have e : (B.map zReal).map cxMap * (A.map zReal).map cxMap = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ba, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_one _ (map_zero _) (map_one _)]
  have u : X.Carries k Y (A.map zReal) := by
    refine ⟨?_, ?_, fwd⟩
    · rw [act]
      exact FlagInterpolation.Maps.to_push
    · rw [dorm]
      exact FlagInterpolation.Maps.to_push
  have w : Y.Carries k X (B.map zReal) := by
    refine ⟨?_, ?_, rev⟩
    · rw [act, ← FlagInterpolation.push_le, ← FlagInterpolation.push_mul, e,
        FlagInterpolation.push_one]
    · rw [dorm, ← FlagInterpolation.push_le, ← FlagInterpolation.push_mul, e,
        FlagInterpolation.push_one]
  refine le_antisymm (μ.arr valid gx gy u).push_le ?_
  rw [← pull_eq_push (f := K.zMap B) (by rw [← Band.zMap_mul, ab, Band.zMap_one])
    (by rw [← Band.zMap_mul, ba, Band.zMap_one])]
  exact (μ.arr valid gy gx w).le_pull

/-- A single postcomposition works over the full sampling family, including
different labels over the same point. No extra hot or cold source is needed. -/
theorem Reads.integral (T : GL J (★ℤ_[2])) (valid : Valid k K)
    (ab : A * B = 1) (ba : B * A = 1) (X : L → Case I) (Y : L → Case J)
    (gx : ∀ l, (X l).Good k) (gy : ∀ l, (Y l).Good k)
    (act : ∀ l, (Y l).F = FlagInterpolation.push ((A.map zReal).map cxMap) (X l).F)
    (dorm : ∀ l, (Y l).G = FlagInterpolation.push ((A.map zReal).map cxMap) (X l).G)
    (fwd : ∀ l, ComparisonGauge (Subpower k) (X l).D (Y l).D (A.map zReal))
    (rev : ∀ l, ComparisonGauge (Subpower k) (Y l).D (X l).D (B.map zReal))
    (read : Reads b x (fun l => untwist 1 (μ.run K (X l)))) :
    Reads b x (fun l => untwist (dyGL T) (μ.run K (Y l))) := by
  have surj : (K.zMap A).Surj :=
    Hom.surj_of_rightInverse (g := K.zMap B) (by rw [← Band.zMap_mul, ab, Band.zMap_one])
  have placed := read.post (.ofSurj _ surj)
  refine (placed.post (.ofInj _ (K.pMap_GL T).inj)).congr fun l => ?_
  rw [residue_ofInj, residue_ofSurj, untwist_one, untwist_dy,
    integral_measure valid ab ba (gx l) (gy l) (act l) (dorm l) (fwd l) (rev l)]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
