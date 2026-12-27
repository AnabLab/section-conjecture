import SectionConjecture.LogBound.SeedEstimates.MovingGrades
import SectionConjecture.LogBound.SeedEstimates.CuspLifts
import SectionConjecture.LogBound.MarkedCharts.MixedNF

/-!
# The fixed change from an internal marking to a nominated marking

Trmark 187–220 and trcal 193–231, 349–366. The comparison is made
at the original formal sheet. The same transformation acts on both
sectors and at every evaluation. Cancel it in the order of the seed
block, before applying any further map to the page.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Matrix HodgeState Schanuel Circuit
open scoped Grid Alphabet

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (w : Wire b ℓ σ)

/-- Compare on the common cusp root. The conclusion works even before
specifying an angle, a wetness proof or a test function. -/
theorem initial_shift (centre : w.r.centre 0 = w.S.c) (arc : w.r.arc 0 = Polynomial.X)
    (nom : w.M.MixedMarking w.U) :
    ∃ g : w.M.G, w.M.F.push g (w.γ 0).1 = nom.1 ∧
      ∀ (wet : w.Wet) (x θ : Circle) (f : w.M.F.A),
        w.M.F.push g (lift wet x θ 0) f =
          eval σ (w.palette (pair x θ)) (w.s.run (nom.1 f)) := by
  have init : IsVertex w.M w.U w.S.c Polynomial.X (w.γ 0).1 := by
    exact (congrArg₂ (fun x t => IsVertex w.M w.U x t (w.γ 0).1) centre arc).mp (w.γ 0).2
  rw [isVertex_iff_isMixed] at init
  obtain ⟨g, hg⟩ := w.M.exists_push_eq w.U ⟨_, init⟩ nom
  refine ⟨g, hg, fun wet x θ f => ?_⟩
  rw [← hg]
  rfl

variable {I : Type} [DecidableEq I] [Fintype I]

/-- Lift the fixed change before choosing a grade or an angle, including
bands of length zero. Compare OAI's `surj_redGL`. -/
theorem lift_level (K : Region) (g : GL I (Word K)) :
    ∃ d : GL I ℤ_[2], reduceP K d = g := by
  by_cases h : Subsingleton (Word K)
  · exact ⟨1, Subsingleton.elim ..⟩
  have : Nontrivial (Word K) := not_subsingleton_iff_nontrivial.mp h
  let f := PadicInt.toZModPow (p := 2) K.len
  choose a ha using fun i j => ZMod.ringHom_surjective f (g.val i j)
  let A := Matrix.of a
  have hA : f.mapMatrix A = g.val := Matrix.ext ha
  have := IsLocalHom.of_surjective f (ZMod.ringHom_surjective f)
  have hu : IsUnit A := by
    rw [isUnit_iff_isUnit_det]
    apply isUnit_of_map_unit f
    rw [RingHom.map_det, hA, ← isUnit_iff_isUnit_det]
    exact g.isUnit
  exact ⟨hu.unit, Units.ext hA⟩

/-- Move the actual integral marking, retaining the pairing and flag.
Using moveZ keeps the relabelling formula valid even off the circle. -/
def placed (d : GL I ℤ_[2]) (z : Smooth I) : Smooth I where
  B := z.B
  F := z.F
  m := GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) (z.moveZ * d)

theorem integral_eq (z : Smooth I) {A : GL I ℤ_[2]}
    (h : GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) A = z.m) : z.moveZ = A := by
  ext i j
  apply IsFractionRing.injective _ ℚ_[2]
  have e : GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) z.moveZ = z.m :=
    Classical.epsilon_spec (show ∃ U : GL I ℤ_[2],
      GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) U = z.m from ⟨A, h⟩)
  exact congrArg (fun g => g.val i j) (e.trans h.symm)

variable (d : GL I ℤ_[2]) (z : Smooth I)

theorem placed_regular (h : z.Regular) : (placed d z).Regular :=
  ⟨h.positive, _, rfl⟩

theorem placed_move : (placed d z).moveZ = z.moveZ * d := integral_eq _ rfl

/-- The installed seed is literally unchanged. The correction is on the
same input, before the block relabelling and any subquotient. -/
theorem placed_emit {k : ℝ} {a : ThermalData k} {t : Therm} (W : GridW a t) (K : Region)
    {C : Type} [Finite C] (e : DigitWindows.CTag I K ≃+ DigitWindows.CTag C K) :
    run ((renameP K d).trans e).toEquiv (recenter (placed d z) W K) =
      run e.toEquiv (recenter z W K) := by
  rw [home_eq, home_eq]
  rw [← run_seq, ← run_seq]
  have he : ((labels (placed d z) K).symm.toEquiv).trans ((renameP K d).trans e).toEquiv =
      ((labels z K).symm.toEquiv).trans e.toEquiv := by
    let ρ : GL I ℤ_[2] →* Equiv.Perm (DigitWindows.CTag I K) :=
      (DigitWindows.ccontra _).comp (reduceP K)
    have eq : ρ d * ρ (placed d z).moveZ⁻¹ = ρ z.moveZ⁻¹ := by
      rw [← map_mul, placed_move, _root_.mul_inv_rev, mul_inv_cancel_left]
    exact congrArg (fun p : Equiv.Perm (DigitWindows.CTag I K) => p.trans e.toEquiv) eq
  exact congrArg (fun p : DigitWindows.CTag I K ≃ DigitWindows.CTag C K =>
    run p (a.c.fuel.A.shift (home W z K) (-t.l))) he

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters
