import SectionConjecture.LogBound.PeriodFlags.JetOrdinary
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.HodgeOperators
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SubspaceSystems

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodFlags
noncomputable section
open OAI.NumberTheory.Transcendence MatrixApprox
open Matrix Function
open scoped Kronecker
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
open PeriodBounds MarkedSystems FormalFlags
open KummerPanel PlaneAnchor

variable {H : Hall} {I J L : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
  [DecidableEq L] [Fintype L]

/-- A rational matrix sent to the base ring and evaluated at a mark is its
complex image. -/
private lemma eval_rat {m k : Type} (s : H.Mark) (M : Matrix m k ℚ) :
    (M.map (algebraMap ℚ H.A)).map (H.eval s) = M.map (algebraMap ℚ ℂ) := by
  rw [Matrix.map_map, ← RingHom.coe_comp,
    Subsingleton.elim ((H.eval s).comp (algebraMap ℚ H.A)) (algebraMap ℚ ℂ)]

/-- A quotient with the same prescribed rational coordinates in both frames. -/
theorem constant_panel_quotient {U : Panel 2 H I} {X : Panel 2 H J}
    (f : U.Map X) (hf : f.dR = f.β.map (algebraMap ℚ H.A)) (b : Matrix L J ℚ)
    (onto : Surjective b.mulVec) (exactRows : b.mulVecLin.ker = f.β.mulVecLin.range) :
    ∃ (Q : Panel 2 H L) (q : X.Map Q),
      q.β = b ∧ q.dR = b.map (algebraMap ℚ H.A) ∧ q.Epi := by
  set B := b.map (algebraMap ℚ ℂ) with hBd
  have hex : B.mulVecLin.ker = (f.β.map (algebraMap ℚ ℂ)).mulVecLin.range :=
    Groups.mat_exact_iff.mp ((mat_exact_scalar (algebraMap ℚ ℂ) f.β b).mpr
      (Groups.mat_exact_iff.mpr exactRows))
  obtain ⟨Y, g, hg⟩ := HodgeSystem.IsSub.lift_epi (X := X.toHodgeSystem)
    (by rw [← hBd, hex]; exact f.toMap.range) onto
  have hB : Surjective B.mulVec := (b.surjective_mulVec_map_iff (algebraMap ℚ ℂ)).mpr onto
  have stable (s : H.Mark) : Groups.MatStable (X.P s).val B.mulVecLin.ker := by
    rw [hex]
    apply Groups.matStable_range (A := (U.P s).val)
    have c := f.comm s
    rw [hf, eval_rat] at c
    exact c.symm
  choose P hP using fun s => (stable s).desc_gl hB
  let Q : Panel 2 H L :=
    { toHodgeSystem := Y
      P := P
      P_eq := fun s t e => by
        apply Units.ext
        apply Groups.mat_cancel_right hB
        have sh := congrArg (fun M => M.map (algebraMap ℚ ℂ)) (g.shift_intertwines s t e)
        simp only [Matrix.map_mul, hg, ← hBd] at sh
        calc (P t).val * B = B * (X.P t).val := (hP t).symm
          _ = B * ((X.shift s t e).val.map (algebraMap ℚ ℂ) * (X.P s).val) :=
            congrArg (B * ·) (congrArg Units.val (X.P_eq s t e))
          _ = (Y.shift s t e).val.map (algebraMap ℚ ℂ) * (B * (X.P s).val) := by
            rw [← Matrix.mul_assoc, ← sh, Matrix.mul_assoc]
          _ = (Y.shift s t e).val.map (algebraMap ℚ ℂ) * ((P s).val * B) := by rw [hP s]
          _ = (GeneralLinearGroup.map (algebraMap ℚ ℂ) (Y.shift s t e) * P s).val * B := by
            show _ = (Y.shift s t e).val.map (algebraMap ℚ ℂ) * (P s).val * B
            rw [Matrix.mul_assoc] }
  refine ⟨Q, { toMap := g, dR := b.map (algebraMap ℚ H.A), comm := fun s => ?_ }, hg, rfl, ?_⟩
  · rw [eval_rat, hg, ← hBd]
    exact (hP s).symm
  · exact (hg ▸ onto : Surjective g.β.mulVec)

end
end SectionConjecture.LogBound.PeriodFlags
