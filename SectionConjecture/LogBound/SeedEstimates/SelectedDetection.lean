import SectionConjecture.LogBound.SeedEstimates.RayDetection
import SectionConjecture.LogBound.SeedEstimates.SelectedQuotient

/-!
# Scalar detection for the selected rays on the quotient desk

For #2721, step 6c. Retain the chosen rays and their realized images
on the fixed quotient, and certify detection using the same flags
before applying the quotient map.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period FlagRealization SeedCategory
open scoped LaurentSeries

variable [Tangent.Current] [HodgeMetric.Rules] {K : IntermediateField ℚ ℂ}
    {D₀ : Desk K} {d : Subtype (principal D₀)} {N : Generators d}
    (B : Tests N) {X : SystemData} {f : Pass d.1 X.X.H} (x : N X f) (m : ℕ)

/-- The detection test for the original projection with the fixed quotient data. -/
theorem Tests.quotient_detects (M : Model (admissible d B.selection))
    (hK : letI := D₀.val.toAlgebra; IsFractionRing D₀.A K)
    (Q : Detector.QuotientData (D := d.1) ((B X f x).test m).w f)
    (u : Starts X) (mono : u.Mono) :
    let A := (B X f x).test m
    let e := principal.refine_open d.property Q.i Q.principal
    ∃ F : K → ModuleFlag K⸨X⸩ A.n,
      (∀ b : K, ∃ (V : Subtype (principal D₀)) (j : Q.E ≤ V.1) (c : V.1.A)
        (r : Detector.Ray A.w (Q.rayPass j) A.w.t c),
        V.1.val c = b ∧ r.Regular ∧ admissible d B.selection V r.input ∧
        F b = (r.active K V.1.val).F) ∧
      (∀ b, M.C.LR (M.obj (Q.obj e)) ((F b).map (castL (Q.q.dR.map Q.E.val)))) ∧
      Pinned.DetectsOn {0, 1}
        (((pulledResidue A.w.j A.Y.V).map f.ψ).map d.1.val)
        ((A.w.π.pull f).dR.map d.1.val) F m := by
  let A := (B X f x).test m
  obtain ⟨F, rays, lr⟩ := B.quotient_laurent x m M hK Q u mono
  refine ⟨F, rays, lr, ?_⟩
  have mark : (algebraMap K ℂ).comp (d.1.val.comp f.ψ) = X.X.H.eval (f.lift d.1.zero) := by
    rw [Pass.eval_lift, ← d.1.embed_comp]
    rfl
  rw [Panel.Map.pull_dR]
  refine Detector.detectsOn_of_rays (B X f x).good A.bounded _ _ mark F ?_
  intro b _
  obtain ⟨V, j, c, r, hc, _, _, hf⟩ := rays b
  refine ⟨V.1, Q.rayPass j, V.1.val, c, r, ?_, hc, hf⟩
  exact RingHom.ext fun a => Desk.arrow_val (Q.i.trans j) (f.ψ a)

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
