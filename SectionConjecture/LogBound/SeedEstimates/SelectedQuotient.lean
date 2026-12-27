import SectionConjecture.LogBound.SeedEstimates.QuotientRealization
import SectionConjecture.LogBound.SeedEstimates.SelectedRays

/-!
# Realizing the selected test rays on the fixed quotient

For #2721, trperiod 1129–1155. Start on the desk where the chosen
detector has its residue quotient. Choose the active flags of the
actual permitted test rays, retaining the representatives at each slope.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period FlagRealization
open scoped LaurentSeries

variable [Tangent.Current] {K : IntermediateField ℚ ℂ}
    {D₀ : Desk K} {d : Subtype (principal D₀)} {N : Generators d}
    (B : Tests N) {X : SystemData} {f : Pass d.1 X.X.H} (x : N X f) (m : ℕ)

/-- A single family of active flags on the fixed detector. Its images on
the quotient are Laurent-realizable in the model of the selected inputs. -/
theorem Tests.quotient_laurent (M : Model (admissible d B.selection))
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
      ∀ b, M.C.LR (M.obj (Q.obj e)) ((F b).map (castL (Q.q.dR.map Q.E.val))) := by
  let A := (B X f x).test m
  let e := principal.refine_open d.property Q.i Q.principal
  have rays (b : K) : ∃ (G : ModuleFlag K⸨X⸩ A.n)
      (V : Subtype (principal D₀)) (j : Q.E ≤ V.1) (c : V.1.A)
      (r : Detector.Ray A.w (Q.rayPass j) A.w.t c),
      V.1.val c = b ∧ r.Regular ∧ admissible d B.selection V r.input ∧
      G = (r.active K V.1.val).F := by
    obtain ⟨V, j, c, r, _, eq, _, reg, _, h, _⟩ := B.rays_above x m hK e Q.i b
    exact ⟨_, V, j, c, r, eq, reg, h, rfl⟩
  choose F hF using rays
  exact ⟨F, hF, Q.laurent e u M mono A.bounded F hF⟩

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
