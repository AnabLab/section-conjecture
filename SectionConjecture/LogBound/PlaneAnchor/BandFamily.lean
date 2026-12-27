import SectionConjecture.LogBound.PlaneAnchor.BandPath
import SectionConjecture.LogBound.PlaneAnchor.LinkFamily

/-!
# One family of corrections on the whole multiplier
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open CurveAnchor Set Filter Topology
open scoped unitInterval

open Jacobi

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option τ) S.A} {P : PlaneChart S z F}

variable {U : Hall} {e : Edge (polyChart S τ).H.A U.A} {δ : e.A} {g : P.Y.A →+* e.A}
    {π : Pass (polyChart S τ).H S.H}
    {n : Type} [Fintype n] [DecidableEq n] {V : Panel 2 P.star.U.H n}

open Coefficients LegendreFamily Matrix
open scoped Matrix.Norms.Elementwise

variable [Current] {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K]
    {L : Panel 2 (line K).H Ix} {X : Coeff P.star.U.H n} {Y : Coeff (line K).H Ix}
    {f : Pass U P.star.U.H} {l : Pass U (line K).H}
    {A : Legendre.Frame L} {H : Legendre.Coordinate e l}
    {T : ∀ d : (polyChart S τ).H.Pt, MarkedStrip V (d, (0 : ℂ)) Prod.snd}
    {G : (polyChart S τ).H.Mark → LinkFrame n}

/-- Correct every ray first, then compare along arbitrary face paths.
Use only the indicated strip at every face point, both when choosing
the ray lifts and when moving between them. -/
theorem StripChart.family
    (C : StripChart (J := P.star.U.H) e δ P.coords (g.comp P.p.toRingHom) (stripEval π))
    (rays : ∀ s (a : MarkedRay U e ((polyChart S τ).H.eval s)),
      Nonempty (FaceRay e δ (g.comp P.p.toRingHom) (stripEval π) a))
    (window : WindowLaw) (bridge : BridgeLaw e) (cover : StripLiftLaw P.star.U.H)
    (limits : LimitLaw n) (proj : f.ψ.comp P.star.loc.ψ = e.loc.comp g)
    (hδ : e.base δ = 1) (hu : H.u * δ = 1)
    (dP : X.P = V.P) (dT : X.toArithmeticSystem = V.toArithmeticSystem)
    (rP : Y.P = L.P) (rT : Y.toArithmeticSystem = L.toArithmeticSystem)
    (hD : ∀ s, (G s).D.val = 1 + (T ((polyChart S τ).H.loc s)).N)
    (hU : ∀ s, (G s).U.val = (T ((polyChart S τ).H.loc s)).U ((polyChart S τ).H.loc s, 0))
    (hL : ∀ s, (G s).L = A.T) (hV : ∀ s, (G s).V = A.A.C)
    (loc : ∀ d, OnFace P π (T d))
    (overlap : MarkedStrip.ConstantChanges V) (hp : Continuous (fun u => (V.P u).val))
    (shared : ∀ s (a : MarkedRay U e ((polyChart S τ).H.eval s)), Shared A H a) :
    Nonempty (LinkFrame.Family e (X.pull f) (Y.pull l) G) := by
  let x := fun s a => (rays s a).some
  have corrections : ∀ s (a : MarkedRay U e ((polyChart S τ).H.eval s)),
      ∃ M : (G s).Lift (X.pull f) (Y.pull l) a, AtRay A H T (x s a) M := by
    intro s a
    obtain ⟨p, -, ⟨B⟩⟩ := C.join hδ (x s a) (x s a) (Path.refl _)
    obtain ⟨R⟩ := B.marking cover
    exact R.correction (G s) window bridge proj hδ hu dP dT rP rT
      (hD s) (hU s) (hL s) (hV s) (loc _) overlap hp (shared s a)
  choose M hM using corrections
  refine ⟨⟨M, A.A.C, hV, ?_⟩⟩
  intro s t a b p
  obtain ⟨q, hq, ⟨B⟩⟩ := C.join hδ (x s a) (x t b) p
  obtain ⟨R⟩ := B.marking cover
  exact ⟨q, hq, R.pathLift window bridge proj hδ hu dT rT hU loc overlap hp limits
    (hM s a) (hM t b)⟩


end SectionConjecture.LogBound.PlaneAnchor.Transport
