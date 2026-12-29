import SectionConjecture.LogBound.PlaneAnchor.EulerMotion

/-!
# The residue at time zero in the plane coordinates
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport MvPolynomial
open Filter Topology
open scoped KaehlerDifferential Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    (P : PlaneChart S z F)

/-- One denominator over the full face for each regular function on the
punctured chart. The coefficient at time zero is required to be a unit. -/
def FaceFraction : Prop :=
  ∀ a : P.star.U.H.A,
    ∃ (p h : Polynomial (MvPolynomial τ S.A)) (k : ℕ), IsUnit (h.coeff 0) ∧
      ∀ (s : MvPolynomial τ S.A →+* ℂ) (r : ℂ) (u : P.star.U.H.Pt),
        P.coords u = eval₂Hom (s.comp C) (splice (fun j => s (X j)) r) →
        (p.map s).eval r = r ^ k * (h.map s).eval r * u a

variable [Finite τ]

/-- Forgetting the free coefficients on the time-zero face. -/
def faceBase (s : (polyChart S τ).H.Pt) : S.H.Pt :=
  ⟨s.toRingHom.comp C, fun a => by
    change s.toRingHom (C (algebraMap E S.A a)) = algebraMap E ℂ a
    have h := s.commutes' a
    change s.toRingHom (algebraMap E (MvPolynomial τ S.A) a) = _ at h
    rw [IsScalarTower.algebraMap_apply E S.A (MvPolynomial τ S.A)] at h
    exact h⟩

/-- The values of the free coefficients of the given face point. -/
def faceFree (s : (polyChart S τ).H.Pt) (j : τ) : ℂ := s (X j)

variable {P} {n : Type} [Fintype n] [DecidableEq n] {V : Panel 2 P.star.U.H n}

local notation "c" => (2 * Real.pi * Complex.I : ℂ)

open MarkedStrip

/-- The regular factor of the marked expansion intertwines the Betti
logarithm with one residue over the whole polynomial face. The same
smooth connection supplies every transverse derivative. -/
theorem plane_residue (T : ∀ s : (polyChart S τ).H.Pt, MarkedStrip V (s, (0 : ℂ)) Prod.snd)
    (located : ∀ s, P.Located (T s).mark (faceBase ∘ Prod.fst) (faceFree ∘ Prod.fst)
      (s, 0) Prod.snd)
    (hu : ∀ s i j, AnalyticAt ℂ (fun w => (T s).U (s, w) i j) 0)
    (hc : Continuous V.P) (lift : PlotLaw P.star.U.H) (sheet : SheetLaw V)
    (euler : EulerLaw n c) (descend : DescentLaw (polyChart S τ).H n)
    (analytic : P.ChartAnalytic) (scalar : P.EulerScalar) (fraction : P.FaceFraction) :
    ∃ R : Matrix n n (MvPolynomial τ S.A), ∀ v : (polyChart S τ).H.Mark,
      let s := (polyChart S τ).H.loc v
      (T s).N.map (algebraMap ℚ ℂ) * (T s).U (s, 0) =
        c • ((T s).U (s, 0) * R.map ((polyChart S τ).H.eval v)) := by
  obtain ⟨W, hit⟩ := P.euler_matrix V scalar
  choose u coords sweeps using fun s => Located.exponential (T := T s) (located s)
    analytic W (hit (faceBase s) (faceFree s))
  refine residue T lift sheet hc euler descend (fun s r => W.map (u s r).toRingHom)
    hu sweeps ?_
  intro i j
  obtain ⟨p, h, k, hh, eq⟩ := fraction (W i j)
  refine ⟨p, h, k, hh, fun s => ?_⟩
  filter_upwards [coords s] with r hr
  exact eq s.toRingHom r (u s r) hr

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
