import SectionConjecture.LogBound.SeedEstimates.FacePass
import SectionConjecture.LogBound.SeedEstimates.FaceSheet
import SectionConjecture.LogBound.MarkedCharts.AllLifts
import SectionConjecture.LogBound.MarkedCharts.Repoint
import SectionConjecture.LogBound.ReceiverRamp.Projected

/-!
# Continuation from the nominated full frames

The choice matching a full frame to a given sheet is made over the
algebraic centre. Its terminal reading then uses the original path
on the common convergence ring, simultaneously for all the factors.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Placed

open AlgebraicGeometry OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds Transport PeriodCalibration
open DiagramBounds FourierGates VolumeComparison Puiseux Arith MovingGates
open MarkedCharts LevelFactors EtalePathAction PointEndpoint
open scoped Grid Alphabet

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {p : Wire b ℓ σ} {K : Type} [Field K] [NumberField K] {ψ : K →+* qbar}
    {D : ℕ} {v : Emb qbar} {J : Type} [Fintype J] {j : p.A ↪ J}
    {e : J → ℕ+} {h : J → ℝ} {z w : J → completedAt v.base}
    (a : p.Placed ψ D v j e h z w)
    {R I : Type} [CommRing R] (φ : R →+* p.S.A) (u : I → Rˣ) {N : ℕ}
    (paid : PaidUnits p.U p.M N (fun i => Units.map φ.toMonoidHom (u i)) p.w)
    (L : p.M.RoomLift p.U)
    {G : Type} [Group G] (T : Torsor R G) {x : R →+* qbar} (eq : p.M.q.comp φ = x)
    (t : Sol x T.A) (f : Sol (L.faceBase.comp φ) T.A)

include eq in
/-- Match the prescribed frame over the algebraic centre. The same
translation acts on the entire regular section. -/
theorem nominate [Algebra ℚ R] [Countable R] :
    ∃! g, ∀ r, t r =
      MvPowerSeries.constantCoeff (L.faceTaylor (T.pushSol g f r)) := by
  subst x
  let t' : Sol (p.M.q.comp φ) T.A :=
    ⟨(MvPowerSeries.constantCoeff.comp L.faceTaylor).comp f.toRingHom, fun y => by
      change MvPowerSeries.constantCoeff (L.faceTaylor (f (algebraMap R T.A y))) = _
      rw [Sol.commutes, RingHom.comp_apply, MarkedChart.RoomLift.faceBase,
        RingHom.comp_apply, RingHom.comp_apply, L.faceTaylor_base]
      exact (p.U.isTaylor_taylor p.M.q).1 (φ y)⟩
  refine (existsUnique_congr ?_).mp (T.unique_pushSol _ t' t)
  intro g
  exact ⟨fun h r => congrArg (fun s : Sol _ T.A => s r) h.symm,
    fun h => Sol.ext fun r => (h r).symm⟩

variable [ConnectedSpace (PrimeSpectrum R)]

/-- Passage to the named lift keeps the path on the convergence ring. -/
theorem through_nomination
    (start : ∀ r, t r = MvPowerSeries.constantCoeff (L.faceTaylor (f r)))
    (hw : ∀ r, Absolute v.cHom w (rename j (p.s.run (L.faceSeries (f r)))))
    (τ : completedAt v.base →+* ℂ) (Q : (a.chart φ u paid).Above τ) (r : T.A) :
    sol (((a.chart φ u paid).atLift eq).project τ Q) (t.map (τ.comp v.cHom)) r =
      τ (eval v.cHom w (rename j (p.s.run (L.faceSeries (f r))))) := by
  subst x
  obtain ⟨t', ht, read⟩ := a.through_face φ u paid L f.toRingHom f.commutes hw τ Q
  have key : t = t' := Sol.ext fun y => (start y).trans (ht y).symm
  rw [key]
  exact read r


open Matrix Groups PadicSchanuel Coding.SmallColumns.Table

variable {V : FI} {prime : Nat.Primes} {κ : qbar →+* closureAt (some prime)}
    {z₀ w₀ : J → completedAt (some prime)}
    (a₀ : p.Placed ψ D (Arith.Emb.mk (some prime) κ : Arith.Emb qbar) j e h z₀ w₀)
    (u₀ : V.α → Rˣ)
    (paid₀ : PaidUnits p.U p.M N (fun i => Units.map φ.toMonoidHom (u₀ i)) p.w)
    {Θ : Type} {inds : Θ → Type} [∀ n, Fintype (inds n)] [∀ n, DecidableEq (inds n)]
    {d l : ℕ} {Dg : ∀ n, Torsor R (GL (inds n) (ZMod (2 ^ (d + 1))))}
    (h₂ : IsUnit (2 : R)) {B : Type} {x₀ : B → R →+* qbar}
    {s₀ : ∀ i, TorusActions.Endpoint (2 ^ l) (fun k => Units.map (x₀ i).toMonoidHom (u₀ k))}
    {level : l ≤ d + 1} (m₀ : Nominations Dg u₀ x₀ s₀ level) (i : B)
    (eq₀ : p.M.q.comp φ = x₀ i)

local notation "C₀" => a₀.chart φ u₀ paid₀
local notation "ω" => Arith.Emb.cHom (Arith.Emb.mk (some prime) κ : Arith.Emb qbar)

/-- The translation is fixed over the centre for every factor. Every
terminal reading then uses the same path, for any receiver embedding. -/
theorem projected_nominations [Algebra ℚ R] [Countable R]
    (f₀ : ∀ n, Sol (L.faceBase.comp φ) (Dg n).A)
    (wet : ∀ x, Absolute ω w₀ (rename j (p.s.run (L.faceSeries x)))) :
    ∃ g : ∀ n, GL (inds n) (ZMod (2 ^ (d + 1))),
      let F := fun n => (Dg n).pushSol (g n) (f₀ n)
      (∀ n r, m₀.sections i n r = MvPowerSeries.constantCoeff (L.faceTaylor (F n r))) ∧
      ∀ (τ : completedAt (some prime) →+* ℂ) (Q : (C₀).Above τ) (n : Θ) (r : (Dg n).A),
        projectedTuple τ ((C₀).atLift eq₀) Dg h₂ Q (m₀.frame i) (.inl n) r =
          τ (eval ω w₀ (rename j (p.s.run (L.faceSeries (F n r))))) := by
  choose g hg using fun n => (nominate φ L (Dg n) eq₀ (m₀.sections i n) (f₀ n)).exists
  refine ⟨g, hg, fun τ Q n r => ?_⟩
  exact a₀.through_nomination φ u₀ paid₀ L (Dg n) eq₀ (m₀.sections i n)
    ((Dg n).pushSol (g n) (f₀ n)) (hg n) (fun _ => wet _) τ Q r

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Placed
