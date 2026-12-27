import SectionConjecture.LogBound.SeedEstimates.RootFace
import SectionConjecture.LogBound.MarkedCharts.ThroughSection

/-!
# The horizontal starting frame of the receiver

At a horizontal start only the root can be nonzero among the kept
variables. On the normalized zero fibre the root exponent vanishes.
The starting section is therefore the constant term of the same lift.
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
    {A : Type} [CommRing A] [Algebra R A] (ι : A →+* (L.r.E ⧸ L.faceIdeal))

local notation "F₀" => (fun r : A => rename j (p.s.run (L.faceSeries (ι r))))

set_option maxHeartbeats 400000 in
/-- Use the original normalized lift for the horizontal frame at this place. -/
theorem through_face [ConnectedSpace (PrimeSpectrum R)] [Algebra.Etale R A] [Module.Finite R A]
    (square : ∀ x, ι (algebraMap R A x) =
      Ideal.Quotient.mk L.faceIdeal (L.r.rail (Polynomial.C (φ x))))
    (hw : ∀ r : A, Absolute v.cHom w (F₀ r))
    (τ : completedAt v.base →+* ℂ) (Q : (a.chart φ u paid).Above τ) :
    ∃ t : Sol (p.M.q.comp φ) A,
      (∀ r, t r = MvPowerSeries.constantCoeff (L.faceTaylor (ι r))) ∧
      ∀ r, sol ((a.chart φ u paid).project τ Q) (t.map (τ.comp v.cHom)) r =
        τ (eval v.cHom w (F₀ r)) := by
  let t : Sol (p.M.q.comp φ) A := ⟨(MvPowerSeries.constantCoeff.comp L.faceTaylor).comp ι,
    fun x => by
      change MvPowerSeries.constantCoeff (L.faceTaylor (ι (algebraMap R A x))) = _
      rw [square, L.faceTaylor_base]
      exact (p.U.isTaylor_taylor p.M.q).1 (φ x)⟩
  have centre (r : A) := a.initial.eval_horizontal _ (L.faceSeries_horizontal (ι r))
  have hz (r : A) : Absolute v.cHom z (F₀ r) := (absolute_rename ..).mpr (centre r).1
  have hr (x) : L.faceSeries x ∈ p.s.Rooted :=
    fun i hi b _ => (L.faceSeries_horizontal x i hi).1 b
  let f := (rename j).comp (p.s.hom.comp ((L.faceSeries.codRestrict _ hr).comp ι))
  let B := absoluteRing v.cHom z ⊓ absoluteRing v.cHom w
  let t' := f.codRestrict B (fun r => ⟨hz r, hw r⟩)
  have comm (x : R) : t' (algebraMap R A x) = (a.chart φ u paid).ρ x := by
    refine Subtype.ext ?_
    change rename j (p.s.run (L.faceSeries (ι (algebraMap R A x)))) = _
    rw [square, L.faceSeries_base]
    exact (a.chart_read φ u paid x 0).1.symm
  let s : Sol (a.chart φ u paid).ρ A := ⟨t', comm⟩
  have first (r : A) : v.cHom (t r) = eval v.cHom z (s r).val := by
    change v.cHom (MvPowerSeries.constantCoeff (L.faceTaylor (ι r))) = eval v.cHom z (F₀ r)
    rw [eval_rename, (centre r).2]
    rw [MarkedChart.RoomLift.faceSeries, RingHom.comp_apply, coeff_zero_sew]
    simp [MvPowerSeries.constantCoeff_rename]
  let y := atParameter τ (σ := v.cHom) (z := w)
    (B := absoluteRing v.cHom z ⊓ absoluteRing v.cHom w) inf_le_right
  have eq := (a.chart φ u paid).through_section τ Q t s (s.map y) first (fun _ => rfl)
  exact ⟨t, fun _ => rfl, fun r => RingHom.congr_fun eq r⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Placed
