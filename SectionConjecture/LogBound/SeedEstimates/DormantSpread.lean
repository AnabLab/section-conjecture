import SectionConjecture.LogBound.SeedEstimates.DormantColumns
import SectionConjecture.LogBound.SeedCategory.CompareColumns
import SectionConjecture.LogBound.SeedCategory.LeafColumns
import OAI.AlgebraicGeometry.ZilberPink.Availability.HodgeCocharacter
import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Comparison

/-!
# A single de Rham frame for the dormant tape

A generic complex mark sees the Hodge filtration. The column descriptions
descend goodness to the fraction field. Clear a frame there and use the
column tests to spread the whole filtration onto a principal open.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Function SeedCategory.Pivot
open FlagInterpolation (push push_mul push_one std)
open scoped PowerSeries LaurentSeries

variable {R P I : Type} [CommRing R] [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
private theorem columns_scale {F : FlagFamily R I} (cols : ∀ j, HasColumns F j)
    {K L : Type} [Field K] [Field L] (π : R →+* K) (σ : K →+* L) :
    (F K π).vecScale (LaurentSeries.mapHom σ) = F L (σ.comp π) := by
  funext j
  obtain ⟨r, ι, fr, fi, A, S, _, h⟩ := cols j
  obtain ⟨a, ha⟩ := h π
  have same : ∀ u ∈ S, (σ.comp π) u = 0 ↔ π u = 0 :=
    fun u _ => map_eq_zero_iff σ σ.injective
  change vecSpan (LaurentSeries.mapHom σ) (F K π j) = _
  rw [ha π (fun _ _ => Iff.rfl), ha (σ.comp π) same, vecSpan_range]
  have e : (spec π (A a)).map (LaurentSeries.mapHom σ) = spec (σ.comp π) (A a) :=
    Matrix.ext fun i t => LaurentSeries.mapHom_coe σ (PowerSeries.map π (A a i t))
  rw [e]

namespace DormantColumns

private theorem good_at_mark {B : PointComparison I} {F : ModuleFlag ℂ I}
    (h : push B.P.val F = B.M.F) : F.Good := by
  obtain ⟨g, d, _, e⟩ := exists_hue_mu B.M
  have eq : F = framed (B.P⁻¹.val * g.val) d := by
    change F = push (B.P⁻¹.val * g.val) (std d)
    change B.M.F = push g.val (std d) at e
    rw [push_mul, ← e, ← h, ← push_mul, Units.inv_mul, push_one]
  rw [eq]
  exact ModuleFlag.frame_good ((B.P⁻¹).isUnit.mul g.isUnit) d

set_option maxHeartbeats 400000 in
omit [DecidableEq I] in
private theorem fraction_good [IsDomain R] (U : DormantFamily R I)
    (cols : ∀ j, HasColumns (dormantSeries U) j)
    (a : R →+* ℂ) (ha : Injective a) (hu : (U ℂ a).Good) :
    (U (FractionRing R) (algebraMap R (FractionRing R))).Good := by
  let K := FractionRing R
  let π := algebraMap R K
  let f : MarkedSystems.Limits.Aspect R ℂ := ⟨a, ha⟩
  let σ : K →+* ℂ := f.lift
  have e : σ.comp π = a := RingHom.ext fun r => f.lift_ι r
  apply (ModuleFlag.scale_good (algebraMap K K⸨X⸩) _).mp
  change (dormantSeries U K π).Good
  apply (ModuleFlag.scale_good (LaurentSeries.mapHom σ) _).mp
  rw [columns_scale cols π σ, e]
  exact (ModuleFlag.scale_good (algebraMap ℂ ℂ⸨X⸩) _).mpr hu

omit [DecidableEq I] in
private theorem extend_frame (A : Matrix I I R) (d : I → ℤ)
    {L : Type} [Field L] (ψ : R →+* L) :
    (framed (A.map ψ) d).vecScale (algebraMap L L⸨X⸩) =
      framed (spec ψ (A.map (PowerSeries.C : R →+* R⟦X⟧))) d := by
  rw [ModuleFlag.scale_frame]
  apply congrArg (fun M => framed M d)
  apply Matrix.ext
  intro i j
  simp only [spec, Matrix.map_apply, PowerSeries.map_C]
  exact IsScalarTower.algebraMap_apply L L⟦X⟧ L⸨X⸩ _

variable {φ : P → R →+* ℂ} {X : P → PointComparison I}

set_option maxHeartbeats 400000 in
/-- One regular matrix in the coordinate ring, with fixed degrees, works for
all the actual returns in the same principal open. -/
theorem frame_open [IsDomain R] [IsNoetherianRing R] (h : DormantColumns φ X)
    (q : P) (hq : Injective (φ q)) :
    ∃ (e : R) (A : Matrix I I R) (d : I → ℤ), e ≠ 0 ∧
      ∀ p, φ p e ≠ 0 → IsUnit (A.map (φ p)) ∧
        (X p).M.F = push ((X p).P.val * A.map (φ p)) (std d) := by
  obtain ⟨U, ⟨steps, cols⟩, read⟩ := h
  let π := algebraMap R (FractionRing R)
  have hπ : Injective π := IsFractionRing.injective ..
  obtain ⟨M, d, hM⟩ :=
    (fraction_good U cols (φ q) hq (good_at_mark (B := X q) (read q))).exists_framed
  obtain ⟨A, c, hc, hA, hu⟩ := MarkedSystems.Limits.clearBoard (nonZeroDivisors R) M.isUnit
  let B := A.map (PowerSeries.C : R →+* R⟦X⟧)
  have eq : dormantSeries U (FractionRing R) π = framed (spec π B) d := by
    rw [← extend_frame A d π]
    unfold dormantSeries
    rw [hM, hA, ModuleFlag.frame_smul hc.ne_zero]
  obtain ⟨e, he, spread⟩ := steps.agree_on_open (FiniteSteps.of_frame B d)
    cols (HasColumns.of_frame B d) π hπ eq
  refine ⟨e * A.det, A, d, mul_ne_zero (ne_zero_of_map he) (ne_zero_of_map hu.ne_zero), ?_⟩
  intro p hp
  rw [map_mul, mul_ne_zero_iff] at hp
  have hF : U ℂ (φ p) = framed (A.map (φ p)) d := by
    apply ModuleFlag.scale_injective (algebraMap ℂ ℂ⸨X⸩)
    exact (spread (φ p) hp.1).trans (extend_frame A d (φ p)).symm
  constructor
  · rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr hp.2
  · rw [← read p, hF, push_mul]
    rfl

end DormantColumns
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
