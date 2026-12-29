import SectionConjecture.LogBound.SeedEstimates.DetectorChart
import SectionConjecture.LogBound.SeedEstimates.DetectorLimit
import SectionConjecture.LogBound.SeedEstimates.DetectorPeriod
import SectionConjecture.LogBound.SeedEstimates.PlanWindow

/-!
# The root of the detector on a compact set of actual returns

The paired occurrence has one moving and one constant leg at the same
return. Recover the detector by the prescribed restriction and two images.
Only the marked endpoints have to form a compact family.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (push std)
open Transport Period GrowthBounds SeedCategory Pivot NodeFrame FlagRealization
open scoped Classical PowerSeries LaurentSeries Kronecker

variable [Tangent.Current] {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {H : Hall} {w : DetectorData X Y} {f : Pass H X.X.H} {a : Y.ι} {c : H.A}
    {i : Starts X} (r : Ray w f a c) {d : ℕ}

/-- The analytic matrix at the paired occurrence of the plan. -/
def pairedLegs (w : DetectorData X Y) (f : Pass H X.X.H) (a : Y.ι) (c : H.A)
    (p : EmbeddingReturn H) (z : ℂ) :=
  horizontalLeg Y ((w.j.comp f).lift p.y) (Pi.single a (H.eval p.y c)) z ⊗ₖ
    ((horizontalLeg Y ((w.j.comp f).lift p.y) 0 z)⁻¹)ᵀ

/-- Apply the ordered calculation on one actual ray. All choices through the
output grading are independent of the compact family. -/
theorem Ray.root_window [HodgeMetric.Rules] (h : Y.Good d)
    (unit : IsUnit (f.ψ (denominator w))) (act : Actions w f i)
    (epi : w.π.Epi) (mono : i.Mono) :
    ∃ l : r.input.Chart, (∀ j k : n, l.deg (j, k) = Y.e j - Y.e k) ∧
      ∃ x : H.A, x ≠ 0 ∧ ∃ (m : ℕ) (e : Fin m ≃ n.α) (b : Fin m → ℤ),
      ∀ V : Set (EmbeddingReturn H), V.Nonempty →
        IsCompact ((fun p : EmbeddingReturn H => p.y) '' V) →
        (∀ p ∈ V, (w.j.comp f).lift p.y ∈ Y.S) → (∀ p ∈ V, H.eval p.y x ≠ 0) →
        ∃ (ρ C : ℝ) (Ψ : EmbeddingReturn H → ℂ → Matrix (Fin m) (Fin m) ℂ),
          0 < ρ ∧ 0 < C ∧ FrameFamilyBounds V b Ψ ρ C ∧
          ∀ p ∈ V, Puncture p (r.plan act) ((r.plan act).read l (pairedLegs w f a c) p) ∧
            (∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ →
              (r.plan act).read l (pairedLegs w f a c) p z =
                push (basisMap ℂ e) (push (Ψ p z) (std b))) ∧
            Antitone (r.recovered i ℂ (H.eval p.y)).sp ∧
            push (shot w f p).P.val (r.recovered i ℂ (H.eval p.y)).sp =
              push (basisMap ℂ e) (push (Ψ p 0) (std b)) ∧
            push (basisMap ℂ e) (push (Ψ p 0) (std b)) = (shot w f p).M.F := by
  let y : EmbeddingReturn H → H.Mark := fun p => p.y
  let : TopologicalSpace (EmbeddingReturn H) := TopologicalSpace.induced y inferInstance
  have hy : Topology.IsInducing y := ⟨rfl⟩
  obtain ⟨l, hl, hU⟩ := r.detector_chart h unit (Fintype.equivFin n.α)
    (Fintype.equivFin _).symm
  obtain ⟨x, hx, m, e, b, hW⟩ := (r.plan act).window l
  refine ⟨l, hl, x, hx, m, e, b, ?_⟩
  intro V hv hc hs hn
  have hc' (t : H.A) : ContinuousOn (fun p : EmbeddingReturn H => H.eval p.y t) V :=
    ((Sol.continuous_apply t).comp (H.loc.continuous.comp hy.continuous)).continuousOn
  have hu := hU (y '' V) hc (by rintro _ ⟨p, hp, rfl⟩; exact hs p hp) V
    (fun p hp => ⟨p, hp, rfl⟩)
  obtain ⟨ρ, C, Ψ, hρ, hC, hΨ, hr⟩ := hW V hv (hy.isCompact_iff.mpr hc) hc' hn
    (pairedLegs w f a c) hu (shot_bounds h unit V hc hs)
  refine ⟨ρ, C, Ψ, hρ, hC, hΨ, ?_⟩
  intro p hp
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hr p hp
  exact ⟨h₀, h₁, h₂, h₃, h₃.symm.trans (r.recovered_center unit act h.adapts epi mono p)⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
