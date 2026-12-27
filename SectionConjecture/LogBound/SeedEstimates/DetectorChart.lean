import SectionConjecture.LogBound.SeedEstimates.PlanCharts
import SectionConjecture.LogBound.SeedEstimates.DetectorSeries
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Frames

/-!
# The formal chart of a paired detector

For M3 the formal frame, its ordering and its degrees are fixed before the compact
window. Both horizontal legs are at the same mark. Their paired bounds are read in
the fixed numbering, and their Taylor identities in the original coordinates.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period GrowthBounds SeedCategory Pivot NodeFrame
open scoped Classical PowerSeries LaurentSeries Kronecker

variable {m k : ℕ}

private theorem pair_order {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (e : I ≃ Fin m) (t : Fin k ≃ Fin m × Fin m) (A B : Matrix I I R) :
    let o := t.trans (Equiv.prodCongr e.symm e.symm)
    (A ⊗ₖ (B⁻¹)ᵀ).submatrix o o =
      pairMatrix t (A.submatrix e.symm e.symm) (B.submatrix e.symm e.symm) := by
  dsimp only [pairMatrix]
  rw [inv_submatrix_equiv]
  rfl

variable [Tangent.Current] {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {H : Hall} {w : DetectorData X Y} {f : Pass H X.X.H} {a : Y.ι} {c : H.A}
    (r : Ray w f a c) {d : ℕ}

/-- The two formal matrices only use the adapted gauge. The admissible set
of marks and numerical cusp bound can therefore be supplied after the chart. -/
theorem Ray.detector_chart_on [HodgeMetric.Rules] (adapt : Y.V.Adapts Y.g Y.e)
    (unit : IsUnit (f.ψ (denominator w))) (e : n ≃ Fin m) (t : Fin k ≃ Fin m × Fin m) :
    ∃ l : r.input.Chart, (∀ i j : n, l.deg (i, j) = Y.e i - Y.e j) ∧
      ∀ (S : Set Y.B.D.Mark) (k' d : ℕ),
      ({ Y with S := S, K := k' } : HodgeEstimate n).Good d →
      ∀ (W : Set H.Mark), IsCompact W → (∀ x ∈ W, (w.j.comp f).lift x ∈ S) →
      ∀ (V : Set (EmbeddingReturn H)), (∀ p ∈ V, p.y ∈ W) →
        l.Bounds (fun p => H.eval p.y) (fun p z =>
          horizontalLeg Y ((w.j.comp f).lift p.y) (Pi.single a (H.eval p.y c)) z ⊗ₖ
          ((horizontalLeg Y ((w.j.comp f).lift p.y) 0 z)⁻¹)ᵀ) V := by
  obtain ⟨A, B, hA, hB, hs⟩ := r.series_pair adapt unit
  let o : Fin k ≃ n.α × n.α := t.trans (Equiv.prodCongr e.symm e.symm)
  let g : n.α × n.α → ℤ := fun j => Y.e j.1 - Y.e j.2
  let T := glTens (hA.unit, glDual hB.unit)
  have hf {K : Type} [Field K] (ψ : H.A →+* K) :
      r.input.flag K ψ = framed (spec ψ T.val) g := by
    let τ : H.A⟦X⟧ →+* K⸨X⸩ := (algebraMap K⟦X⟧ K⸨X⸩).comp (PowerSeries.map ψ)
    change (r.active K ψ).F.tensor (dualF (idle w f K ψ).F) = _
    rw [FormalTransport.F, FormalTransport.F, (hs ψ).1, (hs ψ).2]
    change (framed (GeneralLinearGroup.map τ hA.unit).val Y.e).tensor
      (dualF (framed (GeneralLinearGroup.map τ hB.unit).val Y.e)) =
      framed (GeneralLinearGroup.map τ (glTens (hA.unit, glDual hB.unit))).val g
    rw [map_glTens, map_glDual, dual_framed, tensor_framed]
    simp only [g, sub_eq_add_neg, Pi.neg_apply]
  let l : r.input.Chart := ⟨k, o, g, T, hf⟩
  refine ⟨l, fun _ _ => rfl, ?_⟩
  intro S k' d h W hW hS V hV
  let Y' : HodgeEstimate n := { Y with S := S, K := k' }
  let w' : DetectorData X Y' := { j := w.j, π := w.π, u := w.u, t := w.t, dec := w.dec }
  let r' : Ray w' f a c := ⟨r.line, r.init, r.constants, r.along, r.fixed⟩
  obtain ⟨A', B', _, _, hs', _, ht, ρ, C, _, hρ, hC, _, hb, _⟩ :=
    r'.paired_window h unit W e t hW hS
  let ι := algebraMap H.A (FractionRing H.A)
  have hi := PowerSeries.map_injective ι (IsFractionRing.injective H.A (FractionRing H.A))
  have ea : A' = A := Matrix.map_injective hi ((hs' ι).1.symm.trans (hs ι).1)
  have eb : B' = B := Matrix.map_injective hi ((hs' ι).2.symm.trans (hs ι).2)
  subst A'
  subst B'
  let U (x : H.Mark) (z : ℂ) :=
    horizontalLeg Y ((w.j.comp f).lift x) (Pi.single a (H.eval x c)) z ⊗ₖ
      ((horizontalLeg Y ((w.j.comp f).lift x) 0 z)⁻¹)ᵀ
  have hu (x : H.Mark) (z : ℂ) :
      (U x z).submatrix o o =
        pairMatrix t (arm Y (w.j.comp f).lift (fun y => Pi.single a (H.eval y c)) e x z)
          (arm Y (w.j.comp f).lift (fun _ => 0) e x z) := pair_order e t _ _
  have he : T.val.submatrix o o =
      pairMatrix t (A.submatrix e.symm e.symm) (B.submatrix e.symm e.symm) := by
    simp only [T, glTens_val, glDual_val, GeneralLinearGroup.coe_inv, IsUnit.unit_spec]
    exact pair_order e t A B
  refine ⟨?_, ρ, C, hρ, hC, ?_⟩
  · intro p hp i j
    obtain ⟨i, rfl⟩ := o.surjective i
    obtain ⟨j, rfl⟩ := o.surjective j
    change taylorSeries 0 (fun z => (U p.y z).submatrix o o i j) =
      PowerSeries.map (H.eval p.y) (T.val.submatrix o o i j)
    simp only [hu, he]
    exact ht p.y (hV p hp) i j
  · change FrameFamilyBounds V (g ∘ o) (fun p z => (U p.y z).submatrix o o) ρ C
    simp only [hu]
    exact fun p hp => hb p.y (hV p hp)

/-- One chart for the ordinary paired occurrence, valid on all compact windows
in the gauge domain. The second leg is constant and contributes the dual grading. -/
theorem Ray.detector_chart [HodgeMetric.Rules] (h : Y.Good d)
    (unit : IsUnit (f.ψ (denominator w))) (e : n ≃ Fin m) (t : Fin k ≃ Fin m × Fin m) :
    ∃ l : r.input.Chart, (∀ i j : n, l.deg (i, j) = Y.e i - Y.e j) ∧
      ∀ (W : Set H.Mark), IsCompact W → (∀ x ∈ W, (w.j.comp f).lift x ∈ Y.S) →
      ∀ (V : Set (EmbeddingReturn H)), (∀ p ∈ V, p.y ∈ W) →
        l.Bounds (fun p => H.eval p.y) (fun p z =>
          horizontalLeg Y ((w.j.comp f).lift p.y) (Pi.single a (H.eval p.y c)) z ⊗ₖ
          ((horizontalLeg Y ((w.j.comp f).lift p.y) 0 z)⁻¹)ᵀ) V := by
  obtain ⟨l, deg, all⟩ := r.detector_chart_on h.adapts unit e t
  exact ⟨l, deg, all Y.S Y.K d h⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
