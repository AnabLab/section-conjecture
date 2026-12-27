import SectionConjecture.LogBound.SeedEstimates.CentreBasis
import SectionConjecture.LogBound.SeedEstimates.CompactBounds
import SectionConjecture.LogBound.SeedEstimates.OutputSeries

/-!
# A common analytic image frame for all marked evaluations

For M3 the order and rank data come from the algebraic chart. Compactness
gives uniform bounds on the finite list of functions and their chosen
units. Analytic saturation now applies with a single radius and its
output has precisely the prescribed algebraic series.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.NodeFrame

open OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
open Filter Topology Metric PowerSeries
open scoped PowerSeries

variable {m n : ℕ} {R α : Type} [CommRing R]

private theorem deriv_zero {g : ℂ → ℂ} {k : ℕ} (h : coeffAt g k = 0) :
    iteratedDeriv k g 0 = 0 :=
  (div_eq_zero_iff.mp h).resolve_right (by exact_mod_cast Nat.factorial_ne_zero k)

/-- N2 and its order tests, with one analytic shrinking for a compact marked family.
W can contain both centres and be a finite disjoint union of marked compact subcharts.
Use R = Localization.Away h after exists_graded_open. -/
theorem compact_image [TopologicalSpace α]
    (q : GradedChoice m n) (d : Fin m → ℤ)
    (f : Matrix (Fin n) (Fin m) R) (P : Matrix (Fin m) (Fin m) R⟦X⟧)
    (tests : q.Tests d (f.map PowerSeries.C * P))
    (W : Set α) (hW : IsCompact W) (φ : α → R →+* ℂ)
    (hc : ∀ x, ContinuousOn (fun y => φ y x) W)
    (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ) {r C : ℝ} (hr : 0 < r)
    (hb : FrameFamilyBounds W d Φ r C) (hs : HasSeriesFrame W φ P Φ) :
    ∃ r' C' c₁ : ℝ, 0 < r' ∧ r' ≤ r ∧ 0 < C' ∧ 0 < c₁ ∧
      ∃ Ψ : α → ℂ → Matrix (Fin n) (Fin n) ℂ,
      FrameFamilyBounds W q.e Ψ r' C' ∧
      HasSeriesFrame W φ (q.output (f.map PowerSeries.C * P)) Ψ ∧
      (∀ y ∈ W, ∀ i j, Ψ y 0 i j =
        Matrix.mulVec (stepProj0 (f.map (φ y)) Φ q.e q.σ q.ρ q.a (q.e j) y) (q.vector j) i) ∧
      (∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r' → ∀ i j, Ψ y s i j =
        Matrix.mulVec (stepProj (f.map (φ y)) Φ q.e q.σ q.ρ (q.e j) y s) (q.vector j) i) ∧
      (∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r' →
        Shows (push (f.map (φ y)) (push (Φ y s) (std d))) q.e (Ψ y s)) ∧
      (∀ y ∈ W, ∀ p (x : Fin n → ℂ), x ∈ push (Ψ y 0) (std q.e) p ↔
        ∃ w : ℂ → Fin n → ℂ, AnalyticAt ℂ w 0 ∧
          (∀ᶠ s in 𝓝[≠] 0, w s ∈ push (f.map (φ y)) (push (Φ y s) (std d)) p) ∧ w 0 = x) ∧
      ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → ‖s‖ < r' →
        c₁ * ‖s‖ ^ q.b ≤ ‖(((Ψ y s)⁻¹ * f.map (φ y) * Φ y s).submatrix id q.σ).det‖ := by
  let B := f.map PowerSeries.C * P
  let det₀ := ((q.output B).map constantCoeff).det
  let full := coeff q.b (B.submatrix id q.σ).det
  let T := Set.range fun ij : Fin n × Fin m => f ij.1 ij.2
  let U := insert det₀ (insert full (Set.range (q.leadAt B)))
  have hu : U.Finite := ((q.finite_leads B tests.bounded).insert _).insert _
  have units : ∀ x ∈ U, IsUnit x := by
    rintro _ (rfl | rfl | ⟨p,rfl⟩)
    · exact tests.basis
    · exact tests.fullLead
    · exact tests.lead p
  obtain ⟨F,c,_,hc',hF,hU⟩ :=
    compact_bounds W hW φ hc T U (Set.finite_range _) hu units
  have ha (y) (hy : y ∈ W) : ∀ i j, AnalyticAt ℂ (fun s => Φ y s i j) 0 :=
    hb.analyticAt hy (by simpa using hr)
  obtain ⟨A,hA⟩ := tests.bounded
  have hsat := saturate_of_orders W d Φ hr hb (fun y => f.map (φ y))
    (F := F) (fun y hy i j => hF y hy _ ⟨(i,j), rfl⟩)
    q.e q.σ tests.degree q.ρ q.vector q.a hA q.b hc' hc'
    (fun _ hy _ _ hz p => q.rank_fullBlock f tests.rank hr hb hs hy hz p)
    (by
      intro y hy p τ k hk
      apply deriv_zero
      rw [q.coeffAt_stepMinor f hs hy (ha y hy), tests.low p τ k hk, map_zero])
    (by
      intro y hy p
      rw [q.coeffAt_stepMinor f hs hy (ha y hy)]
      exact hU y hy _ (.inr (.inr ⟨p,rfl⟩)))
    (by
      intro y hy k hk
      apply deriv_zero
      rw [q.coeffAt_full f hs hy (ha y hy), tests.fullLow k hk, map_zero])
    (by
      intro y hy
      rw [q.coeffAt_full f hs hy (ha y hy)]
      exact hU y hy _ (.inr (.inl rfl)))
    (by
      intro y hy
      rw [q.central_det f tests hs hy (ha y hy)]
      exact hU y hy _ (.inl rfl))
  obtain ⟨r',C',c₁,hr',hle,hC',hc₁,Ψ,hΨ,h0,hproj,showF,sat,split⟩ := hsat
  refine ⟨r',C',c₁,hr',hle,hC',hc₁,Ψ,hΨ,?_,h0,hproj,showF,sat,split⟩
  refine output_series q d f P tests W φ Φ Ψ ha
    (fun _ hy => hΨ.analyticAt hy (by simpa using hr')) hs ?_
  intro y hy
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr')]
    with s hs' hz
  exact hproj y hy s hs' (mem_ball_zero_iff.mp hz)

end SectionConjecture.LogBound.SeedEstimates.NodeFrame
