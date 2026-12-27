import SectionConjecture.LogBound.SeedEstimates.Horizontal
import SectionConjecture.LogBound.PointEndpoint.JointPrice
import SectionConjecture.LogBound.PriceChange.MovingBudget

/-!
# Registered horizontal readings of a priced wire

Trmark 386–425. Use exactly the field tests, slope and zero slots
of the moving wire. The displacement is the normalization of the
substituted Taylor expansion, also at the two arguments of a
projected path. No assumption that all the axes move is needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds Transport PeriodCalibration
open DiagramBounds FourierGates VolumeComparison Puiseux Arith MovingGates
open MarkedCharts.LevelFactors PointEndpoint LocalSplitting
open scoped Grid Alphabet

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (p : Wire b ℓ σ) {R I : Type} [CommRing R] (φ : R →+* p.S.A) (u : I → Rˣ)
    {N : ℕ} (paid : PaidUnits p.U p.M N (fun i => Units.map φ.toMonoidHom (u i)) p.w)

/-- The reading of a horizontal unit after the original wire substitution. -/
def unitRead (i : I) := p.s.run (p.U.baseSeries p.M.q (φ (u i)))

theorem unitRead_nonneg (i : I) : ∀ j ∈ (p.unitRead φ u i).support, 0 ≤ j :=
  run_support_nonneg p.s (baseSeries_nonneg p.U p.M.q _)

theorem unitRead_factor (i : I) :
    p.unitRead φ u i = HahnSeries.C (p.M.q (φ (u i))) * (1 + relative (p.unitRead φ u i)) := by
  have hc : (p.unitRead φ u i).coeff 0 = p.M.q (φ (u i)) :=
    (coeff_run_zero p.s _).trans (baseSeries_coeff_zero _ _ _)
  rw [← hc]
  exact (factor _ (hc.symm ▸ (((u i).isUnit.map φ).map p.M.q).ne_zero)).symm

variable {K : Type} [Field K] [NumberField K] (ψ : K →+* qbar)
    (cover : ↑p.routeTest ⊆ Set.range ψ) (inputs : p.InputsOver ψ)

include cover inputs in
/-- The marking test already covers the initial Taylor coefficients.
Use just vertex zero for all the horizontal units. -/
theorem unitRead_mem (i : I) : p.unitRead φ u i ∈ Set.range (up ψ) := by
  have hv := (Route.field_test p.M p.U p.r).choose_spec ψ cover p.γ 0
    (algebraMap p.S.C.B p.M.F.A (algebraMap p.S.A p.S.C.B (φ (u i))))
  rw [(p.γ 0).2.base] at hv
  exact run_mem ψ p.s _ hv inputs

/-- The displacement in the field that was chosen for this wire. -/
def motion (i : I) := down ψ (relative (p.unitRead φ u i))

include cover inputs

theorem motion_based (i : I) : Based (p.motion φ u ψ i) :=
  based_down ψ (p.unitRead_mem φ u ψ cover inputs i) (p.unitRead_nonneg φ u i)

theorem motion_up (i : I) : up ψ (p.motion φ u ψ i) = relative (p.unitRead φ u i) :=
  recover ψ (p.unitRead_mem φ u ψ cover inputs i)

include paid in
/-- The same budget as the original gate, including the places where
the time slot is free. This works for every embedding of the field. -/
theorem motion_bill (D : ℕ) (v : Option Nat.Primes) (τ : K →+* completedAt v) (i : I) :
    Bill p.e v τ ((p.wireBudget ψ D).h v τ) 0 (-10 * wild v N) (p.motion φ u ψ i) := by
  have hm : OnM ψ (box (relative (p.unitRead φ u i))) :=
    Matrix.ext fun _ _ => p.motion_up φ u ψ cover inputs i
  refine press_quote_zero ψ (p.zeroSlots v) p.v.s hm ?_
  intro a ha
  subst v
  have H : Bill p.e a.base a.cHom (p.v.h a) 0 (-10 * wild a.base N)
      (relative (p.unitRead φ u i)) := paid a p.s p.v p.e p.fits i
  refine H.quote.mono ?_ (zeroOn_nonneg (p.v.s.nonneg a)) le_rfl le_rfl
  intro j
  by_cases hj : j ∈ p.zeroSlots a.base
  · simp [p.zeroSlots_spec a j hj, zeroOn, hj]
  · rw [zeroOn_of_not_mem hj]
    exact p.v.hs a j

omit cover inputs

variable {p} {v : Emb qbar} {z w : p.A → completedAt v.base}

include paid in
private theorem raw_bill (i : I) :
    Bill p.e v.base v.cHom (p.v.h v) 0 0 (relative (p.unitRead φ u i)) :=
  (paid v p.s p.v p.e p.fits i).mono_b (by have := wild_nonneg v.base N; linarith)

/-- The chart end needed by the receiver, on the original vertex path.
Its normalized series is computed on the wire itself. -/
def InsidePair.paidEnd (h : p.InsidePair v z w) (hz : p.HorizontalCentre z)
    (paid : PaidUnits p.U p.M N (fun i => Units.map φ.toMonoidHom (u i)) p.w) :
    ChartEnd u (p.M.q.comp φ) v.cHom p.A :=
  h.horizontal hz φ u (fun i => relative (p.unitRead φ u i))
    (fun i => based _ (p.unitRead_nonneg φ u i)) (raw_bill φ u paid) (p.unitRead_factor φ u)

/-- Read the series before extracting roots, as in the specialization
of the two receiver lifts. -/
theorem InsidePair.paidEnd_read (h : p.InsidePair v z w) (hz : p.HorizontalCentre z)
    (paid : PaidUnits p.U p.M N (fun i => Units.map φ.toMonoidHom (u i)) p.w) (x : R) :
    ((h.paidEnd φ u hz paid).ρ x).val = p.s.run (p.U.baseSeries p.M.q (φ x)) :=
  h.vertex_base 0 (φ x)

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
