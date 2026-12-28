import SectionConjecture.LogBound.SeedEstimates.IssuedCrossing
import SectionConjecture.LogBound.SeedEstimates.VisitThreshold

/-!
# Simultaneous visit and return windows at the selected lifts

Trmark 155–220. Keep the independently chosen common motion and the
ordered charts on one ball. Choose the passive threshold before the
speeds and the issued wires. Each starting point still has to be in
the inner half of the ball.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet

open SAV OAI.NumberTheory.Transcendence
open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open Vertical AV TorusCharts PeriodBounds HodgeBounds MarkedSystems PuiseuxBounds
open HodgeBounds.FourierGates
open HodgeBounds.CompositeHeights (Airy)
open Transport MarkedCharts TraceCharts RootedSweep HallFrames
open VolumeComparison Puiseux MovingGates Matrix Groups
open scoped Polynomial

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {g N : ℕ} {U₀ : Universal G g} {U : ScalarOpen U₀.family}
    {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] [Algebra K L]
    {H : Centre U N K L} {σ : k →+* ℂ}
    {O : OriginChart G} {r₀ : U₀.family.Normalized O} {ι : Type} {z₀ : ι → O.R}
    {R : Type} [CommRing R] [IsDomain R]
    {f : MvPolynomial (Fin (g + (model G).dim)) k →+* H.ring} {A : RationalChart f}
    {p : H.ring[X] →+* R} {q : R →+* H.ring} {D : MovingChart A p q}
    {z : H.ring →+* ℂ} {hσ : ∀ i : k, z (f (MvPolynomial.C i)) = σ i}
    {C : Cage (D.orderedHall σ z hσ)}
    {I : Type} [Fintype I] [DecidableEq I]
    {P : MarkedLines (D.orderedHall σ z hσ).Pt} {Y : VariationTuple}
    {V : TensorPresentation Y I} {arm : ∀ j, Pass C.W (Y.U j)}
    {place : Placement C P (fun t => t.toRingHom)}
    {n det bound : ℕ} {F : NamedFrame V arm (π := id) place n det bound}
    {n₀ level : ℕ} {β : D.R →+* qbar}

open CuspLine Metric Filter Topology GeneratingLine
open scoped Tangent

attribute [local instance] diskParam

variable {aux : C.aux = 1}
    (u : TowerStops σ r₀ z₀ D F n₀ aux)
    {J : Type} (ρ : J → H.Fibre) (V₁ : J → Set (D.orderedHall σ z hσ).Pt)
    {b : TupleIndex Y → D.R} {Z₀ : J → Set (TupleIndex Y → ℂ)}
    {δ R₀ : J → ℝ} (pos : ∀ j, 0 < R₀ j)
    (χ : J → (Fin (g + (model G).dim) → ℂ) → A.R →+* ℂ)
    (disk : ∀ j, ∀ y : closedBall (0 : Fin (g + (model G).dim) → ℂ) (R₀ j),
      DiskLift (J := D.orderedHall σ z hσ) D.ev C b (χ j y.val) (Z₀ j) (δ j))

/-- The same positive margin works for all lifts of a given table,
including those repeated by later addresses. The first radius is for
the ordered inverse, the second for the common motion. -/
theorem TowerStops.travel_window [Finite J]
    (mem : ∀ j, V₁ j ∈ 𝓝 (P.base (u.y (ρ j))))
    (hδ : ∀ j, 0 < δ j)
    (cont : ∀ j a, ContinuousOn (fun x => χ j x a) (closedBall 0 (R₀ j)))
    (anchor : ∀ j, χ j 0 = (σ.comp (ρ j).toRingHom).comp A.incl)
    (R₁ r₁ : J → ℝ) (common : ∀ j, 0 < R₁ j) (landing : ∀ j, 0 < r₁ j) :
    ∃ (D₀ r ε η D₁ : ℝ) (U₁ : J → Set (D.orderedHall σ z hσ).Pt), 0 ≤ D₀ ∧ 0 < r ∧
      0 < η ∧ η ≤ ε ∧ (∀ j, η ≤ R₀ j ∧ η ≤ R₁ j) ∧ 0 ≤ D₁ ∧
      (∀ B ≥ D₁, Real.exp (-B) ≤ η / 2) ∧ u.InRegions ρ V₁ D₀ r ε U₁ ∧
      TowerStops.OnDisks
        (Y₀ := fun j => ↥(closedBall (0 : Fin (g + (model G).dim) → ℂ) (R₀ j)))
        (χ := fun j y => χ j y.val) disk (fun j => ⟨0, mem_closedBall_self (pos j).le⟩) η U₁ ∧
      ∀ {u₀ t₀ : ℝ}, 0 < u₀ → 0 < t₀ →
        ∀ᶠ k₁ : ℝ in atTop, 1 ≤ k₁ ∧ Real.exp (-k₁ / 4) ≤ 1/8 ∧
          ∀ j, Real.exp (-k₁ / 4) ≤ r₁ j ∧ Real.exp (-k₁ / 4) ≤ δ j ∧
            Real.exp (-(k₁ ^ t₀)) ≤ δ j ∧ 4 * Real.exp (-(u₀ * k₁)) ≤ r ∧
            ∀ {L : TensorBand} {ℓ : PrescribedBranch ℂ} {τ : qbar →+* ℂ}
              {w : Wire L ℓ τ} {D H M : ℝ} {m n₀ C₀ : ℕ},
              w.Issued k₁ D H u₀ t₀ M m n₀ C₀ → Real.exp (-ℓ.S true) < η := by
  obtain ⟨D₀, r, ε, s, U₁, hD, hr, hs, le, ordered, vis, inside⟩ :=
    u.marked_regions ρ V₁ pos χ disk mem hδ cont anchor
  obtain ⟨a, ha, sub⟩ := OAI.NumberTheory.RankCircuits.EC.World.exists_pos_lt common
  let η := min s a
  have posη : 0 < η := lt_min hs ha
  have h : η ≤ s := min_le_left _ _
  obtain ⟨B, hB, small⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds (half_pos posη)))).exists
  refine ⟨D₀, r, ε, η, B, U₁, hD, hr, posη, h.trans le,
    fun j => ⟨h.trans (ordered j), (min_le_right _ _).trans (sub j).le⟩,
    hB, fun x hx => (Real.exp_le_exp.mpr (neg_le_neg hx)).trans small.le, vis, ?_, ?_⟩
  · exact fun j => ⟨h.trans (inside j).1, fun y hy w hw =>
      (inside j).2 y (hy.trans_le h) w (hw.trans_le h)⟩
  intro u₀ t₀ hu ht
  filter_upwards [visit_threshold hu ht r₁ δ (fun _ => r) (fun _ => η)
    landing hδ (fun _ => hr) (fun _ => posη)] with k₁ hk
  refine ⟨hk.1, hk.2.1, fun j => ?_⟩
  obtain ⟨rad, clear, sample, cut, issued⟩ := hk.2.2 j
  exact ⟨rad, clear, sample, cut, fun hw => (issued hw).1⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
