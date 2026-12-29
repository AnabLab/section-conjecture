import SectionConjecture.LogBound.SeedEstimates.IssuedCrossing
import SectionConjecture.LogBound.SeedEstimates.DiskFoot
import SectionConjecture.LogBound.LocalSplitting.PassiveStep
import SectionConjecture.LogBound.SeedEstimates.RetainedWires

/-!
# Horizontal visits after the passive displacement

Trmark 155–220. Take the initial chart margin before applying the
displacement estimate. Use the same final point for the motion of the
issued table and all horizontal samples of that table. Return the
crossing and the two remaining bounds used at an occupied bin.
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

variable (a : StopsTable D F level β n₀)
    (hr : (u.X.route (word u.tour.order) (fun _ => Equiv.refl Unit)).Fit a.M)
    (g₀ : Vertex I u.tour.m → a.M.G) (w : MovingGates.Ink (D.coords C 0 (F.levels n₀)).Var)
    (lit : ∀ γ : (u.X.route (word u.tour.order) (fun _ => Equiv.refl Unit)).Markings
      a.M (D.coords C 0 (F.levels n₀)),
      Lit w (u.X.route (word u.tour.order) (fun _ => Equiv.refl Unit)) γ)
    {A' E : Type} [Fintype A'] [DecidableEq A'] [Fintype E] {d : Axes A'}
    {K₀ : IntermediateField ℚ qbar} (v : Axes.Inputs d K₀ E)
    (f' : Axes.Increments (D.coords C 0 (F.levels n₀)) E)
    (e : A' → ℕ+) (c B : Airy qbar) (l : ℕ) (Z : Option Nat.Primes → Finset A')
    (hf : (v.plug f').Fits (rootOrders a.M (D.coords C 0 (F.levels n₀))) e none w
      ((v.plug f').after E w c B l Z))
    {ℓ : PrescribedBranch ℂ} (τ : qbar →+* ℂ) (hd : a.M.e = ℓ.d)
    (depth : A' → ℝ) (hs : depth d.sigma = ℓ.S true) (hc : depth d.cusp = ℓ.S false)
    (phase : A' → Circle) (jets : ℕ) {K₁ : Region}

open HodgeBounds.DiagramBounds Specialize Transport.PeriodCalibration Wire.Letters HodgeState
open scoped Grid Alphabet
open LocalSplitting Arith

variable [Tangent.Current]
    (present : Nonempty H.Fibre) (size : K₁.len ≤ level)
    (cover : IsCoveringMap (id : (D.orderedHall σ z hσ).Pt → (D.orderedHall σ z hσ).Pt))
    (room : (issuedWire (L := ⟨FI.of I, K₁⟩) u.X (word u.tour.order) hr g₀
      (issuedLaws a.M) w lit v f' e c B l Z hf τ hd depth hs hc phase jets
      (fun _ _ => 1) (fun _ _ _ => 1)).Room)
    (wet : (issuedWire (L := ⟨FI.of I, K₁⟩) u.X (word u.tour.order) hr g₀
      (issuedLaws a.M) w lit v f' e c B l Z hf τ hd depth hs hc phase jets
      (fun _ _ => 1) (fun _ _ _ => 1)).Wet)
    {D₀ r ε η : ℝ} {U₁ : J → Set (D.orderedHall σ z hσ).Pt}
    (vis : u.InRegions ρ V₁ D₀ r ε U₁)
    (inside : TowerStops.OnDisks
      (Y₀ := fun j => ↥(closedBall (0 : Fin (g + (model G).dim) → ℂ) (R₀ j)))
      (χ := fun j y => χ j y.val) disk
      (fun j => ⟨0, mem_closedBall_self (pos j).le⟩) η U₁)
    (le : η ≤ ε) (j : J) (fits : η ≤ R₀ j)
    (cont : ∀ a, ContinuousOn (fun x => χ j x a) (closedBall 0 (R₀ j)))
    (coords : ∀ x ∈ closedBall 0 (R₀ j), ∀ i,
      χ j x (A.chart (MvPolynomial.X i)) =
        (σ.comp (ρ j).toRingHom) (f (MvPolynomial.X i)) + x i)
    (fixed : ∀ x ∈ closedBall 0 (R₀ j), ((χ j x).comp D.ev).comp
      (algebraMap (D.orderedHall σ z hσ).E (D.orderedHall σ z hσ).A) =
      algebraMap (D.orderedHall σ z hσ).E ℂ)
    {x₀ x₁ : Fin (g + (model G).dim) → ℂ}
    (base : (χ j x₀).comp D.ev = τ.comp β)
    (margin : ‖x₀‖ < η / 2)
    {D₁ : ℝ} (budget : Real.exp (-D₁) ≤ η / 2)
    (θ : Spin)
    (move : ∀ i, x₁ i = x₀ i +
      subPt (v.plug f') τ ((issuedWire (L := ⟨FI.of I, K₁⟩) u.X (word u.tour.order) hr g₀
        (issuedLaws a.M) w lit v f' e c B l Z hf τ hd depth hs hc phase jets
        (fun _ _ => 1) (fun _ _ _ => 1)).palette θ) (some i.succ))
    (nonneg : 0 ≤ D₁)
    (passive : PassiveAt v f' e depth τ D₁)
    (small : Real.exp (-ℓ.S true) < η)
    {k₁ : ℝ} {fuel : ThermalData k₁} {temp : Therm} {W : GridW fuel temp}
    {direct : Spin → Smooth I} {r₁ : ℝ}
    (α : ∀ i, Arc (Y.B i))
    (tuple : TupleDisk (J := D.orderedHall σ z hσ) (O := withArcs Y α)
      b arm F.cusp D.ev (Z₀ j) r₁ (δ j) ℓ.d)
    (read : x₁ ∈ closedBall 0 (R₀ j) →
      ReadsTuple (J := D.orderedHall σ z hσ) (R := A.R) (withArcs Y α) b (χ j x₁))
    (home : ∀ z, direct z = placed 1 (direct z))
    (rank : ∀ z, (direct z).B.L < n)
    (hits : ∀ x θ, ∃ s τ, Source.AtAngles ℓ x θ s τ ∧
      (onArcs V α).Hit (RingHom.id ℂ) s τ (direct (DiagramBounds.pair x θ)))
    {speed ε₁ cost H₁ M u₀ t₀ : ℝ} {ng : ℕ}
    (grid : PairingBounds ⟨FI.of I, K₁⟩ V.B W speed ε₁ ng)
    (paid : 1 ≤ cost) (rate : speed ≤ cost) (time : ℓ.S false = cost * k₁)
    (rad : Real.exp (-k₁ / 4) ≤ r₁) (clear : Real.exp (-k₁ / 4) ≤ δ j)
    (sample : Real.exp (-(k₁ ^ t₀)) ≤ δ j) (cut : 4 * Real.exp (-(u₀ * k₁)) ≤ r)
    (large : D₀ ≤ H₁) (price : radius (FI.of I) temp.width M ≤ H₁)
    (columns : ∀ i, BandColumns ⟨FI.of I, K₁⟩ F.chart
      (routes (u.design (ρ i)) u.tour.m) (V₁ i) M)

include room vis inside le fits cont coords fixed base margin budget move nonneg passive small
  tuple read home rank hits grid paid rate time rad clear sample cut large price columns

set_option maxHeartbeats 400000 in
/-- The price applies to the retained roots at the current spin.
Use the same palette in the displacement, the disk and the crossing. -/
theorem TowerStops.retained_along :
    ∃ x : FrameCover.Crossing (F := F.cover cover V₁)
      (u.issue a hr g₀ w lit v f' e c B l Z hf τ hd depth hs hc phase jets present size)
      wet W H₁ direct,
        Real.exp (-(k₁ ^ t₀)) ≤ x.atEnd.δ ∧ 4 * Real.exp (-(u₀ * k₁)) ≤ x.r₀ ∧
          x.Follows α ((χ j x₀).comp D.ev) ((χ j x₁).comp D.ev)
            (fun t => (χ j ((1 - (t : ℝ)) • x₀ + (t : ℝ) • x₁)).comp D.ev) := by
  obtain ⟨hf', held⟩ := passive
  have step := (held (Function.update (Function.update phase d.sigma (θ true))
    d.cusp (θ false))).passive_step nonneg f' (hf'.bound _) x₀ x₁ move
  exact u.crossing_along ρ V₁ pos χ disk a hr g₀ w lit v f' e c B l Z hf τ hd depth hs hc phase jets
    present size cover wet vis inside le j fits cont coords fixed base margin budget θ move step small
    (fun μ zero d₁ h => μ.disk_foot zero d₁ room wet h) α tuple read home rank hits
    grid paid rate time rad clear sample cut large price columns

set_option maxHeartbeats 400000 in
/-- The two bounds used for payment, forgetting the comparison of paths. -/
theorem TowerStops.retained_crossing :
    ∃ x : FrameCover.Crossing (F := F.cover cover V₁)
      (u.issue a hr g₀ w lit v f' e c B l Z hf τ hd depth hs hc phase jets present size)
      wet W H₁ direct,
        Real.exp (-(k₁ ^ t₀)) ≤ x.atEnd.δ ∧ 4 * Real.exp (-(u₀ * k₁)) ≤ x.r₀ := by
  obtain ⟨x, paid₀, paid₁, _⟩ := u.retained_along ρ V₁ pos χ disk a hr g₀ w lit v f' e c B l Z hf
    τ hd depth hs hc phase jets present size cover room wet vis inside le j fits cont coords fixed
    base margin budget θ move nonneg passive small α tuple read home rank hits grid paid rate time rad clear
    sample cut large price columns
  exact ⟨x, paid₀, paid₁⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
