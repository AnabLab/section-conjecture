import SectionConjecture.LogBound.SeedEstimates.CrossingTrace
import SectionConjecture.LogBound.SeedEstimates.VisitWindow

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

/-- A single margin on the actual fibre. Each inverse starts at the
specified lift on the spread. The tag family is fixed before any
choice of levels, addresses or phases. -/
theorem TowerStops.marked_regions [Finite J]
    (mem : ∀ j, V₁ j ∈ 𝓝 (P.base (u.y (ρ j))))
    (hδ : ∀ j, 0 < δ j)
    (cont : ∀ j a, ContinuousOn (fun x => χ j x a) (closedBall 0 (R₀ j)))
    (anchor : ∀ j, χ j 0 = (σ.comp (ρ j).toRingHom).comp A.incl) :
    ∃ (D₀ r ε η : ℝ) (U₁ : J → Set (D.orderedHall σ z hσ).Pt), 0 ≤ D₀ ∧ 0 < r ∧
      0 < η ∧ η ≤ ε ∧ (∀ j, η ≤ R₀ j) ∧ u.InRegions ρ V₁ D₀ r ε U₁ ∧
      TowerStops.OnDisks
        (Y₀ := fun j => ↥(closedBall (0 : Fin (g + (model G).dim) → ℂ) (R₀ j)))
        (χ := fun j y => χ j y.val) disk (fun j => ⟨0, mem_closedBall_self (pos j).le⟩) η U₁ := by
  obtain ⟨D₀, r, ε, η, U₁, hD, hr, hη, le, vis, inside⟩ :=
    u.disk_regions ρ V₁
      (Y₀ := fun j => ↥(closedBall (0 : Fin (g + (model G).dim) → ℂ) (R₀ j)))
      (χ := fun j y => χ j y.val) disk (fun j => ⟨0, mem_closedBall_self (pos j).le⟩)
      mem hδ (fun j a => continuousOn_iff_continuous_domRestrict.mp (cont j a))
      (fun j => congrArg (fun y : A.R →+* ℂ => y.comp D.ev) (anchor j))
  obtain ⟨s, hs, h⟩ := OAI.NumberTheory.RankCircuits.EC.World.exists_pos_lt pos
  have hle := min_le_left η s
  refine ⟨D₀, r, ε, min η s, U₁, hD, hr, lt_min hη hs, hle.trans le,
    fun j => (min_le_right _ _).trans (h j).le, vis, ?_⟩
  exact fun j => ⟨hle.trans (inside j).1, fun y hy w hw =>
    (inside j).2 y (hy.trans_le hle) w (hw.trans_le hle)⟩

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

variable [Tangent.Current]
    (present : Nonempty H.Fibre) (size : K₁.len ≤ level)
    (cover : IsCoveringMap (id : (D.orderedHall σ z hσ).Pt → (D.orderedHall σ z hσ).Pt))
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
    (step : dist x₁ x₀ ≤ Real.exp (-D₁))
    (small : Real.exp (-ℓ.S true) < η)
    (foot : ∀ _ : (u.issue a hr g₀ w lit v f' e c B l Z hf τ hd depth hs hc phase jets
        present size).Motion D.ev (χ j x₁),
      ∀ (_ : D.ev.comp (algebraMap A.R[X] (D.orderedHall σ z hσ).A) = Polynomial.evalRingHom 0)
        (d₁ : DiskLift (J := D.orderedHall σ z hσ) D.ev C b (χ j x₁) (Z₀ j) (δ j)),
        Real.exp (-ℓ.S true) ≤ δ j → ∀ x,
          (d₁.a (swirl (ℓ.S true) (DiagramBounds.pair x 1))).comp
            a.table.base.toRingHom = Wire.foot wet x)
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

include vis inside le fits cont coords fixed base margin budget move step small foot
  tuple read home rank hits grid paid rate time rad clear sample cut large price columns

set_option maxHeartbeats 400000 in
/-- Start strictly inside the common margin. The terminal point stays
in the chart and in the visit neighbourhood. The foot comparison is
applied to the actual motion of this table. -/
theorem TowerStops.crossing_along :
    ∃ x : FrameCover.Crossing (F := F.cover cover V₁)
      (u.issue a hr g₀ w lit v f' e c B l Z hf τ hd depth hs hc phase jets present size)
      wet W H₁ direct,
        Real.exp (-(k₁ ^ t₀)) ≤ x.atEnd.δ ∧ 4 * Real.exp (-(u₀ * k₁)) ≤ x.r₀ ∧
          x.Follows α ((χ j x₀).comp D.ev) ((χ j x₁).comp D.ev)
            (fun t => (χ j ((1 - (t : ℝ)) • x₀ + (t : ℝ) • x₁)).comp D.ev) := by
  have h₀ : x₀ ∈ closedBall 0 (R₀ j) := by
    rw [mem_closedBall, dist_zero_right]
    exact margin.le.trans ((div_le_div_of_nonneg_right fits (by norm_num)).trans
      (half_le_self (pos j).le))
  have h : dist x₁ 0 < η := by
    refine lt_of_le_of_lt (dist_triangle x₁ x₀ 0) ?_
    rw [dist_zero_right]
    exact (add_lt_add_of_le_of_lt (step.trans budget) margin).trans_eq (add_halves _)
  have h₁ : x₁ ∈ closedBall 0 (R₀ j) := mem_closedBall.mpr (h.le.trans fits)
  let μ := u.motion_from a hr g₀ w lit v f' e c B l Z hf τ hd depth hs hc phase jets
    present size θ (χ j) cont (σ.comp (ρ j).toRingHom) coords h₀ h₁ base move
  let endpt : (F.cover cover V₁).Landing ℓ direct :=
    { R := A.R
      param := D.param
      ev := D.ev
      zero := D.zero
      χ := χ j x₁
      α := α
      b := b
      Z := Z₀ j
      r := r₁
      δ := δ j
      hδ := ((Real.exp_pos _).trans small).trans_le (inside j).1
      disk := tuple
      lift := disk j ⟨x₁, h₁⟩
      fixed := fixed x₁ h₁
      arms := read h₁
      home := home
      rank := rank
      hits := hits }
  obtain ⟨s, τ₁, hτ, _⟩ := hits 1 1
  have cusp : ‖Puiseux.q τ₁‖ ≤ δ j := by
    rw [hτ.radii.2, time]
    have hk : 0 ≤ k₁ := zero_le_one.trans fuel.c.fuel.k_one
    refine le_trans (Real.exp_le_exp.mpr ?_) clear
    linarith only [mul_le_mul_of_nonneg_right paid hk, hk]
  let visits := u.disk_visits ρ V₁ disk (fun j => ⟨0, mem_closedBall_self (pos j).le⟩)
    a hr g₀ w lit v f' e c B l Z hf τ hd depth hs hc phase jets present size cover wet
    vis inside le j ⟨x₁, h₁⟩ h (fixed x₁ h₁) small cusp
    (foot μ D.zero (disk j ⟨x₁, h₁⟩) (small.le.trans (inside j).1))
  exact ⟨⟨endpt, μ, speed, ε₁, ng, grid, cost, paid, rate, time, rad, clear,
    D₀, r, visits, large, M, price, columns⟩, sample, cut, rfl, rfl, rfl, fun _ => rfl⟩

set_option maxHeartbeats 400000 in
/-- The two bounds used for payment, forgetting the comparison of paths. -/
theorem TowerStops.crossing_at :
    ∃ x : FrameCover.Crossing (F := F.cover cover V₁)
      (u.issue a hr g₀ w lit v f' e c B l Z hf τ hd depth hs hc phase jets present size)
      wet W H₁ direct,
        Real.exp (-(k₁ ^ t₀)) ≤ x.atEnd.δ ∧ 4 * Real.exp (-(u₀ * k₁)) ≤ x.r₀ := by
  obtain ⟨x, paid₀, paid₁, _⟩ := u.crossing_along ρ V₁ pos χ disk a hr g₀ w lit v f' e c B l Z hf
    τ hd depth hs hc phase jets present size cover wet vis inside le j fits cont coords fixed
    base margin budget θ move step small foot α tuple read home rank hits grid paid rate time rad clear
    sample cut large price columns
  exact ⟨x, paid₀, paid₁⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
