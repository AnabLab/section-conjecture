import SectionConjecture.LogBound.SeedEstimates.DiskFamily
import SectionConjecture.LogBound.SeedEstimates.DiskVisits
import SectionConjecture.LogBound.SeedEstimates.VisitSample
import OAI.NumberTheory.ShaAV.Analytic.Basic

/-!
# One sample radius for all the issued horizontal disks

Trmark 155–220. Choose the radii on the original ordered hall before
choosing a visible quotient, then use the actual displaced point in
the chart attached to the selected lift.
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

open CuspLine Metric Filter Topology
open scoped Tangent

local instance diskParam : Algebra A.R[X] (D.orderedHall σ z hσ).A := D.param

variable {aux : C.aux = 1}
    (u : TowerStops σ r₀ z₀ D F n₀ aux)
    {J : Type} (ρ : J → H.Fibre) (V₁ : J → Set (D.orderedHall σ z hσ).Pt)
    {B₀ : Type} {b : B₀ → D.R} {Z₀ : J → Set (B₀ → ℂ)}
    {δ : J → ℝ} {Y₀ : J → Type} [∀ j, PseudoMetricSpace (Y₀ j)]
    {χ : ∀ j, Y₀ j → A.R →+* ℂ}
    (disk :
      ∀ j y, DiskLift (J := D.orderedHall σ z hσ) D.ev C b (χ j y) (Z₀ j) (δ j))
    (y₀ : ∀ j, Y₀ j)

/-- Membership at the actual horizontal evaluation. The input point
may use any proof that the ground field is fixed. -/
def TowerStops.OnDisks (η : ℝ) (U₁ : J → Set (D.orderedHall σ z hσ).Pt) : Prop :=
  ∀ j, η ≤ δ j ∧ ∀ y, dist y (y₀ j) < η → ∀ s : ℂ, ‖s‖ < η →
    ∀ t : (D.orderedHall σ z hσ).Pt, t.toRingHom = (disk j y).a s → t ∈ U₁ j

set_option maxHeartbeats 400000 in
/-- Take the minimum over reference tags before choosing a visible
level. Each tag has its own chart and its own disk family. -/
theorem TowerStops.disk_regions [Finite J]
    (mem : ∀ j, V₁ j ∈ 𝓝 (P.base (u.y (ρ j))))
    (hδ : ∀ j, 0 < δ j)
    (continuous : ∀ j a, Continuous fun y => χ j y a)
    (start : ∀ j, (χ j (y₀ j)).comp D.ev = (σ.comp (ρ j).toRingHom).comp D.toSpread) :
    ∃ (D₀ r ε η : ℝ) (U₁ : J → Set (D.orderedHall σ z hσ).Pt), 0 ≤ D₀ ∧ 0 < r ∧ 0 < η ∧ η ≤ ε ∧
      u.InRegions ρ V₁ D₀ r ε U₁ ∧ TowerStops.OnDisks disk y₀ η U₁ := by
  obtain ⟨D₀, r, ε, U₁, hD, hr, hε, hU, vis⟩ := u.neighbourhoods ρ V₁ mem
  let : Algebra.Etale A.R[X] (D.orderedHall σ z hσ).A := D.etale
  have cont (j : J) : Continuous fun x : Y₀ j × closedBall (0 : ℂ) (δ j) =>
      (disk j x.1).a x.2 := by
    apply DiskLift.continuous_family
      (fun x : Y₀ j × closedBall (0 : ℂ) (δ j) => disk j x.1)
      (fun r => (continuous j r).comp continuous_fst) (fun x => x.2.val)
      (continuous_subtype_val.comp continuous_snd)
    intro x
    simpa only [mem_closedBall, dist_zero_right] using x.2.property
  choose a ha hle holds using fun j =>
    DiskLift.inside (disk j) (hδ j) (cont j) (y₀ j) (P.base (u.y (ρ j)))
      ((start j).trans (u.read (ρ j)).symm) (U₁ j) (hU j)
  obtain ⟨η, hη, hηa⟩ := OAI.NumberTheory.RankCircuits.EC.World.exists_pos_lt ha
  refine ⟨D₀, r, ε, min η ε, U₁, hD, hr, lt_min hη hε, min_le_right _ _, vis, ?_⟩
  intro j
  have h := (min_le_left η ε).trans (hηa j).le
  exact ⟨h.trans (hle j), fun y hy s hs => holds j y (hy.trans_le h) s (hs.trans_le h)⟩

variable [Nonempty I] (a : StopsTable D F level β n₀)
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

open HodgeBounds.DiagramBounds

set_option maxHeartbeats 600000 in
/-- Use the point on the disk at the centre of the landing. The
remaining identity is the conclusion of the disk foot comparison
for the horizontal motion of this very issued wire. -/
def TowerStops.disk_visits (present : Nonempty H.Fibre) (size : K₁.len ≤ level)
    (cover : IsCoveringMap (id : (D.orderedHall σ z hσ).Pt → (D.orderedHall σ z hσ).Pt))
    (wet : (issuedWire (L := ⟨FI.of I, K₁⟩) u.X (word u.tour.order) hr g₀
      (issuedLaws a.M) w lit v f' e c B l Z hf τ hd depth hs hc phase jets
      (fun _ _ => 1) (fun _ _ _ => 1)).Wet)
    {D₀ r ε η : ℝ} {U₁ : J → Set (D.orderedHall σ z hσ).Pt}
    (vis : u.InRegions ρ V₁ D₀ r ε U₁)
    (inside : TowerStops.OnDisks disk y₀ η U₁)
    (le : η ≤ ε) (j : J) (y : Y₀ j) (near : dist y (y₀ j) < η)
    (fixed : ((χ j y).comp D.ev).comp
      (algebraMap (D.orderedHall σ z hσ).E (D.orderedHall σ z hσ).A) =
      algebraMap (D.orderedHall σ z hσ).E ℂ)
    (small : Real.exp (-ℓ.S true) < η) {τ₁ : ℂ} (cusp : ‖Puiseux.q τ₁‖ ≤ δ j)
    (eq : ∀ x, ((disk j y).a (swirl (ℓ.S true) (DiagramBounds.pair x 1))).comp
      a.table.base.toRingHom = Wire.foot wet x) :
    (F.cover cover V₁).Visits
      (u.issue a hr g₀ w lit v f' e c B l Z hf τ hd depth hs hc phase jets present size)
      wet D₀ r := by
  let s (x : Circle) := swirl (ℓ.S true) (DiagramBounds.pair x 1)
  have hs' (x : Circle) : ‖s x‖ < η := (norm_swirl _ _).trans_lt small
  let t (x : Circle) := (disk j y).point fixed F.cusp ℓ.d
    ((hs' x).le.trans (inside j).1) cusp
  refine u.visits_at a hr g₀ w lit v f' e c B l Z hf τ hd depth hs hc phase jets
    ρ V₁ present size cover wet vis j t
    (fun x => (inside j).2 y near (s x) (hs' x) (t x) rfl) (small.trans_le le) ?_
  intro x
  refine Eq.trans ?_ (eq x)
  ext i
  exact congrArg ((disk j y).a (s x)) (a.fixed i).symm

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
