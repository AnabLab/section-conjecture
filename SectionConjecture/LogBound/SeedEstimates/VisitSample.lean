import SectionConjecture.LogBound.SeedEstimates.StopsVisits
import SectionConjecture.LogBound.SeedEstimates.VisitBounds

/-!
# Visits at the displaced horizontal point

Trmark 163–220. Use the reference tag of the chosen lift, the
actual displaced point and the sampling coordinate of this wire.
No angular change of tag or change of trajectory is made.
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
    {p : H.ring[X] →+* R} {q : R →+* H.ring} (D : MovingChart A p q)
    {z : H.ring →+* ℂ} {hσ : ∀ i : k, z (f (MvPolynomial.C i)) = σ i}
    {C : Cage (D.orderedHall σ z hσ)}
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {π : T → (D.orderedHall σ z hσ).Pt} {Y : VariationTuple}
    {V : TensorPresentation Y I} {arm : ∀ j, Pass C.W (Y.U j)}
    {place : Placement C P (fun t => (π t).toRingHom)}
    {n det bound : ℕ} (F : NamedFrame V arm place n det bound)
    {n₀ : ℕ} (level : ℕ) (β : D.R →+* qbar)

variable {D F level β} {aux : C.aux = 1}
    (u : TowerStops σ r₀ z₀ D F n₀ aux) (a : StopsTable D F level β n₀)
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

variable {J : Type} (ρ : J → H.Fibre) (V₁ : J → Set T)
    {D₀ r ε : ℝ} {U : J → Set T}

open HodgeBounds.DiagramBounds

set_option maxHeartbeats 400000 in
/-- The sample is on the actual chart, inside the neighbourhood
chosen for this tag before the wire was issued. -/
def TowerStops.visits_at (present : Nonempty H.Fibre) (size : K₁.len ≤ level)
    (cover : IsCoveringMap π)
    (wet : (issuedWire (L := ⟨FI.of I, K₁⟩) u.X (word u.tour.order) hr g₀
      (issuedLaws a.M) w lit v f' e c B l Z hf τ hd depth hs hc phase jets
      (fun _ _ => 1) (fun _ _ _ => 1)).Wet)
    (vis : u.InRegions ρ V₁ D₀ r ε U)
    (j : J) (point : Circle → T) (inside : ∀ x, point x ∈ U j)
    (small : Real.exp (-ℓ.S true) < ε)
    (eq : ∀ x, (π (point x)).toRingHom = Wire.foot wet x) :
    (F.cover cover V₁).Visits
      (u.issue a hr g₀ w lit v f' e c B l Z hf τ hd depth hs hc phase jets present size)
      wet D₀ r :=
  u.visits a hr g₀ w lit v f' e c B l Z hf τ hd depth hs hc phase jets
    ρ V₁ (id : J × T → J × T) (fun _ q => q.1.2) (fun j => {q | q.1.1 = j})
    (fun q => (π q.1.2).toRingHom) (U₁ := {p | p.2 ∈ U p.1}) (ε := ε)
    present size cover wet vis
    (fun x => ((j, point x), swirl (ℓ.S true) (DiagramBounds.pair x 1)))
    inside (fun _ => (norm_swirl _ _).trans_lt small) eq

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
