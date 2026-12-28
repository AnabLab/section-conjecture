import SectionConjecture.LogBound.SeedEstimates.FrameVisits
import SectionConjecture.LogBound.SeedEstimates.StopsFeet

/-!
# The exact visits of the issued marking

Trmark 163–220. Apply the estimate from before the visible level
to the points where the wire reaches its feet, using the original
order on the lift of the interpolating diagram.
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
    {X Y₁ : Type} (p₁ : X → Y₁)
    (t : J → X × ℂ → T) (N₁ : J → Set (X × ℂ)) (read : X × ℂ → D.R →+* ℂ)
    {D₀ r ε : ℝ} {U₁ : Set Y₁}

set_option maxHeartbeats 400000 in
/-- The covering point and the foot must agree on the entire base
ring. The table identifies that ring without changing the routes. -/
def TowerStops.visits (present : Nonempty H.Fibre) (size : K₁.len ≤ level)
    (cover : IsCoveringMap π)
    (wet : (issuedWire (L := ⟨FI.of I, K₁⟩) u.X (word u.tour.order) hr g₀
      (issuedLaws a.M) w lit v f' e c B l Z hf τ hd depth hs hc phase jets
      (fun _ _ => 1) (fun _ _ _ => 1)).Wet)
    (held : ∀ q : X × ℂ, p₁ q.1 ∈ U₁ → ‖q.2‖ < ε →
        AtFoot (S := D.bottom C 0 (F.levels n₀)) (B := fun _ : J => F.block)
          (Z := fun _ => Places I u.tour.m)
          (fun j => routes (u.design (ρ j)) u.tour.m) (fun _ => u.tour.order)
          (fun _ w => (π w).toRingHom)
          V₁ t N₁ (u.X.centre ∘ word u.tour.order) u.tour.order.pos
          (fun _ => u.X.centre ∘ Sum.inr) bound D₀ r q (read q))
    (point : Circle → X × ℂ) (below : ∀ x, p₁ (point x).1 ∈ U₁)
    (small : ∀ x, ‖(point x).2‖ < ε)
    (eq : ∀ x, read (point x) = Wire.foot wet x) :
    (F.cover cover V₁).Visits
      (u.issue a hr g₀ w lit v f' e c B l Z hf τ hd depth hs hc phase jets present size)
      wet D₀ r where
  X := X
  Stops := fun _ => Places I u.tour.m
  c := fun j => routes (u.design (ρ j)) u.tour.m
  same := fun j => u.name (ρ j)
  order := fun _ => u.tour.order
  t := t
  U := N₁
  f₀ := fun _ => u.X.centre ∘ Sum.inr
  point := point
  feet x := by
    have base (y : T) : (π y).toRingHom.comp a.table.base.toRingHom = (π y).toRingHom := by
      ext r
      exact congrArg (π y).toRingHom (a.fixed r)
    have h := held (point x) (below x) (small x)
    rw [eq] at h
    rw [← show (fun _ : J => fun y : T => (π y).toRingHom.comp a.table.base.toRingHom) =
      (fun _ : J => fun y : T => (π y).toRingHom) from funext fun _ => funext base] at h
    exact h

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
