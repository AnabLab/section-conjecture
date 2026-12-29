import SectionConjecture.LogBound.TraceCharts.TicketAxis
import SectionConjecture.LogBound.CostedLists.MenuClock

/-!
# The two ticket prices on the issued rows

Use the same row and chart as the ordered trace. One algebraic inverse
bound suffices on the arc. On the common list a wire may use any one
of the fixed lifts, with the estimate chosen before the marking.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open Arith LocalSplitting FullRows Specialize EndpointBase

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

variable {Λ : Type} [Fintype Λ] {b₀ : ℕ}
  (u : AtOrder.joint a F levels e₀ he₀ →+* qbar)
  (h₀ : 1 ≤ b₀)

open Receiver
open SeedEstimates.ArchSlice (Wire)
open HodgeBounds.FourierGates (PrescribedBranch)
open HodgeBounds.CompositeHeights (Airy)

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] [DecidableEq J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

open SeedEstimates.ArchSlice (HRead Moving issuedWire_onAxes)
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice LeafGates
open scoped Grid Alphabet

variable {a F levels e₀ he₀ u h₀ L₁ π u₁}
    {ℓ : PrescribedBranch ℂ} {e₁ : J₁ → ℕ+}

variable {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ j, Finite (ι₀ j)]
    {κ J₀ ε : ℝ} (v : Moving ι₀ κ J₀ ε)
    (f : ∀ j, a.BeltSource F levels b₀ (SeedEstimates.band ι₀ v.p j))
    (σ₁ : qbar →+* ℂ) [DecidableEq Λ]
variable (e : Λ → ℕ+) (W : Λ → ℝ) (θ : Λ → Circle)
    (ψ : J₁ ↪ Λ) (ax : Bool ↪ Λ)
    (hψ : ∀ b : Bool, ψ (cond b d₁.sigma d₁.cusp) = ax b)
    (paid : ∀ j, a.ShotPrice F levels e₀ he₀ u (f j).i h₀ (f j).hi L₁ π u₁ (e ∘ ψ) ℓ)
    (hs : W (ψ d₁.sigma) = ℓ.S true) (hc : W (ψ d₁.cusp) = ℓ.S false)

variable (δ : a.TicketShift F levels e₀ he₀)

open SeedEstimates

variable {p : Nat.Primes} {c k₀ : ℕ} {H₂ geo₀ : ℝ} (hL : 0 ≤ H₂)
    (pool : Pool) (A : Airy qbar) (row : Σ t : HRead v, t.moving.Chart Λ)
    (issued : row = ⟨beltRead v (fun j => BeltSource.translate (f j) (δ.raw u))
      paid σ₁ (W ∘ ψ) hs hc (θ ∘ ψ),
      beltChart v (fun j => BeltSource.translate (f j) (δ.raw u)) σ₁ e W θ ψ ax hψ paid hs hc⟩)
    (free : ∀ j q, (paid j).slots q ⊆ d₁.free)
    (scale : geo (fun _ : I₁ => 1) (fun _ => 1) ≤ geo₀)
    (ink : ∀ j ξ, (paid j).ink.s ξ ≤ pool.w.z ξ)
    (radial : ∀ j ξ, (paid j).lifts ξ ≤ Radial.slope p c hL (k₀ ^ 2) ξ)

include issued free scale ink radial

omit [Fintype Λ] [DecidableEq Λ] in
set_option maxHeartbeats 400000 in
/-- Use the degree and origin estimate of the arc at every slot,
including the time slot at unit height. -/
theorem arc_axes (inverse : Airy qbar) (degree : ∀ j, (paid j).degree = k₀ ^ 2)
    (origin : ∀ j ξ, (paid j).change ξ ≤ inverse ξ)
    (bound : ∀ {X Y : Type} [Fintype Y] (w : Ink X) (V D : Airy qbar),
      geo (fun _ : Y => 1) (fun _ => 1) ≤ geo₀ →
      (∀ ξ, V ξ ≤ inverse ξ) → (∀ ξ, w.s ξ ≤ pool.w.z ξ) →
      (∀ ξ, D ξ ≤ Radial.slope p c hL (k₀ ^ 2) ξ) →
      ∀ ξ, newRate Y w V D (k₀ ^ 2) ξ ≤ A ξ) :
    ∀ z, AxisBound v z A row := by
  subst row
  intro z
  apply ticket_axis v f σ₁ e W θ ψ ax hψ paid hs hc δ z A free
  intro j t ht ξ active
  rw [degree j]
  exact bound _ _ _ scale (origin j) (ink j) (radial j) ξ

omit [Fintype Λ] [DecidableEq Λ] in
set_option maxHeartbeats 400000 in
/-- Charge the actual common reading, with the inverse chosen at its
own lift and with the same pool at every lift. -/
theorem common_axes {Z : Type} (inverse : Z → Airy qbar)
    (degree : ∀ j, ((paid j).degree : ℝ) ≤ (k₀ : ℝ) ^ 2)
    (lift : ∀ j, ∃ l, ∀ ξ, (paid j).change ξ ≤ inverse l ξ)
    (bound : ∀ {X Y : Type} [Fintype Y] (w : Ink X) (V D : Airy qbar) (n : ℕ) (l : Z),
      geo (fun _ : Y => 1) (fun _ => 1) ≤ geo₀ → (n : ℝ) ≤ (k₀ : ℝ) ^ 2 →
      (∀ ξ, V ξ ≤ inverse l ξ) → (∀ ξ, w.s ξ ≤ pool.w.z ξ) →
      (∀ ξ, D ξ ≤ Radial.slope p c hL (k₀ ^ 2) ξ) →
      ∀ ξ, newRate Y w V D n ξ ≤ A ξ) :
    ∀ z, AxisBound v z A row := by
  subst row
  intro z
  apply ticket_axis v f σ₁ e W θ ψ ax hψ paid hs hc δ z A free
  intro j t ht ξ active
  obtain ⟨l, le⟩ := lift j
  exact bound _ _ _ _ l scale (degree j) le (ink j) (radial j) ξ

end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
