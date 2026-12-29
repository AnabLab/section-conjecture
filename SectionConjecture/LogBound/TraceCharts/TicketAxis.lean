import SectionConjecture.LogBound.TraceCharts.SeedListedShot

/-!
# The moving majorant at an ordered ticket

Trchoice 46–60 and 89–104. This supplies the pointwise hypothesis of
`BeltRows.moving_rate` from the same dependent pair of reading and chart
that is tested by the trace. Only the preimages of the requested axis
enter the estimate.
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

local notation "Towers" => AtOrder.joint a F levels e₀ he₀
local notation "N₁" => C.P.Cover B.ring

local notation "xb" => AtOrder.base a F levels e₀ he₀
variable {Λ : Type} [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ : ℝ} {b₀ : ℕ}
  (u : AtOrder.joint a F levels e₀ he₀ →+* qbar)
  (i : S) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i)

local notation "U₀" => SeedLine.seedCoords (a.line i) (F i) b₀
local notation "X₀" => SeedLine.spread (a.line i) (SeedFrames.level (F i) b₀)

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

local notation "issued₀" =>
  beltRead v (fun j => BeltSource.translate (f j) (δ.raw u)) paid σ₁ (W ∘ ψ) hs hc (θ ∘ ψ)
local notation "place₀" =>
  beltChart v (fun j => BeltSource.translate (f j) (δ.raw u)) σ₁ e W θ ψ ax hψ paid hs hc

/-- Test a majorant against the actual embedding of a prepared wire. -/
def AxisBound (v : Moving ι₀ κ J₀ ε) (z₁ : Λ) (P : Airy qbar)
    (w : Σ r : HRead v, r.moving.Chart Λ) : Prop :=
  ∀ j t, w.2.wire j t = z₁ → ∀ ξ : Emb qbar,
    t ∉ (w.1.moving.r j).zeroSlots ξ.base → (w.1.moving.r j).v.s ξ ≤ P ξ

omit [Fintype Λ] [DecidableEq Λ] in
set_option maxHeartbeats 400000 in
/-- The ticket changes translate the markings but leave the role coordinates
and the local zero sets of the substitution intact. -/
theorem ticket_axis (z₁ : Λ) (P : Airy qbar)
    (free : ∀ j q, (paid j).slots q ⊆ d₁.free)
    (bound : ∀ j t, ψ t = z₁ → ∀ ξ : Emb qbar, t ∉ (paid j).slots ξ.base →
      newRate I₁ (paid j).ink (paid j).change (paid j).lifts (paid j).degree ξ ≤ P ξ) :
    AxisBound v z₁ P ⟨issued₀, place₀⟩ := by
  intro j t ht ξ active
  exact ((f j).translate (δ.raw u)).wire_bound (paid j) σ₁ (W ∘ ψ) hs hc (θ ∘ ψ)
    (free j) t P (bound j t ht) ξ active

end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
