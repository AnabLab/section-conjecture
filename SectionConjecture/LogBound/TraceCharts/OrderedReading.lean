import SectionConjecture.LogBound.TraceCharts.OnTicket
import SectionConjecture.LogBound.TraceCharts.IssueBins

/-!
# A row and its chart before evaluation on either H list

Fix the wire sources before the marking. The ordered sheet gives the
actual raw ticket on which the instruction acts. Retain the lift,
substitution, private axes and all paid wires as one dependent pair.
The analytic convergence at an observation is a separate condition.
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

attribute [local instance] beltGateSky

variable [DecidableEq Λ] {W₁ : Type} [NormedField W₁]
    (δ : a.TicketShift F levels e₀ he₀)
    (ticket : AtOrder.joint a F levels e₀ he₀ →+* qbar)
    (level : 1 ≤ b₀) (lift : Receiver.Lift k₁ p₁ η) (incl : C.P.Cover B.ring →+* A₁)
    (input : Axes.Inputs d₁ E₁ I₁) (port : J₁ ↪ Λ)
    (ω : qbar →+* W₁) (y : Λ → W₁)
    (row : Σ p : HRead v, p.moving.Chart Λ) (j : B₀ × Fin v.N) (page r : ℕ)

set_option maxHeartbeats 400000 in
/-- The priced row of the original ticket, before the choice of a tag,
evaluation point, or pairing. -/
def OrderedReading (e : Λ → ℕ+) (W : Λ → ℝ) (ax : Bool ↪ Λ)
    (br : PrescribedBranch ℂ) (σ₁ : qbar →+* ℂ) (θ : Λ → Circle) : Prop :=
  ∃ (axes : ∀ b : Bool, port (cond b d₁.sigma d₁.cusp) = ax b)
    (paid : ∀ t, a.ShotPrice F levels e₀ he₀ ticket (f t).i level (f t).hi
      lift incl input (e ∘ port) br)
    (hs : W (port d₁.sigma) = br.S true) (hc : W (port d₁.cusp) = br.S false),
    let family := fun t => (f t).translate (δ.raw ticket)
    row = ⟨beltRead v family paid σ₁ (W ∘ port) hs hc (θ ∘ port),
      beltChart v family σ₁ e W θ port ax axes paid hs hc⟩

variable {v f δ ticket level lift incl input port ω y row j page r}

set_option maxHeartbeats 400000 in
omit [Fintype Λ] [DecidableEq Λ] in
/-- Apply the convergence estimate on a registered reading. The rebase
changes neither the cost nor the choice of the source. -/
theorem OrderedReading.onTicket {x : AtOrder.joint a F levels e₀ he₀ →+* qbar}
    {π' : C.P.Cover B.ring →+* A₁}
    {e : Λ → ℕ+} {W : Λ → ℝ} {ax : Bool ↪ Λ}
    {br : PrescribedBranch ℂ} {σ₁ : qbar →+* ℂ} {θ : Λ → Circle}
    (issued : OrderedReading v f δ x level lift π' input port row e W ax br σ₁ θ)
    (same : a.SameReadings F levels e₀ he₀ x ticket)
    (base : ∀ t, π'.comp (a.coverBase t) = incl.comp (a.coverBase t))
    (conv : ∀ i g, RunConv (row.1.moving.r j).s ω (y ∘ row.2.wire j)
      (((row.1.moving.r j).γ i).1 g)) :
    OnTicket v f δ ticket level lift incl input port ω y row j page r := by
  obtain ⟨axes, paid, hs, hc, eq⟩ := issued
  exact ⟨x, π', σ₁, br, e, W, θ, ax, axes, paid, hs, hc, same, base, eq, Or.inl conv⟩

end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
