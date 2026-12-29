import SectionConjecture.LogBound.TraceCharts.IssuedGate

/-!
# A measured occurrence on an ordered ticket

Record the issued row at its actual lift, with the port of the receiver.
The evaluation may use convergence on the row or on the original walk.
Only the base and room readings have to agree through the rebase.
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

local notation "step₀" => BeltSource.translate (f j) (δ.raw ticket)
local notation "input₀" i:max =>
  input.plug (lift.increments (SeedLine.seedCoords (a.line i) (F i) b₀)
    (incl.comp (a.coverBase i)))

set_option maxHeartbeats 400000 in
/-- The registration and the convergence needed at one position.
Both are stated before the tag is evaluated. -/
def OnTicket : Prop :=
  ∃ (x : AtOrder.joint a F levels e₀ he₀ →+* qbar)
    (π : C.P.Cover B.ring →+* A₁) (σ₁ : qbar →+* ℂ) (br : PrescribedBranch ℂ)
    (e : Λ → ℕ+) (W : Λ → ℝ) (θ : Λ → Circle) (ax : Bool ↪ Λ)
    (axes : ∀ b : Bool, port (cond b d₁.sigma d₁.cusp) = ax b)
    (paid : ∀ t, a.ShotPrice F levels e₀ he₀ x (f t).i level (f t).hi
      lift π input (e ∘ port) br)
    (hs : W (port d₁.sigma) = br.S true) (hc : W (port d₁.cusp) = br.S false),
    a.SameReadings F levels e₀ he₀ x ticket ∧
    (∀ t, π.comp (a.coverBase t) = incl.comp (a.coverBase t)) ∧
    (let family := fun t => (f t).translate (δ.raw x)
     row = ⟨beltRead v family paid σ₁ (W ∘ port) hs hc (θ ∘ port),
       beltChart v family σ₁ e W θ port ax axes paid hs hc⟩) ∧
    let shot := row.1.moving.r j
    let z := f j
    let γ := a.sampledRoute F levels e₀ he₀ ticket z.i level z.hi z.pr
      (step₀).g (z.sh (TensorBand.span page) r)
    (∀ i g, RunConv shot.s ω (y ∘ row.2.wire j) ((shot.γ i).1 g)) ∨
    (∀ i g, RunConv (input₀ (f j).i) ω (y ∘ port) ((γ i).1 g))

variable {v f δ ticket level lift incl input port ω y row j page r}

set_option maxHeartbeats 400000 in
/-- The received gate on the ordered sheet, using the common translation
chosen on the matched pair. The starting mark is on the same sheet as the
rest of the walk. -/
theorem OnTicket.gate
    (h : OnTicket v f δ ticket level lift incl input port ω y row j page r)
    (gap : ℝ) (q₀ : (a.line (f j).i).M.D.R →+* qbar)
    (da : J (f j).i → GL (F (f j).i).I (ZMod (2 ^ levels (f j).i)))
    (hd : (step₀).g = da) :
    let z := f j
    let span := TensorBand.span page
    let d := TensorBand.tone κ gap page r
    let γ := a.sampledRoute F levels e₀ he₀ ticket z.i level z.hi z.pr da (z.sh span r)
    GateAt ((a.line z.i).seedMarked (he₀ z.i) level z.hi q₀)
      (z.act span r) d (z.jets * d) (z.sh span r) port ω y (input₀ (f j).i)
      (fun i => (γ i).1) (row.1.moving.chartTags gap row.2.wire page r j) := by
  obtain ⟨x, π, σ₁, br, e, W, θ, ax, axes, paid, hs, hc, same, base, issued, conv⟩ := h
  subst da
  exact issued_gateAt v f σ₁ e W θ port ax axes paid hs hc ticket same incl base δ
    ω y gap page r j q₀ row issued (step₀).g
    (by rw [δ.same same]) port rfl conv

end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
