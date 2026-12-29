import SectionConjecture.LogBound.TraceCharts.GateAt
import SectionConjecture.LogBound.TraceCharts.SeedShotFamily

/-!
# A tag in its prescribed belt chart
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
    (σ₁ : qbar →+* ℂ)
section Chart

variable (e : Λ → ℕ+) (W : Λ → ℝ) (θ : Λ → Circle)
    (ψ : J₁ ↪ Λ) (ax : Bool ↪ Λ)
    (hψ : ∀ b : Bool, ψ (cond b d₁.sigma d₁.cusp) = ax b)
    (paid : ∀ j, a.ShotPrice F levels e₀ he₀ u (f j).i h₀ (f j).hi L₁ π u₁ (e ∘ ψ) ℓ)
    (hs : W (ψ d₁.sigma) = ℓ.S true) (hc : W (ψ d₁.cusp) = ℓ.S false)

variable (v' : AtOrder.joint a F levels e₀ he₀ →+* qbar)
    (hv : a.SameReadings F levels e₀ he₀ u v')
    (π' : C.P.Cover B.ring →+* A₁)
    (hπ : ∀ t, π.comp (a.coverBase t) = π'.comp (a.coverBase t))
    [DecidableEq Λ]

variable (δ : a.TicketShift F levels e₀ he₀)

local notation "read₀" =>
  beltRead v (fun j => BeltSource.translate (f j) (δ.raw u)) paid σ₁ (W ∘ ψ) hs hc (θ ∘ ψ)
local notation "place₀" =>
  beltChart v (fun j => BeltSource.translate (f j) (δ.raw u)) σ₁ e W θ ψ ax hψ paid hs hc

local instance beltGateSky : InterpolationSystem := recovery.sky
local notation "vars₀" t:max => SeedLine.seedCoords (a.line t) (F t) b₀
local notation "new₁" t:max => u₁.plug (L₁.increments (vars₀ t) (π'.comp (a.coverBase t)))

include hv hπ in
set_option maxHeartbeats 400000 in
/-- At the given tag, apply the convergence on the issued wire or on the
ordered sheet. The tag itself uses the original placement. -/
theorem ticketRead_gateAt
    {W₁ : Type} [NormedField W₁] (ω : qbar →+* W₁) (z₁ : Λ → W₁)
    (gap : ℝ) (page r : ℕ) (j : B₀ × Fin v.N)
    (q₀ : (a.line (f j).i).M.D.R →+* qbar)
    (conv :
      let x := (f j).translate (δ.raw u)
      let shot := (read₀).moving.r j
      let γ := a.sampledRoute F levels e₀ he₀ v' x.i h₀ x.hi x.pr x.g
        (x.sh (TensorBand.span page) r)
      (∀ i f₀, RunConv shot.s ω (z₁ ∘ (place₀).wire j) ((shot.γ i).1 f₀)) ∨
      (∀ i f₀, RunConv (new₁ x.i) ω (z₁ ∘ ψ) ((γ i).1 f₀))) :
    let x := (f j).translate (δ.raw u)
    let span := TensorBand.span page
    let d := TensorBand.tone κ gap page r
    let γ := a.sampledRoute F levels e₀ he₀ v' x.i h₀ x.hi x.pr x.g (x.sh span r)
    GateAt ((a.line x.i).seedMarked (he₀ x.i) h₀ x.hi q₀)
      (x.act span r) d (x.jets * d) (x.sh span r) ψ ω z₁ (new₁ x.i)
      (fun i => (γ i).1) ((read₀).moving.chartTags gap (place₀).wire page r j) := by
  let p := paid j
  let w := (f j).translate (δ.raw u)
  exact a.sampledWire_gateAt F levels e₀ he₀ u w.i h₀ w.hi w.pr w.g L₁ π u₁
    p.ink p.lit (e ∘ ψ) p.change p.lifts p.degree p.slots p.fits σ₁ p.ramification
    (W ∘ ψ) hs hc (θ ∘ ψ) w.jets w.act w.sh v' hv π' (hπ w.i)
    (TensorBand.span page) r (TensorBand.tone κ gap page r) q₀ ψ ω z₁ conv

end Chart

/-- Equality of the chosen translations on the matched ordered sheets
suffices, even when each issued ticket is presented on a different base. -/
theorem BeltSource.paired_change {D₀ : TensorBand} (w : a.BeltSource F levels b₀ D₀)
    (δ : a.TicketShift F levels e₀ he₀)
    {x y x' y' : AtOrder.joint a F levels e₀ he₀ →+* qbar}
    (hx : a.SameReadings F levels e₀ he₀ x x')
    (hy : a.SameReadings F levels e₀ he₀ y y')
    (pair : δ.raw x' = δ.raw y') :
    (w.translate (δ.raw x)).g = (w.translate (δ.raw y)).g := by
  rw [δ.same hx, δ.same hy, pair]

end SeedLines
end SectionConjecture.LogBound.TraceCharts
