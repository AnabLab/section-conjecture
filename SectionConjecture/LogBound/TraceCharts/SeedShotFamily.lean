import SectionConjecture.LogBound.TraceCharts.SeedIssuedRay
import SectionConjecture.LogBound.TraceCharts.TicketTags
import SectionConjecture.LogBound.PriceChange.HLayout
import SectionConjecture.LogBound.PriceChange.IssuedRoles

/-!
# The H reading and chart on the joint family of seed lines

Trmark 190–218 and trmean 217–250. Each shot uses the marking of
its own sheet, with one budget for all vertices. All factors
use the same root order, including the factors ignored by this page.
The wires share a single embedding into the bank coordinates.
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

section Price

variable (e₁ : J₁ → ℕ+) (ℓ : PrescribedBranch ℂ)

local notation "MX" => a.sampledWireChart F levels e₀ he₀ u i h₀ hi
local notation "plug₀" => u₁.plug (L₁.increments U₀ (π.comp (a.coverBase i)))

/-- Price inputs at a marked factor. They are shared by all visits to
that factor and by all pages of the prescribed representation. -/
structure ShotPrice where
  ink : Ink (U₀).Var
  lit : ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J i) (shear : Fin (l + 1) → Equiv.Perm Z)
    (γ : ((X₀).route j shear).Markings MX U₀), Lit ink ((X₀).route j shear) γ
  change : Airy qbar
  lifts : Airy qbar
  degree : ℕ
  slots : Option Nat.Primes → Finset J₁
  fits : (plug₀).Fits (rootOrders MX U₀) e₁ none ink
    ((plug₀).after I₁ ink change lifts degree slots)
  ramification : (MX).e = ℓ.d

end Price

variable {a F levels e₀ he₀ u h₀ L₁ π u₁}
    {ℓ : PrescribedBranch ℂ} {e₁ : J₁ → ℕ+}

namespace BeltSource

variable {D₀ : TensorBand} (x : a.BeltSource F levels b₀ D₀)
    (a₁ : a.ShotPrice F levels e₀ he₀ u x.i h₀ x.hi L₁ π u₁ e₁ ℓ)
    (σ₁ : qbar →+* ℂ)
    (depth : J₁ → ℝ) (hs₁ : depth d₁.sigma = ℓ.S true) (hc₁ : depth d₁.cusp = ℓ.S false)
    (phase : J₁ → Circle)

/-- Use the sheet and translation specified by the belt source. -/
def wire : Wire D₀ ℓ σ₁ :=
  a.sampledWire F levels e₀ he₀ u x.i h₀ x.hi x.pr x.g L₁ π u₁
    a₁.ink a₁.lit e₁ a₁.change a₁.lifts a₁.degree a₁.slots a₁.fits σ₁ a₁.ramification
    depth hs₁ hc₁ phase x.jets x.act x.sh

/-- The indices are the actual variables of the substitution. -/
def roles : (x.wire a₁ σ₁ depth hs₁ hc₁ phase).OnAxes d₁ e₁ depth phase := by
  unfold wire sampledWire
  apply issuedWire_onAxes

end BeltSource

variable {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ j, Finite (ι₀ j)]
    {κ J₀ ε : ℝ} (v : Moving ι₀ κ J₀ ε)
    (f : ∀ j, a.BeltSource F levels b₀ (SeedEstimates.band ι₀ v.p j))
    (prices : ∀ j, a.ShotPrice F levels e₀ he₀ u (f j).i h₀ (f j).hi L₁ π u₁ e₁ ℓ)
    (σ₁ : qbar →+* ℂ)
    (depth : J₁ → ℝ) (hs₁ : depth d₁.sigma = ℓ.S true) (hc₁ : depth d₁.cusp = ℓ.S false)
    (phase : J₁ → Circle)

/-- A complete moving occurrence on a fixed underlying plan. -/
def beltRead : HRead v where
  ℓ := ℓ
  σ := σ₁
  r j := (f j).wire (prices j) σ₁ depth hs₁ hc₁ phase

section Chart

variable (e : Λ → ℕ+) (W : Λ → ℝ) (θ : Λ → Circle)
    (ψ : J₁ ↪ Λ) (ax : Bool ↪ Λ)
    (hψ : ∀ b : Bool, ψ (cond b d₁.sigma d₁.cusp) = ax b)
    (paid : ∀ j, a.ShotPrice F levels e₀ he₀ u (f j).i h₀ (f j).hi L₁ π u₁ (e ∘ ψ) ℓ)
    (hs : W (ψ d₁.sigma) = ℓ.S true) (hc : W (ψ d₁.cusp) = ℓ.S false)

local notation "read₀" => beltRead v f paid σ₁ (W ∘ ψ) hs hc (θ ∘ ψ)

/-- Use the original slot embedding on every wire. -/
def beltChart : (read₀).moving.Chart Λ :=
  (read₀).moving.roleChart d₁ ψ ax hψ e W θ
    (fun j => (f j).roles (paid j) σ₁ (W ∘ ψ) hs hc (θ ∘ ψ))

variable (v' : AtOrder.joint a F levels e₀ he₀ →+* qbar)
    (hv : a.SameReadings F levels e₀ he₀ u v')
    (π' : C.P.Cover B.ring →+* A₁)
    (hπ : ∀ t, π.comp (a.coverBase t) = π'.comp (a.coverBase t))
    [Algebra.Etale (MvPolynomial X₁ k₁) A₁] [DecidableEq Λ]

variable (δ : a.TicketShift F levels e₀ he₀)

local notation "issued₀" =>
  beltRead v (fun j => BeltSource.translate (f j) (δ.raw u)) paid σ₁ (W ∘ ψ) hs hc (θ ∘ ψ)
local notation "place₀" =>
  beltChart v (fun j => BeltSource.translate (f j) (δ.raw u)) σ₁ e W θ ψ ax hψ paid hs hc
local notation "wage₀" j => paid j

include hv hπ in
set_option maxHeartbeats 400000 in
/-- Every shot in a single occurrence is read on the same lifted graph.
The ticket determines the changes before the wires are issued. Along
the germ these equal the changes computed on the continuing point. -/
theorem ticketRead_ray {N₀ : ℕ} (τ : qbar →+* ℂ)
    (graph : (J₁ → ℂ) → Towers →+* ℂ) (hstart : graph 0 = τ.comp v')
    {D₀ : Set (J₁ → ℂ)} (hD : D₀ ∈ 𝓝 0)
    (hgraph : ∀ x, ContinuousOn (fun y => graph y x) D₀)
    (hp : p₁.comp π' = xb v')
    (hh : ∀ y ∈ D₀, (readPoint L₁ u₁ τ y).comp π' = xb (graph y))
    (b : a.Discs)
    (hb : ∀ y ∈ D₀, a.onDiscs F levels e₀ he₀ b H₀ L₀ (graph y))
    (hρ : 1 < ρ) (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hs' : H₀ * (1 + L₀) < W (ax true)) (hc' : H₀ * (1 + L₀) < W (ax false))
    (hσ : ∀ j, (wage₀ j).ink.h (Emb.ofCompleted none τ) (some 0) < W (ax true))
    (hκ : ∀ j, (wage₀ j).ink.h (Emb.ofCompleted none τ) none < W (ax false))
    (hf : ∀ j, (u₁.val j).support.Finite)
    (ω : Λ → Circle) (x : J₁ → ℂ) (hx : ∀ j ∈ d₁.free, x j = tint e W ω (ψ j))
    (η₀ : ℝ) (n₀ r : ℕ) (j : B₀ × Fin v.N) (l : Fin N₀) :
    ∀ᶠ z : ℂ in 𝓝 0,
      let y := ordinaryRay (beltAxes ((issued₀).moving.r j).axis)
        (FourierPump.read (ax true) (ax false) 1 (tint e W ω) l (0 : Fin 1) ∘ (place₀).wire j) z
      let G₀ := ((issued₀).moving.r j).full (TensorBand.span n₀) r (TensorBand.tone κ η₀ n₀ r)
      ∃ h : AbsoluteGate τ y G₀, ticketTags δ v η₀ n₀ r f h₀ b τ e W (ax true) (ax false) ρ ω
        (graph (z • x)) l j = evalUnit τ y G₀ h := by
  let price := wage₀ j
  let w := (f j).translate (δ.raw u)
  have orderσ : e (ax true) = 1 := by
    rw [← hψ true]
    exact (w.wire price σ₁ (W ∘ ψ) hs hc (θ ∘ ψ)).orders true
  have orderκ : (e (ax false)).val = e₀.val := by
    rw [← hψ false]
    exact congrArg PNat.val (((w.wire price σ₁ (W ∘ ψ) hs hc (θ ∘ ψ)).orders false).trans
      price.ramification.symm)
  have ray := a.sampledWire_ray (N₀ := N₀) F levels e₀ he₀ u w.i h₀ w.hi w.pr w.g L₁ π u₁
    price.ink price.lit (e ∘ ψ) price.change price.lifts price.degree price.slots price.fits σ₁
    price.ramification
    (W ∘ ψ) hs hc (θ ∘ ψ) w.jets w.act w.sh v' hv π' (hπ w.i)
    (TensorBand.span n₀) r (TensorBand.tone κ η₀ n₀ r) w.v w.q
    τ graph hstart hD hgraph hp hh b hb hρ hr hs' hc' (hσ j) (hκ j) hf orderσ orderκ ψ
    (hψ true) (hψ false) ω x hx
  refine (ray.and (δ.on_ray hv τ graph hstart hD hgraph x)).mono ?_
  rintro z ⟨hz, hshift⟩
  unfold ticketTags
  rw [hshift]
  exact hz l 0

end Chart

end SeedLines
end SectionConjecture.LogBound.TraceCharts
