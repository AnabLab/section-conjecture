import SectionConjecture.LogBound.TraceCharts.IssuedRay
import SectionConjecture.LogBound.TraceCharts.BeltTags
import SectionConjecture.LogBound.PriceChange.HLayout
import SectionConjecture.LogBound.PriceChange.IssuedRoles

/-!
# The H reading and chart on the whole family of issued shots

Trmark 190–218 and trmean 217–250. Each shot uses the marking of
its own sheet, with one budget for all vertices. Only the factors
visited by these shots need a substitution and a root order.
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

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

local notation "N₁" => C.P.Cover B.ring
local notation "Γ" b => GL (Ix × Ix) (ZMod (2 ^ b))
variable {Λ : Type} [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ : ℝ}

variable [DecidableEq J] {b₀ : ℕ}

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

open Arith LocalSplitting FullRows Specialize EndpointBase

local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd

variable (u : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
  (i : Λ₀) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i)

local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames i) b₀)
local notation "X₀" => R.spread (BlockFrames.level (frames i) b₀)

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

local notation "MX" => R.sampledWireChart paths frames levels u i h₀ hi
local notation "plug₀" => u₁.plug (L₁.increments U₀ (π.comp R.coverBase))

/-- Price inputs at a marked factor. They are shared by all visits to
that factor and by all pages of the prescribed representation. -/
structure ShotPrice where
  ink : Ink (U₀).Var
  lit : ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Z)
    (γ : ((X₀).route j shear).Markings MX U₀), Lit ink ((X₀).route j shear) γ
  change : Airy qbar
  lifts : Airy qbar
  degree : ℕ
  slots : Option Nat.Primes → Finset J₁
  fits : (plug₀).Fits (rootOrders MX U₀) e₁ none ink
    ((plug₀).after I₁ ink change lifts degree slots)
  ramification : (MX).e = ℓ.d

end Price

variable {R paths frames levels u h₀ L₁ π u₁}
    {ℓ : PrescribedBranch ℂ} {e₁ : J₁ → ℕ+}

namespace BeltSource

variable {D₀ : TensorBand} (x : R.BeltSource paths frames levels b₀ D₀)
    (a₁ : R.ShotPrice paths frames levels u x.i h₀ x.hi L₁ π u₁ e₁ ℓ)
    (σ₁ : qbar →+* ℂ)
    (depth : J₁ → ℝ) (hs₁ : depth d₁.sigma = ℓ.S true) (hc₁ : depth d₁.cusp = ℓ.S false)
    (phase : J₁ → Circle)

/-- Use the sheet and translation specified by the belt source. -/
def wire : Wire D₀ ℓ σ₁ :=
  R.sampledWire paths frames levels u x.i h₀ x.hi x.pr x.g L₁ π u₁
    a₁.ink a₁.lit e₁ a₁.change a₁.lifts a₁.degree a₁.slots a₁.fits σ₁ a₁.ramification
    depth hs₁ hc₁ phase x.jets x.act x.sh

/-- The indices are the actual variables of the substitution. -/
def roles : (x.wire a₁ σ₁ depth hs₁ hc₁ phase).OnAxes d₁ e₁ depth phase := by
  unfold wire sampledWire
  apply issuedWire_onAxes

end BeltSource

variable {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ j, Finite (ι₀ j)]
    {κ J₀ ε : ℝ} (v : Moving ι₀ κ J₀ ε)
    (f : ∀ j, R.BeltSource paths frames levels b₀ (SeedEstimates.band ι₀ v.p j))
    (prices : ∀ j, R.ShotPrice paths frames levels u (f j).i h₀ (f j).hi L₁ π u₁ e₁ ℓ)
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
    (paid : ∀ j, R.ShotPrice paths frames levels u (f j).i h₀ (f j).hi L₁ π u₁ (e ∘ ψ) ℓ)
    (hs : W (ψ d₁.sigma) = ℓ.S true) (hc : W (ψ d₁.cusp) = ℓ.S false)

local notation "read₀" => beltRead v f paid σ₁ (W ∘ ψ) hs hc (θ ∘ ψ)

/-- Use the original slot embedding on every wire. -/
def beltChart : (read₀).moving.Chart Λ :=
  (read₀).moving.roleChart d₁ ψ ax hψ e W θ
    (fun j => (f j).roles (paid j) σ₁ (W ∘ ψ) hs hc (θ ∘ ψ))

variable (v' : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
    (hv : R.SameReadings paths frames levels u v')
    (π' : C.P.Cover B.ring →+* A₁) (hπ : π.comp R.coverBase = π'.comp R.coverBase)
    [Algebra.Etale (MvPolynomial X₁ k₁) A₁] [DecidableEq Λ]

local notation "place₀" => beltChart v f σ₁ e W θ ψ ax hψ paid hs hc
local notation "wage₀" j => paid j

include hv hπ in
set_option maxHeartbeats 400000 in
/-- Every shot in a single occurrence is read on the same lifted graph.
Use the slot angles of the observation on the ray, retaining the original
wire and its prescribed layout. -/
theorem beltRead_ray {N₀ : ℕ} (τ : qbar →+* ℂ)
    (graph : (J₁ → ℂ) → Towers →+* ℂ) (hstart : graph 0 = τ.comp v')
    {D₀ : Set (J₁ → ℂ)} (hD : D₀ ∈ 𝓝 0)
    (hgraph : ∀ x, ContinuousOn (fun y => graph y x) D₀)
    (hp : p₁.comp π' = xb v')
    (hh : ∀ y ∈ D₀, (readPoint L₁ u₁ τ y).comp π' = xb (graph y))
    (b : (Towers →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hb : ∀ y ∈ D₀, R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ b (graph y))
    (hρ : 1 < ρ) (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hs' : H₀ * (1 + L₀) < W (ax true)) (hc' : H₀ * (1 + L₀) < W (ax false))
    (hσ : ∀ j, (wage₀ j).ink.h (Emb.ofCompleted none τ) (some 0) < W (ax true))
    (hκ : ∀ j, (wage₀ j).ink.h (Emb.ofCompleted none τ) none < W (ax false))
    (hf : ∀ j, (u₁.val j).support.Finite)
    (ω : Λ → Circle) (x : J₁ → ℂ) (hx : ∀ j ∈ d₁.free, x j = tint e W ω (ψ j))
    (η₀ : ℝ) (n₀ r : ℕ) (j : B₀ × Fin v.N) (l : Fin N₀) :
    ∀ᶠ z : ℂ in 𝓝 0,
      let y := ordinaryRay (beltAxes ((read₀).moving.r j).axis)
        (FourierPump.read (ax true) (ax false) 1 (tint e W ω) l (0 : Fin 1) ∘ (place₀).wire j) z
      let G₀ := ((read₀).moving.r j).full (TensorBand.span n₀) r (TensorBand.tone κ η₀ n₀ r)
      ∃ h : AbsoluteGate τ y G₀, beltTags v η₀ n₀ r f h₀ b τ e W (ax true) (ax false) ρ ω
        (graph (z • x)) l j = evalUnit τ y G₀ h := by
  let a := wage₀ j
  let w := f j
  have orderσ : e (ax true) = 1 := by
    rw [← hψ true]
    exact (w.wire a σ₁ (W ∘ ψ) hs hc (θ ∘ ψ)).orders true
  have orderκ : (e (ax false)).val = Nat.card (Γ (levels w.i)) := by
    rw [← hψ false]
    exact congrArg PNat.val (((w.wire a σ₁ (W ∘ ψ) hs hc (θ ∘ ψ)).orders false).trans
      a.ramification.symm)
  have ray := R.sampledWire_ray (N₀ := N₀) paths frames levels u w.i h₀ w.hi w.pr w.g L₁ π u₁
    a.ink a.lit (e ∘ ψ) a.change a.lifts a.degree a.slots a.fits σ₁ a.ramification
    (W ∘ ψ) hs hc (θ ∘ ψ) w.jets w.act w.sh v' hv π' hπ
    (TensorBand.span n₀) r (TensorBand.tone κ η₀ n₀ r) w.v w.q
    τ graph hstart hD hgraph hp hh b hb hρ hr hs' hc' (hσ j) (hκ j) hf orderσ orderκ ψ
    (hψ true) (hψ false) ω x hx
  exact ray.mono fun _ h => h l 0

end Chart

end BlockModel
end SectionConjecture.LogBound.TraceCharts
