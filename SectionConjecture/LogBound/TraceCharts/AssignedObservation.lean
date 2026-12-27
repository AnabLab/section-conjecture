import SectionConjecture.LogBound.TraceCharts.AtObservation
import SectionConjecture.LogBound.TraceCharts.GraphField

/-!
# Reading a physical list at its endpoint

Trmean 217–250. Apply the simultaneous price and row assumptions
of one actual observation, using convergence in all of its rooms.
The graph can be read on any common evaluation of the cover.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)
open PriceRows RowLaws FullRows SignedSamples
open Schanuel.ThermalPrice Groups FourierGates Arith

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
variable {H₀ L₀ : ℝ}

variable [DecidableEq J]

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver

open AlgebraicGeometry CategoryTheory PeriodBoxes Trace TraceRows
open Tensor Schanuel Schanuel.Presentation Schanuel.Window Schanuel.Pairing Schanuel.Circuit Pivot

variable {F : Type} [Field F] [Algebra F ℂ] {A₀ : AbVar F} {incl : F →+* k}
  (α : SFT.Cart (Sp.map incl) (model G).alg (model A₀).alg)
  {g : ℕ} (o : Origin A₀ g) {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut A₀)
  (hg : 0 < g) (i : ι₀)
  [Algebra k ℂ] (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ)
  {Λ' : Trace.Basis g} {S : Set (Space g)} (ev : Evaluation C Λ' S)
  {x₀ : Space g} (hx : x₀ ∈ S)
  (hT : α.hom ⁻¹ᵁ (cuts i).locus ≤ (principalEmb O C.P.d).opensRange)
  (c₀ : Coordinates A₀ (2 * g))
  (hdom : S ⊆ ((Cut.divisors o cuts hg).sections c₀).region.domain L₀)
  (hE : ∀ u ∈ S, ev.u u = chartValue O (pointAt hincl α o.lie u))
  (b : ((C.P.Cover B.ring) →+* ℂ) → ℂ → R.M.D.R →+* ℂ)

local notation "R₁" => Localization.Away C.P.d
local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable [Fintype Λ₀] [Fintype J] [FiniteDimensional K L]
  {w₀ b₀ N₀ d₀ : ℕ} (h₀ : 1 ≤ b₀)
  {X I₁ J₁ : Type} [Fintype X] [DecidableEq X] {bank : Scored.Bank X}
  (leaf : Fin w₀ → I₁ → R.SheetLeaf paths frames levels b₀ N₀ d₀ bank.Leg)
  {κ : ℝ} {hk : 2 ≤ κ} {b₁ j₁ : ℕ} {q₁ : ℝ} {c₁ : RowLaws.Parameters} {ι₁ : Type}
  (m m' : MarkedRows hk b₁ j₁ (R.sheetCount paths frames levels w₀) q₁
    (c₁.ordinary + c₁.privateDim))
  [NeZero d₀] {ζ : m.K} (hζ : IsPrimitiveRoot ζ d₀)
  (jσ jκ : m.L) {ρ ρ₀ : ℝ}
  (hb : ∀ χ, overPeriod o cuts hg (periodProjection α C) L₀ χ → R.coverDisc H₀ L₀ b χ)
  (hρ : 1 < ρ) (hlt : ρ < ρ₀)
  (hr : ∀ z ∈ ball (0 : m.L → ℂ) ρ₀, ∀ j, H₀ * (1 + L₀) < m.S j →
    ‖scale m.e m.S j z‖ ^ (m.e j).val < exp (-H₀ * (1 + L₀)))
  (hσ : m.e jσ = 1) (hs : H₀ * (1 + L₀) < m.S jσ) (hk' : H₀ * (1 + L₀) < m.S jκ)
  (hκ : ∀ i c, (m.e jκ).val =
    Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels (leaf i c).moving.i))))

local notation "graph₀" => R.sheetGraph allPaths allFrames allLevels Prod.snd ev hx w₀

open OAI.Analysis.Harmonic
open scoped OAI.Analysis.Harmonic

variable {s₀ : Slots c₁ g} (o₀ : s₀.Outer b₁) (a₀ a' : ι₁) (t t' : UnitAddTorus (Fin g))
  {U₁ : Fin w₀ → I₁ → Type} [∀ j c, Fintype (U₁ j c)]
  (ψ : ∀ j c, U₁ j c ↪ m.L) (ψ' : Unit ↪ m.L) (hψ : ψ' () = jκ)
  (series : ∀ j c, Air (U₁ j c) qbar (leaf j c).moving.Port)
  (p₀ : Fin w₀ → I₁ → GrowthBudget m.K (m.e ∘ ψ'))
  (hseed : ∀ j c, Stored m.ι (p₀ j c) (leaf j c).seed)
  (hprice : ∀ j c i, (p₀ j c).h none
    ((palette m (s₀.recover b₁ (o₀, a₀, t))).1.1.comp m.ι) i ≤ m.S (ψ' i))

variable {u v : Term (Atom I₁ J₁)} {right : Branch (Atom I₁ J₁)}
  (perm : Fin w₀ → J₁ → Equiv.Perm bank.Leg) (r : X ≃ bank.Leg)
  (present future : Fin w₀ → Set bank.Leg) (C₁ C₂ : Fin w₀ → ℝ)
  (fallback : Fin w₀ → Stack.Window bank (units hk b₁ j₁).lam (Branch.compile u) right)
  (hS : IsOpen S) (hw : 0 < w₀)

local notation "count₀" => R.sheetCount paths frames levels w₀
local notation "obs₁" => s₀.recover b₁ (o₀, a₀, t)
local notation "obs₂" => s₀.recover b₁ (o₀, a', t')
local notation "endpoint" => palette m' obs₂
local notation "point₀" => tint m'.e m'.S (Prod.snd (palette m' obs₂))

variable {k₁ A₁ X₁ I₂ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Algebra.Etale (MvPolynomial X₁ k₁) A₁] [Fintype I₂] {η : X₁ → Option I₂}
  (π : C.P.Cover B.ring →+* A₁)
  {Z : Type} [Fintype Z] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes Z}
  (u₁ : Axes.Inputs d₁ E₁ I₂)

local notation "τ₀" => (endpoint).1.1

set_option maxHeartbeats 400000 in
/-- Transport one full ordered list into the same cover as the
reference label. All stored series and bounds are supplied on
the original arithmetic rows. -/
theorem assigned_observation [NeZero N₀] [NeZero count₀]
    (j₀ : N₁ ≃+* N₁) (e₀ : Towers ≃+* Towers)
    (hj₀ : j₀.toRingHom.comp R.coverBase = R.coverBase)
    (he₀ : ∀ φ : Towers →+* qbar, (xb φ).comp j₀.toRingHom = xb (φ.comp e₀.toRingHom) ∧
      R.SameReadings paths frames levels φ (φ.comp e₀.toRingHom))
    {U₂ V₂ : Set ℂ} (ho : IsOpen U₂) (hc : Convex ℝ U₂) (hz : 0 ∈ U₂) (h₁ : 1 ∈ U₂)
    (path : ℂ → Space g) (hp : DifferentiableOn ℂ path U₂) (hps : Set.MapsTo path U₂ S)
    {μ : Type} (order : Fin count₀ ≃ μ × Fin w₀)
    (mark : μ → Towers →+* qbar) (p₁ : μ → A₁ →+* qbar)
    (hbase : ∀ t, (p₁ t).comp π = xb (mark t))
    (L₁ : ∀ t, Receiver.Lift k₁ (p₁ t) η)
    (graph : μ → (Z → ℂ) → Towers →+* ℂ) (y : Z → ℂ)
    {D₀ : Set (Z → ℂ)} (hD : D₀ ∈ 𝓝 0) (hV : V₂ ∈ 𝓝 0)
    (hstart : ∀ t, graph t 0 = (τ₀).comp ((mark t).comp e₀.toRingHom))
    (hgraph : ∀ t x, ContinuousOn (fun z => graph t z x) D₀)
    (hh : ∀ t z, z ∈ D₀ → (readPoint (L₁ t) u₁ τ₀ z).comp (π.comp j₀.toRingHom) = xb (graph t z) ∧
      R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ (b ∘ xb) (graph t z))
    (hQ : ∀ i x, ContinuousOn (fun z : ℂ => graph (order i).1 (z • y) x) V₂)
    (ha : ∀ z ∈ V₂, ∃ e : Fin count₀ ↪ Sol (ev.ρ hx (path z)) Towers × Fin w₀,
      ∀ i, (e i).1.toRingHom = graph (order i).1 (z • y) ∧ (e i).2 = (order i).2)
    (hf : ∀ j, (u₁.val j).support.Finite) (hr₀ : bank.W.Plain r)
    (rows : R.AtObservation (H₀ := H₀) (L₀ := L₀) (ζ := ζ) (η := η) (k₁ := k₁)
      paths frames levels h₀ leaf m m' jσ jκ o₀ a' t' u v perm present future C₁ C₂
      π u₁ order mark p₁ L₁ y) :
    (R.sheetCover paths frames levels α o cuts hg i hincl ev hx hT c₀ hdom hE b h₀ leaf m
      obs₁ hζ jσ jκ hb hρ hlt hr hσ hs hk' hκ ψ ψ' hψ series p₀ hseed hprice
      perm r present future C₁ C₂ q₁ fallback hS hw).Assigned m' obs₂ v (path 1) := by
  obtain ⟨φ, φ', js, jc, ζ', h, hjσ, hj', hslot, hslot', hφ, hζ', ρ', hρ', hr', hjs, hjc,
    hy, chart, first, second, hY, hrows⟩ := rows
  exact R.assigned_rebased paths frames levels α o cuts hg i hincl ev hx hT c₀ hdom hE b
    h₀ leaf m m' hζ jσ jκ hb hρ hlt hr hσ hs hk' hκ o₀ a₀ a' t t' ψ ψ' hψ series p₀
    hseed hprice perm r present future C₁ C₂ fallback hS hw π u₁ roomRadii j₀ e₀ hj₀ he₀
    ho hc hz h₁ path hp hps order mark p₁ hbase L₁ graph y hD hV hstart hgraph hh hQ ha
    φ φ' js jc h hjσ hj' hslot hslot' hφ hζ' hρ' hr' hf hjs hjc hy chart first second hY hr₀ hrows

end BlockModel
end SectionConjecture.LogBound.TraceCharts
