import SectionConjecture.LogBound.TraceCharts.SheetRay
import SectionConjecture.LogBound.TraceCharts.SheetAssigned

/-!
# Assign all rows from the simultaneous lifts on the receiver ray

Trmean 217–250 and 316–323. Use one graph of all the markings
and one ordering with the specified number of windows. The formal
gate of each occurrence is obtained by substitution at its own
algebraic point.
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

section Prices

variable {b₀ N₀ d₀ : ℕ} {Port : Type}
local notation "xb₀" => R.coverReading allPaths allFrames allLevels Prod.snd

namespace SheetLeaf

variable {R paths frames levels} (x : R.SheetLeaf paths frames levels b₀ N₀ d₀ Port)
  (u : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
  (h₀ : 1 ≤ b₀)

local notation "blk" => x.moving.i
local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames blk) b₀)
local notation "sheet" j => R.sampledSheet paths frames levels u blk j
local notation "lift" j => R.roomLift (frames blk) (levels blk) j h₀ x.moving.hi (xb₀ u) (sheet j)

/-- The estimates used to evaluate one formal leaf on a marked row.
The small discs may depend on the vertex. -/
structure RayPrice (τ : qbar →+* ℂ) (pσ pκ : ℝ) where
  /-- One simultaneous price in the chart at the given centre. -/
  ink : Ink (U₀).Var
  /-- The price applies to the actual route and markings. -/
  lit : x.LitAt u h₀ ink
  /-- Strict room for the sigma variable. -/
  sigma : ink.h (Emb.ofCompleted none τ) (some 0) < pσ
  /-- Strict room for the root variable. -/
  cusp : ink.h (Emb.ofCompleted none τ) none < pκ
  /-- Convergence of the sheet and the marking at each vertex. -/
  small : ∀ j, ∃ d > 0, ∀ z : (U₀).Var → ℂ, (∀ t, ‖z t‖ < d) →
    (∀ x, Absolute τ z (RoomEndpoint.series (lift j) x)) ∧
    (z none ≠ 0 → ∀ f, Absolute τ z ((lift j).marking f))

end SheetLeaf
end Prices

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
/-- The endpoint assignment from an ordered window of graph lifts.
The ordering counts window multiplicities even over a repeated lift. -/
theorem sheetCover_assigned_ray [NeZero N₀] [NeZero count₀]
    {U₂ V₂ : Set ℂ} (ho : IsOpen U₂) (hc : Convex ℝ U₂) (hz : 0 ∈ U₂) (h₁ : 1 ∈ U₂)
    (path : ℂ → Space g) (hp : DifferentiableOn ℂ path U₂) (hps : Set.MapsTo path U₂ S)
    {μ : Type} (order : Fin count₀ ≃ μ × Fin w₀)
    (mark : μ → Towers →+* qbar) (p₁ : μ → A₁ →+* qbar)
    (hbase : ∀ t, (p₁ t).comp π = xb (mark t))
    (L₁ : ∀ t, Receiver.Lift k₁ (p₁ t) η)
    (graph : μ → (Z → ℂ) → Towers →+* ℂ) (y : Z → ℂ)
    {D₀ : Set (Z → ℂ)} (hD : D₀ ∈ 𝓝 0) (hV : V₂ ∈ 𝓝 0)
    (hstart : ∀ t, graph t 0 = (τ₀).comp (mark t))
    (hgraph : ∀ t x, ContinuousOn (fun z => graph t z x) D₀)
    (hh : ∀ t z, z ∈ D₀ → (readPoint (L₁ t) u₁ τ₀ z).comp π = xb (graph t z) ∧
      R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ (b ∘ xb) (graph t z))
    (hQ : ∀ i x, ContinuousOn (fun z : ℂ => graph (order i).1 (z • y) x) V₂)
    (ha : ∀ z ∈ V₂, ∃ e : Fin count₀ ↪ Sol (ev.ρ hx (path z)) Towers × Fin w₀,
      ∀ i, (e i).1.toRingHom = graph (order i).1 (z • y) ∧ (e i).2 = (order i).2)
    (φ : Fin w₀ → I₁ → Z ↪ m'.L) (φ' : Unit ↪ m'.L)
    (js jc : m'.L) {ζ' : m'.K} (h : IsPrimitiveRoot ζ' d₀)
    (hj : jσ ≠ jκ) (hj' : js ≠ jc)
    (hslot : SharedSlot s₀ m m' jκ jc) (hslot' : SharedSlot s₀ m m' jσ js)
    (hφ : φ' () = jc) (hζ' : m.ι ζ = m'.ι ζ')
    {ρ' : ℝ} (hρ' : 1 < ρ')
    (hr' : ∀ z ∈ ball (0 : m'.L → ℂ) ρ', ∀ j, H₀ * (1 + L₀) < m'.S j →
      ‖scale m'.e m'.S j z‖ ^ (m'.e j).val < exp (-H₀ * (1 + L₀)))
    (hf : ∀ j, (u₁.val j).support.Finite)
    (hjs : ∀ i c, φ i c d₁.sigma = js) (hjc : ∀ i c, φ i c d₁.cusp = jc)
    (hy : ∀ i c j, j ∈ d₁.free → y j = tint m'.e m'.S (endpoint).2 (φ i c j))
    (chart : ∀ i c, (leaf (order i).2 c).RayPrice (mark (order i).1) h₀ τ₀ (m'.S js) (m'.S jc))
    (first second : Fin count₀ → (Block bank.W.gen.portLayout m'.L m'.K)ˣ)
    (hY : bank.sites.Nonempty) (hr₀ : bank.W.Plain r)
    (rows :
      let idx := fun i => (order i).2
      let moving := fun i c => (leaf (idx i) c).formal (mark (order i).1) h₀
        (L₁ (order i).1) π u₁ (chart i c).lit
      (∀ i, m'.rows i =
        (SheetRow.ofLeaves (B := bank) js jc N₀ d₀ m'.ι h u v
          (fun c => (leaf (idx i) c).point (φ (idx i) c) φ' (moving i c))
          (perm (idx i)) (first i) (second i) (present (idx i)) (future (idx i)) hY
          (C₁ (idx i)) (C₂ (idx i))).data) ∧
      (∀ i c, Stored m'.ι m'.s
        (((leaf (idx i) c).point (φ (idx i) c) φ' (moving i c)).gate js jc N₀ d₀ m'.ι h)) ∧
      ∀ i c, ∃ price : GrowthBudget m'.K (m'.e ∘ φ (idx i) c),
        Stored m'.ι price (moving i c) ∧
        ∀ j, price.h none ((τ₀).comp m'.ι) j < m'.S (φ (idx i) c j)) :
    (R.sheetCover paths frames levels α o cuts hg i hincl ev hx hT c₀ hdom hE b h₀ leaf m
      obs₁ hζ jσ jκ hb hρ hlt hr hσ hs hk' hκ ψ ψ' hψ series p₀ hseed hprice
      perm r present future C₁ C₂ q₁ fallback hS hw).Assigned m' obs₂ v (path 1) := by
  obtain ⟨hrow, hst, prices⟩ := rows
  choose price hstore hcost using prices
  let idx := fun i => (order i).2
  let moving := fun i c => (leaf (idx i) c).formal (mark (order i).1) h₀
    (L₁ (order i).1) π u₁ (chart i c).lit
  refine R.sheetCover_assigned paths frames levels α o cuts hg i hincl ev hx hT c₀ hdom hE b
    h₀ leaf m m' hζ jσ jκ hb hρ hlt hr hσ hs hk' hκ o₀ a₀ a' t t' ψ ψ' hψ series p₀ hseed
    hprice perm r present future C₁ C₂ fallback hS hw ho hc hz h₁ path hp hps
    (fun i z => graph (order i).1 (z • y)) idx hV hQ ha (U₃ := fun _ _ => Z) φ φ' moving
    js jc h hj hj' hslot hslot' hφ hζ' hρ' hr' first second hY hr₀ hrow hst
    (fun _ _ => d₁) price hstore hcost ?_
  intro j c l k
  obtain ⟨-, -, -, -, hσ', hs₀⟩ := hslot'
  obtain ⟨-, -, -, -, he, hc₀⟩ := hslot
  have he' : (m'.e jc).val = Nat.card (Γ (levels (leaf (idx j) c).moving.i)) := by
    rw [← he, hκ]
  let z := (order j).1
  have hray := (leaf (idx j) c).movingValue_ray m' obs₂ h (mark z) h₀ (L₁ z) π u₁
    (chart j c).lit (graph z) (hstart z) hD (hgraph z) (hbase z)
    (fun y hy => (hh z y hy).1) (b ∘ xb) (fun y hy => (hh z y hy).2)
    hρ' hr' (hσ'.symm.trans hσ) (hs.trans_eq hs₀) (hk'.trans_eq hc₀)
    he' (chart j c).small (chart j c).sigma (chart j c).cusp hf
    (φ (idx j) c) (hjs _ _) (hjc _ _) y (hy _ _)
  exact hray.mono fun _ hv => hv l k

end BlockModel
end SectionConjecture.LogBound.TraceCharts
