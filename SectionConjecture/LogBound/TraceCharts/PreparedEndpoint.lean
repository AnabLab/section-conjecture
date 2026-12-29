import SectionConjecture.LogBound.TraceCharts.AssignedEndpoint
import SectionConjecture.LogBound.PriceChange.HTemplate

/-!
# A prepared window at a physical endpoint

Trmean 217–250. Separate the preparation of each occurrence from
the variable part of the moving series. The template supplies the
scalar series, its alphabet, and both fixed port injections.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts.GraphData

noncomputable section

open OAI.Analysis.Harmonic
open Filter Topology Trace TraceRows InternalSheets
open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice Schanuel.Window Schanuel.Pairing
open Schanuel.Circuit Pivot FullRows PriceRows SignedSamples RowLaws
open scoped Classical

variable {g n : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)} (G : GraphData g Λ S n)
  {X : Type} [Fintype X] [DecidableEq X] {B : Scored.Bank X}
  {I J L : Type} {A D : Branch (Atom I J)} {θ : ℝ}
  (perm : Fin G.w → J → Equiv.Perm B.Leg) (r : X ≃ B.Leg)
  (present future : Fin G.w → Set B.Leg) (C₁ C₂ : Fin G.w → ℝ) (q : ℝ)
  (hS : IsOpen S)
  (hgen : Algebra.adjoin G.R (Set.range G.coord) = ⊤)
  (hρ : ∀ f, ∀ z ∈ S, AnalyticAt ℂ (fun z => G.ρ z f) z)

open HodgeBounds FourierGates MovingGates CostedLists PriceBounds

variable {κ : ℝ} {hk : 2 ≤ κ} {b j : ℕ} {c : Parameters} {ι : Type}
  {u v : Term (Atom I J)}
  {Y K : Type} [Fintype Y] [Field K] [NumberField K]
  (depth : Y → ℕ+) (φ : K →+* qbar) (S₀ : Y → ℝ)
  (N₀ Z₀ : ℝ) (one₀ : 1 ≤ Z₀) (fee : GrowthBudget K depth)
  (size₀ : ℕ) (pos₀ : 0 < n) (grid : Fin n → RowData Y K)
  (bounds : ∀ a, ((grid a).mark false q).Bounded (units hk b j)
    N₀ S₀ fee (rowScalarBudget K depth (grid a).u (grid a).v) size₀)
  (slot : Y ↪ Fin (c.ordinary + c.privateDim)) (wind : Y → ℕ+) (shift : Y → Circle)
  (x : Arch c b ι)

local notation "m₀" => MarkedRows.ofRows (hk := hk) (b := b) (j := j) (q := q)
  depth φ S₀ N₀ Z₀ one₀ fee size₀ pos₀ grid bounds slot wind shift
local notation "τ₀" => Prod.snd (Prod.fst (Prod.fst x))
local notation "θ₀" => RowLaws.Angles.tint
  (Angles.ofVars (o := c.ordinary) (d := c.privateDim) slot wind shift)
  (Equiv.symm (Fintype.equivFin Y)) (Prod.fst (Prod.snd (Prod.fst x)), Prod.snd x)
local notation "point₀" => Puiseux.tint depth S₀ θ₀

open SeedEstimates.ArchSlice

variable {XM XS E : Type} [Fintype XM] [DecidableEq XM] [Fintype XS] [DecidableEq XS]
    [Fintype E] [DecidableEq E] (ξ : Bool ↪ Y)
    (base : I → Air Y qbar XM) (sc : I → Air Bool qbar XS)
    (port : I → Pump.Hub 1 1 (XM × XS) × E ≃ B.Leg)

/-- The moving alphabet is the full set of variables. The seed occupies
the same two coordinates at every address. -/
def preparedSource (c : I) : PointLeaf 1 1 Y B.Leg where
  I := Y
  I' := Bool
  XM := XM
  XS := XS
  A := E
  ψM := Function.Embedding.refl Y
  ψS := ξ
  gM := base c
  gS := sc c
  eM := port c
  τ := 1

local notation "leaf₀" => preparedSource (B := B) ξ base sc port

set_option maxHeartbeats 400000 in
/-- The preparation and row match can use the same refilled template. -/
theorem assigned_prepared [NeZero n]
    (π : Fin G.w → I → Equiv.Perm B.Leg)
    (GM : (G.D →+* ℂ) → ∀ (_ : Fin G.w) (_ : I), Fin 1 → Fin 1 → (Matrix XM XM ℂ)ˣ)
    (GS : ∀ (_ : Fin G.w) (_ : I), Fin 1 → Fin 1 → (Matrix XS XS ℂ)ˣ)
    (fallback : Fin G.w → Stack.Window B (units hk b j).lam (Branch.compile u) D)
    (hm : ∀ (U : Set (Space g)), IsOpen U → U ⊆ S → ∀ Q : Space g → G.D →+* ℂ,
      (∀ z ∈ U, (∀ f, Q z (algebraMap G.R G.D f) = G.ρ z f) ∧
        ∀ f, AnalyticAt ℂ (fun w => Q w f) z) →
      ∀ i c s k, Holo U fun z => (GM (Q z) i c s k).val)
    {U V : Set ℂ} (ho : IsOpen U) (hc : Convex ℝ U) (h₀ : 0 ∈ U) (h₁ : 1 ∈ U)
    (p : ℂ → Space g) (hp : DifferentiableOn ℂ p U) (hps : Set.MapsTo p U S)
    (Q : Fin n → ℂ → G.D →+* ℂ) (idx : Fin n → Fin G.w) (hV : V ∈ 𝓝 0)
    (hQ : ∀ i x, ContinuousOn (fun z => Q i z x) V)
    (ha : ∀ z ∈ V, ∃ a : Fin n ↪ Sol (G.ρ (p z)) G.D × Fin G.w,
      ∀ i, (a i).1.toRingHom = Q i z ∧ (a i).2 = idx i)
    (moving : ∀ (_ : Fin n) (_ : I), Air Y qbar XM)
    (js jc : Y) {ζ : K} (h : IsPrimitiveRoot ζ 1) (hj : js ≠ jc)
    (first second : Fin n → (Block B.W.gen.portLayout Y K)ˣ)
    (hY : B.sites.Nonempty) (hr : B.W.Plain r)
    (hrow : ∀ i, grid i =
      (SheetRow.ofLeaves (B := B) js jc 1 1 φ h u v
        (fun c => refillMoving (leaf₀ c) (π (idx i) c) (moving i c))
        (perm (idx i)) (first i) (second i) (present (idx i)) (future (idx i)) hY
        (C₁ (idx i)) (C₂ (idx i))).data)
    (hs : ∀ i c, Stored φ fee
      ((refillMoving (leaf₀ c) (π (idx i) c) (moving i c)).gate js jc 1 1 φ h))
    (axis : ∀ (_ : Fin n) (_ : I), Axes Y)
    (price : ∀ (_ : Fin n) (_ : I), GrowthBudget K depth)
    (hst : ∀ i c, Stored φ (price i c) (moving i c))
    (hlt : ∀ i c j, (price i c).h none ((τ₀).comp φ) j < S₀ j)
    (he : ∀ i c (a : Fin 1) (b : Fin 1), ∀ᶠ z in 𝓝 0,
      let y := FourierPump.read js jc (τ₀ (φ ζ)) point₀ a b
      let u := ordinaryRay (axis i c) y z
      ∃ h : AbsoluteGate τ₀ u (moving i c),
        GM (Q i z) (idx i) c a b = evalUnit τ₀ u (moving i c) h)
    (hS₀ : ∀ c, AbsoluteGate τ₀ (point₀ ∘ ξ) (sc c))
    (hSeed : ∀ c (s : Fin 1) (k : Fin 1), AbsoluteGate τ₀
      (FourierPump.read js jc (τ₀ (φ ζ)) point₀ s k ∘ ξ) (sc c))
    (hGS : ∀ i c s k, GS (idx i) c s k = evalUnit τ₀ _ (sc c) (hSeed c s k)) :
    (G.leafCover (fun w c => (leaf₀ c).prepare (π w c)) GM GS perm r present future C₁ C₂ q
      fallback hS hgen hρ hm).Assigned
      (m₀) x v (p 1) := by
  exact G.assigned_at_end (N := 1) (d := 1) (B := B) (D := D) (u := u)
    perm r present future C₁ C₂ q hS hgen hρ (m₀) x (fun w c => (leaf₀ c).prepare (π w c))
    GM GS fallback hm ho hc h₀ h₁ p hp hps Q idx hV hQ ha moving (fun _ c => sc c)
    js jc h hj first second hY hr hrow hs axis price hst hlt he (fun _ => hS₀)
    (fun _ => hSeed) hGS

end
end SectionConjecture.LogBound.TraceCharts.GraphData
