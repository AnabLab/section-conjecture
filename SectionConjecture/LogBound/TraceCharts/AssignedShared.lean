import SectionConjecture.LogBound.TraceCharts.AssignedEndpoint
import SectionConjecture.LogBound.TraceCharts.LeafVariables
import SectionConjecture.LogBound.TraceCharts.SharedSeed

/-!
# Assignment to a single cover for both angular layouts

Trmean 316–323. The fixed reference sample prices the seed once.
Every label can choose its moving variables, their positions and its
own substituted series while evaluating on the same complex cover.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts.GraphData

noncomputable section

open Filter Topology Trace TraceRows InternalSheets
open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice Schanuel.Window Schanuel.Pairing
open Schanuel.Circuit Pivot FullRows PriceRows SignedSamples RowLaws
open scoped Classical

variable {g n : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)} (G : GraphData g Λ S n)
  {X : Type} [Fintype X] [DecidableEq X] {B : Scored.Bank X}
  {I J L : Type} {A D : Branch (Atom I J)} {θ : ℝ} {N d : ℕ}
  (perm : Fin G.w → J → Equiv.Perm B.Leg) (r : X ≃ B.Leg)
  (present future : Fin G.w → Set B.Leg) (C₁ C₂ : Fin G.w → ℝ) (q : ℝ)
  (hS : IsOpen S)
  (hgen : Algebra.adjoin G.R (Set.range G.coord) = ⊤)
  (hρ : ∀ f, ∀ z ∈ S, AnalyticAt ℂ (fun z => G.ρ z f) z)

open HodgeBounds FourierGates MovingGates

variable {κ : ℝ} {hk : 2 ≤ κ} {b j : ℕ} {c : Parameters} {ι : Type}
  {u v : Term (Atom I J)}
  (m₀ m : MarkedRows hk b j n q (c.ordinary + c.privateDim))

open OAI.Analysis.Harmonic
open scoped OAI.Analysis.Harmonic

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {s : Slots c g} (o : s.Outer b) (a₀ a : ι) (t₀ t : UnitAddTorus (Fin g))

local notation "x₀" => s.recover b (o, a₀, t₀)
local notation "x₁" => s.recover b (o, a, t)
local notation "endpoint" => palette m x₁
local notation "point₀" => tint m.e m.S (Prod.snd (palette m x₁))

set_option maxHeartbeats 400000 in
/-- One price for the seed in a reference block suffices at every
endpoint using the same cusp slot. The moving signal is tested on
the actual local ray, before continuation. -/
theorem assigned_shared [NeZero n] [NeZero N] [NeZero d]
    (l : Fin G.w → I → PointLeaf N d L B.Leg)
    (GM : (G.D →+* ℂ) → ∀ i c, Fin N → Fin d → (Matrix (l i c).XM (l i c).XM ℂ)ˣ)
    (seed : ∀ i c, Air Unit qbar (l i c).XS)
    (jc₀ : m₀.L) {ζ₀ : m₀.K} (h₀ζ : IsPrimitiveRoot ζ₀ d)
    (ψ₀ : Unit ↪ m₀.L) (hψ₀ : ψ₀ () = jc₀)
    (p₀ : Fin G.w → I → GrowthBudget m₀.K (m₀.e ∘ ψ₀))
    (hg : ∀ i c, Stored m₀.ι (p₀ i c) (seed i c))
    (hprice : ∀ i c j, (p₀ i c).h none ((palette m₀ x₀).1.1.comp m₀.ι) j ≤ m₀.S (ψ₀ j))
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
    {F : Fin G.w → I → Type} [∀ i c, Fintype (F i c)]
    (ψ : ∀ i c, F i c ↪ m.L) (ψ' : Unit ↪ m.L)
    (moving : ∀ i c, Air (F (idx i) c) qbar (l (idx i) c).XM)
    (js jc : m.L) {ζ : m.K} (h : IsPrimitiveRoot ζ d) (hj : js ≠ jc)
    (hslot : SharedSlot s m₀ m jc₀ jc) (hψ' : ψ' () = jc) (hζ : m₀.ι ζ₀ = m.ι ζ)
    (first second : Fin n → (Block B.W.gen.portLayout m.L m.K)ˣ)
    (hY : B.sites.Nonempty) (hr : B.W.Plain r)
    (hrow : ∀ i, m.rows i =
      (SheetRow.ofLeaves (B := B) js jc N d m.ι h u v
        (fun c =>
          (l (idx i) c).inVariables (ψ (idx i) c) ψ' (moving i c) (seed (idx i) c))
        (perm (idx i)) (first i) (second i) (present (idx i)) (future (idx i)) hY
        (C₁ (idx i)) (C₂ (idx i))).data)
    (hs : ∀ i c, Stored m.ι m.s
      (((l (idx i) c).inVariables (ψ (idx i) c) ψ' (moving i c) (seed (idx i) c)).gate
        js jc N d m.ι h))
    (axis : ∀ i c, Axes (F (idx i) c))
    (price : ∀ i c, GrowthBudget m.K (m.e ∘ ψ (idx i) c))
    (hst : ∀ i c, Stored m.ι (price i c) (moving i c))
    (hlt : ∀ i c j, (price i c).h none ((endpoint).1.1.comp m.ι) j < m.S (ψ (idx i) c j))
    (he : ∀ i c (a : Fin N) (b : Fin d), ∀ᶠ z in 𝓝 0,
      let y := FourierPump.read js jc ((endpoint).1.1 (m.ι ζ)) point₀ a b ∘ ψ (idx i) c
      let u := ordinaryRay (axis i c) y z
      ∃ h : AbsoluteGate (endpoint).1.1 u (moving i c),
        GM (Q i z) (idx i) c a b = evalUnit (endpoint).1.1 u (moving i c) h) :
    let GS := fun i c (_ : Fin N) (k : Fin d) =>
      evalUnit (palette m₀ x₀).1.1 _ (seed i c)
        (absolute_seed_cusp m₀ x₀ (hg i c) (hprice i c) h₀ζ hψ₀ k)
    (G.leafCover l GM GS perm r present future C₁ C₂ q fallback hS hgen hρ hm).Assigned
      m x₁ v (p 1) := by
  intro GS
  let L₁ (i : Fin G.w) (c : I) := (l i c).inVariables (ψ i c) ψ' 1 (seed i c)
  exact G.assigned_at_end perm r present future C₁ C₂ q hS hgen hρ m x₁
    L₁ GM GS fallback hm ho hc h₀ h₁ p hp hps Q idx hV hQ ha moving (fun i => seed (idx i))
    js jc h hj first second hY hr hrow hs axis price hst hlt he
    (fun i c => absolute_seed_shared o a₀ a t₀ t hslot hψ₀ hψ' (hg (idx i) c) (hprice (idx i) c))
    (fun i c => absolute_seed_read_shared o a₀ a t₀ t hslot hψ₀ hψ' h₀ζ hζ hj
      (hg (idx i) c) (hprice (idx i) c))
    (fun i c => evalUnit_seed_read_shared o a₀ a t₀ t hslot hψ₀ hψ' h₀ζ hζ hj
      (hg (idx i) c) (hprice (idx i) c))

end
end SectionConjecture.LogBound.TraceCharts.GraphData
