import SectionConjecture.LogBound.TraceCharts.MarkWindow
import SectionConjecture.LogBound.TraceCharts.GateHolo

/-!
# Leaf windows over the joint marking graph

Trmean 190–255. Each joint marking fixes every moving matrix of a
window. The seed matrices and the port layout are held fixed as the
point varies. The row labels can change between the endpoints.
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
  (leaf : Fin G.w → I → PointLeaf N d L B.Leg)
  (GM : (G.D →+* ℂ) → ∀ i c, Fin N → Fin d →
    (Matrix (leaf i c).XM (leaf i c).XM ℂ)ˣ)
  (GS : ∀ i c, Fin N → Fin d → (Matrix (leaf i c).XS (leaf i c).XS ℂ)ˣ)
  (perm : Fin G.w → J → Equiv.Perm B.Leg) (r : X ≃ B.Leg)
  (present future : Fin G.w → Set B.Leg) (C₁ C₂ : Fin G.w → ℝ) (q : ℝ)

/-- Moving gates on the actual samples over one point of the joint sheet. -/
def leafValues (δ : G.D →+* ℂ) (i : Fin G.w) : Stack.Window B θ A D :=
  complexWindow (fun c => complexLeaf (leaf i c) (GM δ i c) (GS i c)) (perm i) r
    (present i) (future i) (C₁ i) (C₂ i) q

local notation "values" => G.leafValues (B := B) (θ := θ) (A := A) (D := D)
  leaf GM GS perm r present future C₁ C₂ q

variable (fallback : Fin G.w → Stack.Window B θ A D) (hS : IsOpen S)
  (hgen : Algebra.adjoin G.R (Set.range G.coord) = ⊤)
  (hρ : ∀ f, ∀ z ∈ S, AnalyticAt ℂ (fun z => G.ρ z f) z)
  (hm : ∀ (U : Set (Space g)), IsOpen U → U ⊆ S → ∀ Q : Space g → G.D →+* ℂ,
    (∀ z ∈ U, (∀ f, Q z (algebraMap G.R G.D f) = G.ρ z f) ∧
      ∀ f, AnalyticAt ℂ (fun w => Q w f) z) →
    ∀ i c l b, Holo U fun z => (GM (Q z) i c l b).val)

include hS hgen hρ hm in
theorem regular_leafValues :
    ∀ i, ∀ p ∈ G.graph ∩ S ×ˢ Set.univ, ∃ V ∈ 𝓝 p,
      Regular (fun p => G.onMarkings (values) fallback p i)
        (G.graph ∩ S ×ˢ Set.univ ∩ V) := by
  refine G.regular_onMarkings _ _ hgen hS hρ ?_
  intro x hx Q hQ
  obtain ⟨U, hu, hop, hx'⟩ := mem_nhds_iff.mp (inter_mem (hS.mem_nhds hx) hQ)
  have hh := hm U hop (fun _ hy => (hu hy).1) Q (fun _ hy => (hu hy).2)
  exact ⟨U, hop.mem_nhds hx', fun i =>
    regular_leafWindow N d (leaf i) (fun z => GM (Q z) i) (GS i) (hh i) (perm i) r
      (present i) (future i) (C₁ i) (C₂ i) q⟩

/-- The cover of the whole window, with evaluations indexed by a
single point of the joint sheet. -/
def leafCover [NeZero n] : Cover G.Point n Λ S B θ A D :=
  G.coverOn hS (G.periodic_onMarkings (values) fallback)
    (G.regular_leafValues leaf GM GS perm r present future C₁ C₂ q fallback hS hgen hρ hm)

section Endpoint

open HodgeBounds FourierGates

variable {κ : ℝ} {hk : 2 ≤ κ} {b j : ℕ} {c : Parameters} {ι : Type}
  {u v : Term (Atom I J)}
  (m : MarkedRows hk b j n q (c.ordinary + c.privateDim)) (x : Arch c b ι)

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

local notation "endpoint" => palette m x
local notation "point₀" => tint m.e m.S (Prod.snd (palette m x))

/-- Read the rows at one endpoint, in the order specified by `a`.
The moving and seed gates of each row may vary. They retain the
ports, renamings and assembly of the chosen window. -/
theorem leafCover_assigned [NeZero n] [NeZero N] [NeZero d]
    (l : Fin G.w → I → PointLeaf N d m.L B.Leg)
    (GM : (G.D →+* ℂ) → ∀ i c, Fin N → Fin d → (Matrix (l i c).XM (l i c).XM ℂ)ˣ)
    (GS : ∀ i c, Fin N → Fin d → (Matrix (l i c).XS (l i c).XS ℂ)ˣ)
    (fallback : Fin G.w → Stack.Window B (units hk b j).lam (Branch.compile u) D)
    (hm : ∀ (U : Set (Space g)), IsOpen U → U ⊆ S → ∀ Q : Space g → G.D →+* ℂ,
      (∀ z ∈ U, (∀ f, Q z (algebraMap G.R G.D f) = G.ρ z f) ∧
        ∀ f, AnalyticAt ℂ (fun w => Q w f) z) →
      ∀ i c s k, Holo U fun z => (GM (Q z) i c s k).val)
    (z : Space g) (a : Fin n ↪ Sol (G.ρ z) G.D × Fin G.w)
    (moving : ∀ i c, Air (l (a i).2 c).I qbar (l (a i).2 c).XM)
    (seed : ∀ i c, Air (l (a i).2 c).I' qbar (l (a i).2 c).XS)
    (js jc : m.L) {ζ : m.K} (h : IsPrimitiveRoot ζ d) (hj : js ≠ jc)
    (first second : Fin n → (Block B.W.gen.portLayout m.L m.K)ˣ)
    (hY : B.sites.Nonempty) (hr : B.W.Plain r)
    (hrow : ∀ i, m.rows i =
      (SheetRow.ofLeaves (B := B) js jc N d m.ι h u v
        (fun c => { l (a i).2 c with gM := moving i c, gS := seed i c })
        (perm (a i).2) (first i) (second i) (present (a i).2) (future (a i).2) hY
        (C₁ (a i).2) (C₂ (a i).2)).data)
    (hs : ∀ i c, Stored m.ι m.s
      ({ l (a i).2 c with gM := moving i c, gS := seed i c }.gate js jc N d m.ι h))
    (hM₀ : ∀ i c, AbsoluteGate (endpoint).1.1 (point₀ ∘ (l (a i).2 c).ψM) (moving i c))
    (hS₀ : ∀ i c, AbsoluteGate (endpoint).1.1 (point₀ ∘ (l (a i).2 c).ψS) (seed i c))
    (hM : ∀ i c (s : Fin N) (k : Fin d), AbsoluteGate (endpoint).1.1
      (FourierPump.read js jc ((endpoint).1.1 (m.ι ζ)) point₀ s k ∘ (l (a i).2 c).ψM) (moving i c))
    (hSeed : ∀ i c (s : Fin N) (k : Fin d), AbsoluteGate (endpoint).1.1
      (FourierPump.read js jc ((endpoint).1.1 (m.ι ζ)) point₀ s k ∘ (l (a i).2 c).ψS) (seed i c))
    (hGM : ∀ i c s k, GM (a i).1.toRingHom (a i).2 c s k =
      evalUnit (endpoint).1.1 _ (moving i c) (hM i c s k))
    (hGS : ∀ i c s k, GS (a i).2 c s k = evalUnit (endpoint).1.1 _ (seed i c) (hSeed i c s k)) :
    (G.leafCover l GM GS perm r present future C₁ C₂ q fallback hS hgen hρ hm).Assigned
      m x v z := by
  let actual := fun i c => { l (a i).2 c with gM := moving i c, gS := seed i c }
  let rows := fun i => SheetRow.ofLeaves (B := B) js jc N d m.ι h u v (actual i)
    (perm (a i).2) (first i) (second i) (present (a i).2) (future (a i).2) hY
    (C₁ (a i).2) (C₂ (a i).2)
  refine G.assigned_on m x hS (G.periodic_onMarkings _ fallback)
    (G.regular_leafValues l GM GS perm r present future C₁ C₂ q fallback hS hgen hρ hm)
    z a rows hrow ?_
  intro i
  rw [G.onMarkings_coords]
  exact evaluates_ofLeaves (B := B) (u := u) (v := v) (D := D) (e' := m.e) (s := m.s)
    N d js jc m.ι h hj (actual i) (perm (a i).2)
    (first i) (second i) (present (a i).2) (future (a i).2) hY (C₁ (a i).2) (C₂ (a i).2)
    (hs i) m.e m.S (endpoint) q r hr (hM₀ i) (hS₀ i) (hM i) (hSeed i)
    (GM (a i).1.toRingHom (a i).2) (GS (a i).2) (hGM i) (hGS i)

end Endpoint

end

end SectionConjecture.LogBound.TraceCharts.GraphData
