import SectionConjecture.LogBound.TraceCharts.LeafCover
import SectionConjecture.LogBound.TraceCharts.GateEndpoint
import SectionConjecture.LogBound.TraceCharts.FourierRay

/-!
# Assignment at the end of the ordinary displacement

Trmark 309–318 and trmean 217–250. The moving matrices are only
identified locally at the initial fibre. For each row retain the
budget of the moving factor, before inclusion in the point gate.
The seeds and the entire row layout stay fixed along the path.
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
  (m : MarkedRows hk b j n q (c.ordinary + c.privateDim)) (x : Arch c b ι)

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

local notation "endpoint" => palette m x
local notation "point₀" => tint m.e m.S (Prod.snd (palette m x))

/-- A holomorphic period displacement, the moving gate germs and
the unchanged seed readings give the assignment at the physical point. -/
theorem assigned_at_end [NeZero n] [NeZero N] [NeZero d]
    (l : Fin G.w → I → PointLeaf N d m.L B.Leg)
    (GM : (G.D →+* ℂ) → ∀ i c, Fin N → Fin d → (Matrix (l i c).XM (l i c).XM ℂ)ˣ)
    (GS : ∀ i c, Fin N → Fin d → (Matrix (l i c).XS (l i c).XS ℂ)ˣ)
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
    (moving : ∀ i c, Air (l (idx i) c).I qbar (l (idx i) c).XM)
    (seed : ∀ i c, Air (l (idx i) c).I' qbar (l (idx i) c).XS)
    (js jc : m.L) {ζ : m.K} (h : IsPrimitiveRoot ζ d) (hj : js ≠ jc)
    (first second : Fin n → (Block B.W.gen.portLayout m.L m.K)ˣ)
    (hY : B.sites.Nonempty) (hr : B.W.Plain r)
    (hrow : ∀ i, m.rows i =
      (SheetRow.ofLeaves (B := B) js jc N d m.ι h u v
        (fun c => { l (idx i) c with gM := moving i c, gS := seed i c })
        (perm (idx i)) (first i) (second i) (present (idx i)) (future (idx i)) hY
        (C₁ (idx i)) (C₂ (idx i))).data)
    (hs : ∀ i c, Stored m.ι m.s
      ({ l (idx i) c with gM := moving i c, gS := seed i c }.gate js jc N d m.ι h))
    (axis : ∀ i c, Axes (l (idx i) c).I)
    (price : ∀ i c, GrowthBudget m.K (m.e ∘ (l (idx i) c).ψM))
    (hst : ∀ i c, Stored m.ι (price i c) (moving i c))
    (hlt : ∀ i c j, (price i c).h none ((endpoint).1.1.comp m.ι) j < m.S ((l (idx i) c).ψM j))
    (he : ∀ i c (a : Fin N) (b : Fin d), ∀ᶠ z in 𝓝 0,
      let y := FourierPump.read js jc ((endpoint).1.1 (m.ι ζ)) point₀ a b ∘ (l (idx i) c).ψM
      let u := ordinaryRay (axis i c) y z
      ∃ h : AbsoluteGate (endpoint).1.1 u (moving i c),
        GM (Q i z) (idx i) c a b = evalUnit (endpoint).1.1 u (moving i c) h)
    (hS₀ : ∀ i c, AbsoluteGate (endpoint).1.1 (point₀ ∘ (l (idx i) c).ψS) (seed i c))
    (hSeed : ∀ i c (s : Fin N) (k : Fin d), AbsoluteGate (endpoint).1.1
      (FourierPump.read js jc ((endpoint).1.1 (m.ι ζ)) point₀ s k ∘ (l (idx i) c).ψS) (seed i c))
    (hGS : ∀ i c s k, GS (idx i) c s k = evalUnit (endpoint).1.1 _ (seed i c) (hSeed i c s k)) :
    (G.leafCover l GM GS perm r present future C₁ C₂ q fallback hS hgen hρ hm).Assigned
      m x v (p 1) := by
  let ω : Circle := ⟨(endpoint).1.1 (m.ι ζ), by
    change dist ((endpoint).1.1 (m.ι ζ)) 0 = 1
    rw [dist_zero_right]
    exact FourierPump.norm_eq_one_of_pow_eq_one (NeZero.ne d)
      (by rw [← map_pow, ← map_pow, h.pow_eq_one, map_one, map_one])⟩
  let F := I × Fin N × Fin d
  let y (i : Fin n) (t : F) :=
    FourierPump.read js jc ω point₀ t.2.1 t.2.2 ∘ (l (idx i) t.1).ψM
  have hy (i : Fin n) (t : F) (j) :
      ‖y i t j‖ = rad (m.e ∘ (l (idx i) t.1).ψM) (m.S ∘ (l (idx i) t.1).ψM) j :=
    fourier_ray_norm (js := js) (jc := jc) (l (idx i) t.1).ψM ω m.e m.S
      (endpoint).2 t.2.1 t.2.2 j
  obtain ⟨a, hₐ⟩ := continue_gate_values (T := fun _ : Fin n => F)
    (X := fun i t => (l (idx i) t.1).XM) (J := fun i t => (l (idx i) t.1).I)
    ho hc h₀ h₁ hS G.ρ hρ p hp hps Q idx hV hQ ha
    (fun i t δ => GM δ (idx i) t.1 t.2.1 t.2.2)
    (fun U hU hUs F hF i t => hm U hU hUs F hF (idx i) t.1 t.2.1 t.2.2)
    (endpoint).1.1 m.ι (fun i t => axis i t.1)
    (fun i t => m.e ∘ (l (idx i) t.1).ψM) (fun i t => m.S ∘ (l (idx i) t.1).ψM)
    (fun i t => price i t.1) (fun i t => moving i t.1)
    (fun i t => hst i t.1) (fun i t => hlt i t.1) y hy
    (fun i t => he i t.1 t.2.1 t.2.2)
  let a' : Fin n ↪ Sol (G.ρ (p 1)) G.D × Fin G.w :=
    ⟨fun i => ((a i).1, idx i), by
      have he' : (fun i => ((a i).1, idx i)) = ⇑a :=
        funext fun i => Prod.ext rfl (hₐ i).1.symm
      rw [he']
      exact a.injective⟩
  have hM₀ (i c) : AbsoluteGate (endpoint).1.1 (point₀ ∘ (l (idx i) c).ψM) (moving i c) :=
    absoluteGate_of_stored (hst i c) (endpoint).1.1 (S := m.S ∘ (l (idx i) c).ψM)
      (fun j => (hlt i c j).le) (fun j => norm_tint m.e m.S (endpoint).2 _)
  exact G.leafCover_assigned perm r present future C₁ C₂ q hS hgen hρ m x l GM GS fallback hm
    (p 1) a' moving seed js jc h hj first second hY hr hrow hs hM₀ hS₀
    (fun i c a b => ((hₐ i).2 (c, a, b)).choose) hSeed
    (fun i c a b => ((hₐ i).2 (c, a, b)).choose_spec) hGS

end

end SectionConjecture.LogBound.TraceCharts.GraphData
