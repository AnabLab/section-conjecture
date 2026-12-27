import SectionConjecture.LogBound.TraceCharts.LeafCover
import SectionConjecture.LogBound.TraceCharts.WindowBounds

/-!
# Operator estimates on the whole cover from the two factors of each point

Trmean 217–250. The local estimates may have different rates for
each window. Use the same upper bound for every window and fibre.
The three comparison lemmas are the separate inputs from #3469,
#3471 and #3568.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.GraphData

open Filter Topology Trace TraceRows InternalSheets
open OAI.NumberTheory.Transcendence VolumeComparison Schanuel.ThermalPrice
open Pivot FullRows
open Real (exp)
open scoped Classical

variable {g n : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)} (G : GraphData g Λ S n)
  {X : Type} [Fintype X] [DecidableEq X] (B : Scored.Bank X)
  {I J : Type} (A D : Branch (Atom I J)) (θ : ℝ)

/-- The independent estimates used at the three stages of the cover.
The same bank, temperature and two branches are used throughout. -/
structure WindowEstimates [NeZero n] : Prop where
  /-- Transfer a bound on markings to the cover. -/
  markings (values : (G.D →+* ℂ) → Fin G.w → Stack.Window B θ A D)
    (fallback : Fin G.w → Stack.Window B θ A D) (hS : IsOpen S)
    (hreg : ∀ i, ∀ p ∈ G.graph ∩ S ×ˢ Set.univ, ∃ V ∈ 𝓝 p,
      Regular (fun p => G.onMarkings values fallback p i)
        (G.graph ∩ S ×ˢ Set.univ ∩ V))
    {Γ ω σ : ℝ}
    (hb : ∀ z ∈ S, ∀ δ : G.D →+* ℂ,
      (∀ r, δ (algebraMap G.R G.D r) = G.ρ z r) →
      ∀ i, Bounds (values δ i) Γ ω σ) :
    let F := G.coverOn hS (G.periodic_onMarkings values fallback) hreg
    ∀ z ∈ S, ∀ y, F.π y = TraceRows.project Λ z → Bounds (F.W y) Γ ω σ
  /-- Bound a window by its point factors and the wire and score bounds. -/
  window {L : Type} {N d : ℕ}
    (leaf : Fin G.w → I → PointLeaf N d L B.Leg)
    (GM : (G.D →+* ℂ) → ∀ i c, Fin N → Fin d →
      (Matrix (leaf i c).XM (leaf i c).XM ℂ)ˣ)
    (GS : ∀ i c, Fin N → Fin d → (Matrix (leaf i c).XS (leaf i c).XS ℂ)ˣ)
    (perm : Fin G.w → J → Equiv.Perm B.Leg) (r : X ≃ B.Leg)
    (present future : Fin G.w → Set B.Leg) (C₁ C₂ : Fin G.w → ℝ) (q : ℝ)
    (δ : G.D →+* ℂ) (i : Fin G.w) {a b ω σ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 1 ≤ a * b)
    (hM : ∀ c l k, Op (GM δ i c l k).val a ∧ Op (GM δ i c l k)⁻¹.val a)
    (hS : ∀ c l k, Op (GS i c l k).val b ∧ Op (GS i c l k)⁻¹.val b)
    (hw : Op B.W.gen.mat ω)
    (hl : ∀ l, |(Stack.Window.labels A D l).2 / θ| ≤ σ)
    (h₁ : |C₁ i / θ| ≤ σ) (h₂ : |(C₂ i - q) / θ| ≤ σ) :
    Bounds (G.leafValues (B := B) (θ := θ) (A := A) (D := D)
      leaf GM GS perm r present future C₁ C₂ q δ i) (a * b) ω σ
  /-- Enlarge a local rate before passing to all fibres. -/
  rate {T : Stack.Window B θ A D} (d : Level) {a b ω σ R : ℝ}
    (h : Bounds T (exp (a * d.R / d.lam) * exp (b * d.R / d.lam)) ω σ)
    (hab : a + b ≤ R) (hw : ω ≤ exp (R * d.R / d.lam)) (hs : σ ≤ R * d.R / d.lam) :
    Bounds T (exp (R * d.R / d.lam)) (exp (R * d.R / d.lam)) (R * d.R / d.lam)

variable {B A D θ} {L : Type} {N d : ℕ}
  (leaf : Fin G.w → I → PointLeaf N d L B.Leg)
  (GM : (G.D →+* ℂ) → ∀ i c, Fin N → Fin d →
    (Matrix (leaf i c).XM (leaf i c).XM ℂ)ˣ)
  (GS : ∀ i c, Fin N → Fin d → (Matrix (leaf i c).XS (leaf i c).XS ℂ)ˣ)
  (perm : Fin G.w → J → Equiv.Perm B.Leg) (r : X ≃ B.Leg)
  (present future : Fin G.w → Set B.Leg) (C₁ C₂ : Fin G.w → ℝ) (q : ℝ)

variable (fallback : Fin G.w → Stack.Window B θ A D) (hS : IsOpen S)
  (hgen : Algebra.adjoin G.R (Set.range G.coord) = ⊤)
  (hρ : ∀ f, ∀ z ∈ S, AnalyticAt ℂ (fun z => G.ρ z f) z)
  (hm : ∀ (U : Set (Space g)), IsOpen U → U ⊆ S → ∀ Q : Space g → G.D →+* ℂ,
    (∀ z ∈ U, (∀ f, Q z (algebraMap G.R G.D f) = G.ρ z f) ∧
      ∀ f, AnalyticAt ℂ (fun w => Q w f) z) →
    ∀ i c l b, Holo U fun z => (GM (Q z) i c l b).val)

/-- Use the two factor estimates on every joint marking, with no
estimate required for the fallback away from the graph. -/
theorem leafCover_bounds [NeZero n] (h : G.WindowEstimates B A D θ)
    (e : Level) (a b : Fin G.w → ℝ) (R : ℝ) (h₀ : ∀ i, 0 ≤ a i + b i)
    (hab : ∀ i, a i + b i ≤ R)
    (hpair : ∀ z ∈ S, ∀ δ : G.D →+* ℂ,
      (∀ r, δ (algebraMap G.R G.D r) = G.ρ z r) →
      ∀ i c l k,
      let ma := exp (a i * e.R / e.lam)
      let sa := exp (b i * e.R / e.lam)
      (Op (GM δ i c l k).val ma ∧ Op (GM δ i c l k)⁻¹.val ma) ∧
        (Op (GS i c l k).val sa ∧ Op (GS i c l k)⁻¹.val sa))
    (hw : Op B.W.gen.mat (exp (R * e.R / e.lam)))
    (hl : ∀ l, |(Stack.Window.labels A D l).2 / θ| ≤ R * e.R / e.lam)
    (h₁ : ∀ i, |C₁ i / θ| ≤ R * e.R / e.lam)
    (h₂ : ∀ i, |(C₂ i - q) / θ| ≤ R * e.R / e.lam) :
    let F := G.leafCover leaf GM GS perm r present future C₁ C₂ q fallback hS hgen hρ hm
    let t := R * e.R / e.lam
    ∀ z ∈ S, ∀ y, F.π y = TraceRows.project Λ z → Bounds (F.W y) (exp t) (exp t) t := by
  refine h.markings _ fallback hS
    (G.regular_leafValues leaf GM GS perm r present future C₁ C₂ q fallback hS hgen hρ hm) ?_
  intro z hz δ hδ i
  have hp := hpair z hz δ hδ i
  have h₃ : 1 ≤ exp (a i * e.R / e.lam) * exp (b i * e.R / e.lam) := by
    rw [← Real.exp_add, ← add_div, ← add_mul]
    exact Real.one_le_exp (div_nonneg (mul_nonneg (h₀ i) e.R_pos.le) e.lam_pos.le)
  exact h.rate e (h.window leaf GM GS perm r present future C₁ C₂ q δ i
    (Real.exp_pos _).le (Real.exp_pos _).le h₃
    (fun c l k => (hp c l k).1) (fun c l k => (hp c l k).2) hw hl (h₁ i) (h₂ i))
    (hab i) le_rfl le_rfl

end SectionConjecture.LogBound.TraceCharts.GraphData
