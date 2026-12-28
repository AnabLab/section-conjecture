import SectionConjecture.LogBound.PriceChange.ChartRoute
import SectionConjecture.LogBound.PriceChange.SharedSlots

/-!
# Moving charts on the common set of physical arguments

Trsync 35–49. A wire uses its two distinguished axes and the passive
slots assigned to that wire. The arguments of a single port restrict
to the moving readings and the scalar branch of each marking.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation Circuit CAT VolumeComparison
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Construction BoundaryCosts BoundaryCosts.Physical Schanuel.ThermalPrice
open OAI.AlgebraicGeometry.ZilberPink
open JointPlan LeafLinks RowLaws
open scoped Grid Alphabet Classical

local instance sharedChartSky : InterpolationSystem := recovery.sky
local instance sharedChartRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Arena.Facts.holds

namespace Moving

section Extension

variable {A Y : Type} (source : Bool ↪ A) (axis : Bool ↪ Y)
    (p : {x // x ∉ Set.range source} ↪ Y) (hsep : ∀ b x, axis b ≠ p x)

private def splitWire : Bool ⊕ {x // x ∉ Set.range source} ≃ A :=
  (Equiv.sumCongr (Equiv.ofInjective source source.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range source))

/-- Extend a passive assignment by two distinguished coordinates. -/
def extendWire : A ↪ Y :=
  (splitWire source).symm.toEmbedding.trans
    ⟨Sum.elim axis p, axis.injective.sumElim p.injective hsep⟩

theorem extendWire_axis (b : Bool) :
    extendWire source axis p hsep (source b) = axis b := by
  change Sum.elim axis p ((splitWire source).symm (splitWire source (.inl b))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem extendWire_passive (x : {x // x ∉ Set.range source}) :
    extendWire source axis p hsep x.val = p x := by
  change Sum.elim axis p ((splitWire source).symm (splitWire source (.inr x))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem extendWire_comp {X : Type} (f : Y → X) (g : A → X)
    (ha : ∀ b, f (axis b) = g (source b)) (hp : ∀ x, f (p x) = g x.val) :
    f ∘ extendWire source axis p hsep = g := by
  funext x
  rw [Function.comp_apply]
  by_cases hx : x ∈ Set.range source
  · obtain ⟨b, rfl⟩ := hx
    rw [extendWire_axis, ha]
  · exact (congrArg f (extendWire_passive source axis p hsep ⟨x, hx⟩)).trans (hp ⟨x, hx⟩)

end Extension

variable {B Y : Type} [Fintype B] {ι : B → Type} [∀ j, Finite (ι j)] {k J ε : ℝ}
    (v : Moving ι k J ε) (axis : Bool ↪ Y) (p : ∀ t, v.Passive t ↪ Y)
    (hsep : ∀ t b x, axis b ≠ p t x)
    (e : Y → ℕ+) (S : Y → ℝ) (θ : Y → Circle)
    (he : e ∘ axis = v.ℓ.e) (hS : S ∘ axis = v.ℓ.S)
    (hp : ∀ t x, e (p t x) = (v.r t).e x.val)
    (hW : ∀ t x, S (p t x) = (v.r t).W x.val)
    (hθ : ∀ t x, θ (p t x) = (v.r t).phase x.val)

/-- Fix the coordinate type and the passive embeddings before sampling
the ordinary arguments. Only the last compatibility uses the angles. -/
def chartOfPassive : v.Chart Y where
  wire t := extendWire (v.r t).axis axis (p t) (hsep t)
  axis := axis
  e := e
  S := S
  phase := θ
  active t := extendWire_axis (v.r t).axis axis (p t) (hsep t)
  orders t := extendWire_comp (v.r t).axis axis (p t) (hsep t) e (v.r t).e
    (fun b => (congrFun he b).trans ((v.r t).orders b).symm) (hp t)
  depths t := extendWire_comp (v.r t).axis axis (p t) (hsep t) S (v.r t).W
    (fun b => (congrFun hS b).trans ((v.r t).scale b).symm) (hW t)
  passive t x hx :=
    (congrArg θ (extendWire_passive (v.r t).axis axis (p t) (hsep t) ⟨x, hx⟩)).trans
      (hθ t ⟨x, hx⟩)

theorem chartOfPassive_wire (t) (x : v.Passive t) :
    (v.chartOfPassive axis p hsep e S θ he hS hp hW hθ).wire t x.val = p t x :=
  extendWire_passive (v.r t).axis axis (p t) (hsep t) x

/-- Equality of the angles is checked on the two moving axes and
on each used ordinary coordinate. Unused coordinates remain free. -/
theorem chartOfPassive_read (z : Spin) (y : Y → Circle) (ha : ∀ b, y (axis b) = z b)
    (hy : ∀ t x, y (p t x) = θ (p t x)) (t) :
    Puiseux.tint e S y ∘ (v.chartOfPassive axis p hsep e S θ he hS hp hW hθ).wire t =
      (v.r t).palette z := by
  apply (v.chartOfPassive axis p hsep e S θ he hS hp hW hθ).read_wire z y ha _ t
  intro u x hx
  rw [chartOfPassive_wire v axis p hsep e S θ he hS hp hW hθ u ⟨x, hx⟩]
  exact hy u _

end Moving

namespace MarkedArray

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    (v : MarkedArray a ι w η J α e G M entry) (i : Request h d × Test)

open Plant.Readings (count)

namespace SharedSlots

variable (profiles : Finset Profile) (cap : ℕ)

variable (hmem : ∀ j t x, profile v i j t x ∈ profiles)
    (hcap : ∀ j t, ∀ p ∈ profiles, Fintype.card {x // profile v i j t x = p} ≤ cap)
    (c : v.CommonCusps i) (δ : {s : ℝ // 0 < s}) (ω : Circle)
    (j : Fin (count Γ m i))

/-- The moving axes are shared. The chart phase is used only on the
passive slots, leaving all private readings free. -/
def chart : (v.pairAt i j).moving.Chart (Coordinates profiles cap) :=
  (v.pairAt i j).moving.chartOfPassive (moving profiles cap)
    (fun t => (passive v i profiles cap hmem hcap j t).trans Function.Embedding.inr)
    (fun _ _ _ => Sum.inl_ne_inr)
    (orders profiles cap c) (depths profiles cap c δ)
    (Sum.elim (fun _ => 1) (phase profiles cap ω))
    (moving_orders profiles cap c j) (moving_depths profiles cap c δ j)
    (passive_orders profiles cap hmem hcap c j) (passive_depths profiles cap hmem hcap c δ j)
    (passive_phase v i profiles cap hmem hcap ω j)

theorem chart_passive (t) (x : (v.pairAt i j).moving.Passive t) :
    (chart v i profiles cap hmem hcap c δ ω j).wire t x.val =
      .inr (passive v i profiles cap hmem hcap j t x) :=
  Moving.extendWire_passive ((v.pairAt i j).moving.r t).axis (moving profiles cap)
    ((passive v i profiles cap hmem hcap j t).trans Function.Embedding.inr)
    (fun _ _ => Sum.inl_ne_inr) x

theorem chart_passive_read (y : Coordinates profiles cap → Circle)
    (ho : ∀ u, y (.inr u) = phase profiles cap ω u) (t) (x : (v.pairAt i j).moving.Passive t) :
    let q := chart v i profiles cap hmem hcap c δ ω j
    y (q.wire t x.val) = q.phase (q.wire t x.val) := by
  dsimp only
  rw [chart_passive]
  exact ho _

/-- The price route from the two shared cusps, one common scalar
auxiliary depth and the passive slots of each marking. -/
def route {K : Type} [Field K] [NumberField K] {o : ℕ}
    (hδ : ∀ j, (v.pairAt i j).scalar.ℓ.S true = δ.val)
    (φ : K →+* qbar) (cover : v.FieldCover i φ)
    (slot : Coordinates profiles cap ↪ Fin o)
    (wind : Coordinates profiles cap → ℕ+) (shift : Coordinates profiles cap → Circle) :
    Installation.ChartRoute v i (Coordinates profiles cap) K o where
  φ := φ
  cover := cover
  p := orders profiles cap c
  S := depths profiles cap c δ
  depth := positive profiles cap c δ
  q := chart v i profiles cap hmem hcap c δ ω
  χ _ := scalar profiles cap
  he _ := rfl
  hd _ := rfl
  he' := scalar_orders profiles cap c
  hd' j := scalar_depths profiles cap c δ j (hδ j)
  x := moving profiles cap false
  y := scalar profiles cap false
  hx _ := rfl
  hy _ := rfl
  slot := slot
  wind := wind
  shift := shift

end SharedSlots

end MarkedArray

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
