import SectionConjecture.LogBound.TraceCharts.ReferencePeriod
import SectionConjecture.LogBound.TraceCharts.RebaseWindow

/-!
# A single evaluation for all labels in a physical window

Trmark 437–483. Start with the ordered family for a label, before
restricting to the physical path. Precompose the graph and the
Taylor reading by the same change on the translated cover. Read the
new graph in the common period chart and use its discs throughout.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open AlgebraicGeometry
open SAV AV OAI.NumberTheory.Transcendence Vertical Trace TraceRows Filter Topology

variable {k : Type} [Field k] [Algebra k ℂ] {G : AbVar k} {O : OriginChart G}
variable {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {incl : F →+* k}
  (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ)
  (a : SFT.Cart (Sp.map incl) (model G).alg (model A).alg)
  {g : ℕ} (ℓ : Space g ≃ₗ[ℂ] (model A).Lie (Vertical.base F ℂ))
  {n N : ℕ} {V : Vertical.Universal G n} {U : TorusCharts.ScalarOpen V.family}
  {K L : Type} [Field K] [Field L] [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B₀ : TorusCharts.Centre U N K L} {J I₀ H : Type} {D : B₀.Paths J I₀ H}
  {s : V.family.Normalized O} {ι : Type} {u : ι → O.R} {σ : k →+* ℂ}
  {C : D.OnCover s u σ} {Λ : Trace.Basis g} {S : Set (Space g)}

local notation "R" => Localization.Away C.P.d

variable (ev : Evaluation C Λ S) {x : Space g} (hx : x ∈ S)
    (hE : ∀ z ∈ S, ev.u z = chartValue O (pointAt hincl a ℓ z))
    {E A₀ : Type} [CommRing E] [CommRing A₀]
    [Algebra (Localization.Away C.P.d) E] [Algebra (Localization.Away C.P.d) A₀]
    [Algebra E A₀] [IsScalarTower (Localization.Away C.P.d) E A₀]

variable (ev₁ : Evaluation C Λ S)

omit [Algebra k ℂ] in
/-- The original path identity suffices. Rebasing acts on the
localized evaluation and commutes with the translated cover. -/
theorem rebase_path
    (f : R ≃+* R) (j : E ≃+* E)
    (hj : ∀ r : R, j (algebraMap R E r) = algebraMap R E (f r))
    (hρ : ∀ v ∈ S, (ev₁.ρ hx v).comp f.toRingHom = ev.ρ hx v)
    {v : Space g} (hv : v ∈ S) (r : E →+* ℂ)
    (hr : (r.comp (algebraMap R E)).comp (algebraMap O.R R) = ev₁.u v) :
    ((r.comp j.toRingHom).comp (algebraMap R E)).comp (algebraMap O.R R) = ev.u v := by
  have h : r.comp (algebraMap R E) = ev₁.ρ hx v := by
    apply IsLocalization.ringHom_ext (Submonoid.powers C.P.d)
    rw [hr]
    refine RingHom.ext fun a => ?_
    rw [RingHom.comp_apply, ev₁.ρ_algebraMap, ev₁.site_of_mem hv]
  have h' : (r.comp j.toRingHom).comp (algebraMap R E) = ev.ρ hx v := by
    rw [← hρ v hv, ← h]
    exact RingHom.ext fun a => congrArg r (hj a)
  rw [h']
  refine RingHom.ext fun a => ?_
  rw [RingHom.comp_apply, ev.ρ_algebraMap, ev.site_of_mem hv]

include hE in
set_option maxHeartbeats 400000 in
/-- Transfer the ordered graph to the common period evaluation,
retaining the order of the rows at every multiplicity. -/
theorem rebase_graph
    (f : R ≃+* R) (j : E ≃+* E) (e : A₀ ≃+* A₀)
    (hj : ∀ r : R, j (algebraMap R E r) = algebraMap R E (f r))
    (he : ∀ x, e (algebraMap E A₀ x) = algebraMap E A₀ (j x))
    (hρ : ∀ v ∈ S, (ev₁.ρ hx v).comp f.toRingHom = ev.ρ hx v)
    (disc : (A₀ →+* ℂ) → Prop)
    (hb : ∀ {v : Space g}, v ∈ S → ∀ φ : A₀ →+* ℂ,
      (∀ r, φ (algebraMap R A₀ r) = ev.ρ hx v r) → disc φ)
    {m : ℕ} {Y₁ : Type} [TopologicalSpace Y₁] [Zero Y₁]
    (v : Y₁ → Space g) (graph : Fin m → Y₁ → A₀ →+* ℂ)
    {W : Set Y₁} (hW : W ∈ 𝓝 0)
    (hQ : ∀ t x, ContinuousOn (fun y => graph t y x) W)
    (ha : ∀ y ∈ W, v y ∈ S ∧ WindowOrder (ev₁.ρ hx (v y)) (fun t => graph t y))
    (p : ℂ → Space g) (hp : ∀ᶠ z in 𝓝 0, p z ∈ S)
    (γ : ℂ → Y₁) (hc : Continuous γ) (hγ : γ 0 = 0)
    (r : Fin m → Y₁ → E →+* ℂ)
    (hr : ∀ t y, y ∈ W → r t y = (graph t y).comp (algebraMap E A₀)) (t₀ : Fin m)
    (hsum : ∀ᶠ z in 𝓝 0, ((r t₀ (γ z)).comp
      (algebraMap R E)).comp (algebraMap O.R R) = ev₁.u (p z)) :
    let graph' := fun t y => (graph t y).comp e.toRingHom
    (∀ t x, ContinuousOn (fun y => graph' t y x) W) ∧
    (∀ t y, y ∈ W → (r t y).comp j.toRingHom = (graph' t y).comp (algebraMap E A₀) ∧
      disc (graph' t y)) ∧
    ∃ V ∈ 𝓝 (0 : ℂ), Set.MapsTo γ V W ∧ ∀ {n w : ℕ} (order : Fin n ≃ Fin m × Fin w),
      (∀ i x, ContinuousOn (fun z => graph' (order i).1 (γ z) x) V) ∧
      ∀ z ∈ V, ∃ a : Fin n ↪ Sol (ev.ρ hx (p z)) A₀ × Fin w,
        ∀ i, (a i).1.toRingHom = graph' (order i).1 (γ z) ∧ (a i).2 = (order i).2 := by
  intro graph'
  have hQ' (t x) : ContinuousOn (fun y => graph' t y x) W := hQ t (e x)
  have ha' (y) (hy : y ∈ W) :
      v y ∈ S ∧ WindowOrder (ev.ρ hx (v y)) (fun t => graph' t y) :=
    ⟨(ha y hy).1, fun {_ _} order =>
      WindowOrder.change (Q := fun t => graph t y) (x := ev₁.ρ hx (v y))
        hj he (ha y hy).2 (hρ _ (ha y hy).1) order⟩
  have hr' (t y) (hy : y ∈ W) : (r t y).comp j.toRingHom = (graph' t y).comp (algebraMap E A₀) := by
    rw [hr t y hy]
    exact RingHom.ext fun x => congrArg (graph t y) (he x).symm
  refine ⟨hQ', fun t y hy => ⟨hr' t y hy, ?_⟩, ?_⟩
  · exact hb (ha' y hy).1 _ (WindowOrder.over
      (x := ev.ρ hx (v y)) (Q := fun t => graph' t y) (ha' y hy).2 t)
  · have ht : Tendsto γ (𝓝 0) (𝓝 0) := hγ ▸ hc.continuousAt (x := 0)
    refine ordered_period_germ (E := E) (A₀ := A₀) hincl a ℓ ev hx hE v p hp graph'
      hW hQ' ha' γ hc hγ t₀ (fun z => (r t₀ (γ z)).comp j.toRingHom)
      ((ht.eventually hW).mono fun z hz => hr' t₀ _ hz) ?_
    filter_upwards [hsum, hp] with z hz hz'
    rw [← hE _ hz']
    exact rebase_path ev hx ev₁ f j hj hρ hz' (r t₀ (γ z)) hz

end SectionConjecture.LogBound.TraceCharts
