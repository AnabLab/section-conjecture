import SectionConjecture.LogBound.PointEndpoint.CompactEndpointPrices
import SectionConjecture.LogBound.LocalSplitting.ReceiverCompact
import SectionConjecture.LogBound.LocalSplitting.CompactUnits

/-!
# One common endpoint estimate for all the captured centres

Bound the sampled units and their inverses on the entire finite cover
of the compact set of pairings. The lift is chosen after the threshold.
The held angles use the same shared coordinates as on the arc.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open SAV AV Division TorusCharts InverseChart Filter
open OAI.NumberTheory.Transcendence Arith VolumeComparison Puiseux
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open LocalSplitting Receiver TraceCharts MovingGates PriceChange.RoleSlots
open LocalSplitting.Receiver.Pullback
open scoped Classical

attribute [local instance] PairPatch.ring PairPatch.alg

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G}
    {σ τ : Type} {u : σ → O.R} {V : TorusCharts.Values O τ} (ν : Parameters O.origin u)
    (patch : PairPatch O V.den (u ∘ ν.index) ν.coord)
    (H : patch.RightData) (E : Type) [CommRing E] [Algebra (Localization.Away V.den) E]

local notation "baseR" => Localization.Away V.den
local notation "ringC" => Cover patch.plus.toRingHom E
local notation "incl" => fromCover patch.plus.toRingHom E

set_option maxHeartbeats 400000 in
/-- The compact set can be supplied by `Selection.compact_retained`.
The bound is uniform over the paired points, the lifts, the held
values and the orders of all roots. -/
theorem eventually_captured_common [Finite τ] [Module.Finite (Localization.Away V.den) E]
    [Algebra.Etale (Localization.Away V.den) E] {k₀ : Type} [Field k₀] [Algebra k₀ patch.A]
    (σ₁ : k₀ →+* ℂ) {P : Set (Sol σ₁ patch.A)} (hP : IsCompact P)
    {bound : ℝ} (hb : 0 ≤ bound) :
    letI := coordinates (k := k) patch.plus.toRingHom E H.args
    let entry : τ → ringC := fun j => incl (algebraMap baseR E (V.coord j).val)
    ∀ᶠ κ : ℝ in atTop, ∀ (q : ringC →+* qbar)
      (f : Receiver.Lift k q (freeze : ν.J ⊕ ν.J → Option ν.J)) (ι : qbar →+* ℂ),
      (∃ b ∈ P, (ι.comp q).comp (algebraMap patch.A ringC) = b.toRingHom) →
    ∀ (χ : k →+* qbar) (ψ : k →+* ℂ)
      (v : O.R →ₐ[k] k) (hv : IsUnit (v V.den)) (x : Sol (Fractions.lift V.den v hv).toRingHom E),
      q.comp incl = χ.comp x.toRingHom → ι.comp χ = ψ →
    ∀ {a charge : ℝ} {Δ : Type} [Fintype Δ] {o n r : ℕ} (belt : BeltAxes Δ o n r a charge)
      (s : ℝ) (j₀ : ν.J ↪ Δ) (ξ : Arc Δ → Circle) (σ₀ κ₀ : ℂ),
      bound + 3 ≤ belt.dep.delta.val → ∀ (E₀ : IntermediateField ℚ qbar),
    let e := belt.ord.common (Δ := Δ)
    let depth := belt.dep.common (Δ := Δ) κ s
    let F := Axes.common E₀ e (fun i => perturb (j₀ i)) (fun i => perturb_free (j₀ i))
    ∀ {K₀ : Type} [Field K₀] {φ : K₀ →+* qbar} {N : ℕ}
      (chart : PointEndpoint.Chart τ φ F.subst N), (∀ j, chart.f j = f.series (entry j)) →
    let z := holdSample axes σ₀ κ₀ (tint e depth (ξ ∘ shared))
    ∃ g : Common Δ → ℝ, ∃ (price : chart.Prices (Emb.ofCompleted none ι) e g)
      (hz : ∀ j, ‖z j‖ < rad e g j),
        (∀ i, g (perturb (j₀ i)) ≤ 2 * κ) ∧
        ∀ j, ‖(PointEndpoint.Chart.sample price hz).value j - ψ (V.atPoint v hv j)‖ ≤
          Real.exp (-(bound * κ)) := by
  let := coordinates (k := k) patch.plus.toRingHom E H.args
  intro entry
  have := cover_etale patch.plus.toRingHom E H.args H.etale
  obtain ⟨T, tT, w, Q, hQ, hw, hit⟩ := compact_family patch.plus.toRingHom E σ₁ hP
  have unit (j : τ) : IsUnit (entry j) :=
    ((V.coord j).isUnit.map (algebraMap baseR E)).map incl
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_compact_units w hQ hw entry unit,
    PointEndpoint.Chart.eventually_compact_common_prices (k := k) w hQ hw
      (freeze : ν.J ⊕ ν.J → Option ν.J) entry] with κ hk units quote
  rintro q f ι ⟨b, h, eq⟩ χ ψ v hv x paired agree a charge Δ _ o n r belt s j₀ ξ σ₀ κ₀
    hδ E₀ e depth F K₀ _ φ N chart hf z
  have here := hit (ι.comp q) b h eq
  have both := units (ι.comp q) here
  obtain ⟨g, price, hz, paid⟩ := quote q f ι here (fun j => (both j).2)
    belt s j₀ ξ σ₀ κ₀ (by linarith only [hb, hδ]) E₀ chart hf
  have size (j : τ) : ‖ψ (V.atPoint v hv j)‖ ≤ Real.exp κ := by
    rw [← paired_common_entry (V := V) ν patch E q ι χ ψ v hv x paired agree j]
    exact (both j).1
  exact ⟨g, price, hz, paid, belt_common_at (V := V) ν patch H E hb hk q f belt s j₀ ξ σ₀ κ₀
    hδ ι χ ψ v hv x paired agree size E₀ chart hf price hz paid⟩

end SectionConjecture.LogBound.TorusExpansion
