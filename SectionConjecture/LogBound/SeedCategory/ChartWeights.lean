import SectionConjecture.LogBound.SeedCategory.ReturnChart
import SectionConjecture.LogBound.JointPlan.Centres.Transfer

/-!
# Label readings in the original detector gauge

Trmark 95–111. The regauged estimate still admits the original
adapted chart. Its labels are read in the order of the packet rows.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.GenericArcs.Formula

open Matrix
open scoped Classical PowerSeries LaurentSeries
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration GeometricDetection
open HodgeMetric Availability Pivot Transport Period Nonstandard

variable {R P : Type} [CommRing R] [Tangent.Current]
    {n : FI} {H : HodgeEstimate n} {φ : P → R →+* ℂ} {j : P → EmbeddingReturn H.B.D}
    {g : GaugeAt φ H j} (c : Formula g)

-- Keep the index inside the transferred expressions, also when l is the
-- extension of a standard index. This is the convention in PacketChart.
abbrev LabelPack [M : World] (l : Ix) := ★(l.α → ℤ)
abbrev GaugePack [M : World] {l : Ix} (Y : EstimateFamily l) := ★(Matrix l.α l.α Y.B.A)
abbrev AdaptPack [M : World] {l : Ix} (Y : EstimateFamily l) (m : GaugePack Y)
    (v : LabelPack l) := ☆(Y.V.Adapts m v)
abbrev FramePack [M : World] [Arith M] {l : Ix} (Y : EstimateFamily l) (m : GaugePack Y)
    (z : Y.Mark) := asMat ℂ l.E l.E ✧(chartFrame Y m ⬡z)
abbrev labelValue [M : World] [Arith M] {l : Ix} (v : LabelPack l) := asVec ℤ l.E ✧v
abbrev LabelEq [M : World] {l : Ix} (w : LabelPack l) (v : n → ℤ) := ☆(HEq w v)

omit [Tangent.Current] in
private theorem weight_at (a : n) (v : n → ℤ) :
    ∀ᵂ M, ∀ (w : LabelPack ☆n) (b : Ix.E ☆n),
      LabelEq w v → ☆(HEq b a) → (v a : ★ℤ) = labelValue w b := by
  eventually M =>
  intro w b hw hb
  rw [‡(JointPlan.Centres.star_intCast (v a))]
  simp only [labelValue, asVec, idIx]
  unfold LabelEq at hw
  transfer +merge [hw, hb]
  obtain rfl := eq_of_heq hw
  obtain rfl := eq_of_heq hb
  rfl

/-- Pull the ordinary adapted chart into the regauged estimate. -/
theorem chart_weights (g : GaugeAt φ H j) :
    ∀ᵂ M, ∀ {Y : EstimateFamily ☆n} (d : Gauge H) (w : SeedCategory.Labels n)
      (e : n.α ≃ Ix.E ☆n), ☆(Y = regauge H d w) →
      (∀ a : n, ☆(HEq ⬡(e a) a)) →
      ∃ (g₀ : GaugePack Y) (v : LabelPack ☆n),
        ☆(HEq g₀ g.g) ∧ AdaptPack Y g₀ v ∧
        (fun a => ((g.e ∘ e.symm) a : ★ℤ)) = labelValue v := by
  have hw := Filter.eventually_all.mpr fun i => weight_at i g.e
  have h : ∀ᵂ M, ∀ {Y : EstimateFamily ☆n} (d : Gauge H) (w : SeedCategory.Labels n),
      ☆(Y = regauge H d w) →
      ∃ (g₀ : GaugePack Y) (v : LabelPack ☆n),
        ☆(HEq g₀ g.g) ∧ AdaptPack Y g₀ v ∧ LabelEq v g.e := by
    eventually M =>
    intro Y d w hr
    unfold AdaptPack LabelEq
    transfer +merge [hr]
    subst Y
    exact ⟨g.g, g.e, HEq.rfl, g.adapted, HEq.rfl⟩
  refine (hw.and h).mono ?_
  intro M hs _ Y d w e hr he
  obtain ⟨g₀,v,hg,ha,hv⟩ := hs.2 d w hr
  refine ⟨g₀,v,hg,ha,?_⟩
  funext a
  obtain ⟨a,rfl⟩ := e.surjective a
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  exact hs.1 a v (e a) hv (he a)

end SectionConjecture.LogBound.SeedCategory.GenericArcs.Formula
