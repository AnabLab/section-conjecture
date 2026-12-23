import SectionConjecture.LogBound.SpecializedProjection.Lifted
import SectionConjecture.LogBound.SmallDivision.Variation
import SectionConjecture.LogBound.SmallDivision.Patch

/-!
# Entering one disk at every representative

Proposition 12.1 (`prop:two`). Work with the projected chart in the
completion. The neighborhood may impose simultaneous conditions on
any further functions used later, including nonvanishing pivots.
-/

open Topology
open SAV IntermediateField Filter
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

namespace SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages

open AV Marking AffinePackets Fibres

noncomputable section

attribute [local instance] completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}

open Projection.Geometry

open SmallDivision AV.Local

/-- Exponent of the original distance estimate (11.1). -/
def accuracy (r : Stages f C₁) (i : ℕ) := (r.round.k i : ℝ) ^ (1 + r.window.γ / 8)

theorem accuracy_grows (r : Stages f C₁) : Tendsto r.accuracy atTop atTop := by
  have h := r.window.gamma.1
  exact (tendsto_rpow_atTop (by positivity : 0 < 1 + r.window.γ / 8)).comp
    (tendsto_natCast_atTop_atTop.comp r.round.increasing.tendsto_atTop)

/-- A common condition imposed before observing which algebraic
sample or which branches the approximation theorem selects. -/
structure Admissible (r : Stages f C₁) (D : s.Ring c) (B : Disk l.T ℂ_[p])
    (W : Set (D.S → ℂ_[p])) (i : ℕ) : Prop where
  inside : ∀ g : D.S →ₐ[k] ℂ_[p], D.gap g ≤ Real.exp (-r.accuracy i) →
    (g : D.S → ℂ_[p]) ∈ W
  small : ∀ g : D.S →ₐ[k] ℂ_[p], D.gap g ≤ Real.exp (-r.accuracy i) →
    Near B.s (l.T.atZero ℂ_[p]) (g.comp D.projected) B.r
  precise : ∀ g : D.S →ₐ[k] ℂ_[p], D.gap g ≤ Real.exp (-r.accuracy i) →
    Near B.s (D.localPoint.comp D.projected) (g.comp D.projected)
      (Real.exp (-r.accuracy i / 2))

theorem admissible (r : Stages f C₁) (D : s.Ring c) (B : Disk l.T ℂ_[p])
    (hB : Near B.s (l.T.atZero ℂ_[p]) (D.localPoint.comp D.projected) B.r)
    {W : Set (D.S → ℂ_[p])} (hW : W ∈ 𝓝 (D.localPoint : D.S → ℂ_[p])) :
    ∀ᶠ i in atTop, r.Admissible D B W i := by
  classical
  let t (i : ℕ) := Real.exp (-r.accuracy i)
  have ht : Tendsto t atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp r.accuracy_grows)
  let pull (z : D.S → ℂ_[p]) := z ∘ D.projected
  have hp : Continuous pull := continuous_pi fun a => continuous_apply _
  let y : B.Point := ⟨_, hB⟩
  have hb : pull ⁻¹' B.coordinates ∈ 𝓝 (D.localPoint : D.S → ℂ_[p]) :=
    (hp.tendsto _).eventually (B.coordinates_point y)
  filter_upwards [D.inside hW ht, D.inside hb ht,
    D.precise (B.s.image D.projected) r.accuracy_grows] with i hi hs he
  refine ⟨hi, hs, ?_⟩
  intro g hg a ha
  exact he g hg _ (Finset.mem_image_of_mem _ ha)


end
end SectionConjecture.LogBound.Counterexample.Coordinates.Prepared.Stages
