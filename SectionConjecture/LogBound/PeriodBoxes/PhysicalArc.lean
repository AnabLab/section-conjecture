import SectionConjecture.LogBound.InternalSheets.CommonDepth
import SectionConjecture.LogBound.PeriodBoxes.DivisorMetric

/-!
# The arc endpoint in the same perturbation chart

Lemma 22.4(d), addendum Proposition 42 and trperiod 981–998. For the common
and arc calculations the error comes from the same rational coordinates at
the origin. The lift of the unperturbed arc point is independent of the angles.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodBoxes

open SAV OAI.NumberTheory.Transcendence
open VolumeComparison PeriodBounds Puiseux PriceRows
open Vertical AGp Topology Filter Trace TraceRows
open OAI.Analysis.Harmonic RowLaws SignedSamples InternalSheets
open scoped OAI.Analysis.Harmonic

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {g : ℕ}
  {ι : Type} [Fintype ι] (u : Origin A g) (V : ι → Cut A) (hg : 0 < g)
  (c : Coordinates A (2 * g))

/-- Once the depth is large, every physical row with that depth uses the same
compact arc region and the same inverse of the rational chart. This also covers
all choices of winding, all active embeddings and the entire angular cube. -/
theorem physical_arc :
    let region := ((Cut.divisors u V hg).sections c).region
    ∃ U ∈ 𝓝 (0 : (model A).pt (base F ℂ)), ∀ᶠ K : ℝ in atTop,
      ∀ p ∈ U, ∃ z : Space g, c.point (project region.B z) = p ∧
        ∀ {κ : ℝ} {hk : 2 ≤ κ} {b j n : ℕ} {q : ℝ} {v : Parameters}
          (m : MarkedRows hk b j n q (v.ordinary + v.privateDim))
          (axis : Fin g → m.L) (_ : ∀ i, m.S (axis i) = K) (ζ : m.L → Circle),
          let δ : Space g := fun i => tint m.e m.S ζ (axis i) ^ (m.e (axis i) : ℕ)
          u.coords (u.ξ δ) = δ ∧
          z + region.κ δ ∈ region.C ∧
          c.point (project region.B (z + region.κ δ)) = p + u.ξ δ := by
  let d := Cut.divisors u V hg
  have he (z : Space g) : c.point (project (d.sections c).region.B z) =
      (model A).exp (base F ℂ) (u.lie z) := (c.periods u.lie).choose_spec z
  obtain ⟨U, hU, h⟩ := u.arc ((d.sections c).arc)
  refine ⟨U, hU, ?_⟩
  filter_upwards [h, u.angles] with K hK hu p hp
  obtain ⟨z, hz, hθ⟩ := hK p hp
  refine ⟨z, (he z).trans hz, ?_⟩
  intro κ hk b j n q v m axis hd ζ
  obtain ⟨θ, heq⟩ := exists_powered_angle m ζ axis K hd
  dsimp only
  rw [heq]
  obtain ⟨hc, hpt⟩ := hθ θ
  exact ⟨hu _, hc, (he _).trans hpt⟩

end SectionConjecture.LogBound.PeriodBoxes
