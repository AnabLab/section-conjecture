import SectionConjecture.LogBound.LeafLinks.FlagSystem
import SectionConjecture.LogBound.LeafLinks.Profiles
import SectionConjecture.LogBound.LeafLinks.Supported

/-!
# A GHZ system on the selected thermal sample

Section 23.8, addendum Supplement 4 and Proof-TemplateProducts §4.
Use the pointwise bounds from one arithmetic bench to supply the
common profile. The flag laws and the cell system then refer to the
same thermal prices at every retained index.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ThermalSamples

noncomputable section

open Filter
open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison PeriodBounds.ExactCosts Arith
open Schanuel Schanuel.ThermalPrice FlagTests

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds

variable {x : ℝ} {u : Ultrafilter ℕ} {τ : ℕ → ℕ}

/-- A previously selected sample already carries the cell system
if both scales coincide and all prices satisfy the bench bounds. -/
theorem Sample.ghz_of_priceBounds {v : ∀ i, Thermal (tick (τ i))}
    (a : Sample x u τ v) {B : ConicProfile qbar} (hs : a.c.pod.b.step = a.c.pod.b.eps)
    (hp : ∀ b, ∃ σ, ExactCosts.PriceBounds B none σ (a.c.pod.p b)) :
    Nonempty (GHZ.System a.c.pod.W) :=
  ⟨LeafLinks.flagSystem a.laws.out hs (LeafLinks.sampled_of_priceBounds hp)⟩

/-- Extend the retained prices and obtain the GHZ system in that
same environment, with the scale equality for the template bridge. -/
theorem exists_ghz_sample {R : Roof qbar Set.univ}
    (L : Lease R none trivial) (hx : 2 ≤ x) (hu : u.toFilter ≤ atTop)
    (ht : StrictMono τ) (v : ∀ i, Thermal (tick (τ i)))
    (h : ∀ᶠ i in u, v i ∈ L.good (tick (τ i)) (tick (τ i)))
    (hv : ∀ i, ∃ σ, ExactCosts.PriceBounds R.bench none σ (v i)) :
    ∃ a : Sample x u τ v, a.c.pod.b.step = a.c.pod.b.eps ∧ Nonempty (GHZ.System a.c.pod.W) := by
  obtain ⟨a, hs, hp⟩ := sample_supported L hx hu ht v h hv
  exact ⟨a, hs, a.ghz_of_priceBounds hs hp⟩

end
end SectionConjecture.LogBound.ThermalSamples
