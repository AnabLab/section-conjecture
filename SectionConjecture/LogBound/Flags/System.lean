import SectionConjecture.LogBound.Flags.Selection
import SectionConjecture.LogBound.Flags.Size
import SectionConjecture.LogBound.Ranks.Effects
import SectionConjecture.LogBound.Ranks.Hodge
import SectionConjecture.LogBound.Ranks.Pair

/-!
# Assembly from the geometric and arithmetic calculations

In Theorem 19.1 (`thm:pair5`) the geometry and the comparisons at
the two places must refer to the same family. We expose their common
targets and filter here, before choosing any receiving law.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Flags

open Test

noncomputable section

/-- Complex data in §§12–17 and 21. The first register can vary
with the scale. Its subgroup sequences form one lattice for all
requests and digit widths. The upper estimates use the common
frames. The induced-flag estimates may use containing spaces. -/
structure ComplexData (h d R t : ℕ) (η₀ C : ℝ) (l : Filter ℕ) where
  A : ℕ → Type
  [abelian : ∀ k, AddCommGroup (A k)]
  [finite : ∀ k, Finite (A k)]
  a : Readings h d (Ranks.Restrictions A)
  common : Ranks.CommonData l a
  b : Ranks.Hodge h d R
  η : ℝ
  interval : η₀ ≤ η ∧ η ≤ 1
  upper : Ranks.Upper a b.costs η
  induced : Ranks.Induced a b.costs η
  g : Request h d → Test → Reading
  fixed : ∀ ν μ j, j ≠ H → j ≠ V → g ν j = g μ j
  positive : ∀ ν j, 0 ≤ a.lengths ν j
  speed : ∀ ν j, (g ν j).anchorSq ≤ (t : ℝ) ^ 2 * C
  geometric : ∀ ν j, Geometric t C (a.lengths ν j) (g ν j)

attribute [instance] ComplexData.abelian ComplexData.finite

/-- Arithmetic and geometric calculations with one sequence of
targets. The errors here are after the cloud limit at each k.
They can depend on the prescribed time and tolerance. -/
structure System (h d R t : ℕ) (η₀ C δ : ℝ) where
  l : Filter ℕ
  [nonempty : l.NeBot]
  large : l ≤ atTop
  data : ComplexData h d R t η₀ C l
  targets : ℕ → Targets h d
  limits : Limits l targets data.g
  error : ℕ → ℝ
  vanishes : Tendsto error l (𝓝 0)
  selection : ∀ᶠ k in l, Nonempty (Selection (targets k) (δ / 100 + error k))

attribute [instance] System.nonempty

variable {h d R t : ℕ} {η₀ C δ : ℝ} {l : Filter ℕ}

/-- The geometric half of the construction, using a distance bound
independent of the tolerance. -/
def ComplexData.geometry (s : ComplexData h d R t η₀ C l) (hl : l ≤ atTop) (hη : 0 < η₀) :
    Geometry h d R t η₀ C (radius t C) where
  α := Ranks.Restrictions s.A
  a := s.a
  costs := s.b.costs
  η := s.η
  interval := s.interval
  common := s.common.common hl
  upper := s.upper
  lower := s.induced.lower (hη.le.trans s.interval.1)
  g := s.g
  fixed := s.fixed
  dist ν j := (s.geometric ν j).radius_le (s.positive ν j) (s.speed ν j)
  geometric := s.geometric

/-- Theorem 19.1 (`thm:pair5`) implies the comparisons in (17.3)
at the requested tolerance. All bounds are obtained on one filter. -/
theorem System.transfer (s : System h d R t η₀ C δ) (hη : 0 < η₀) (hδ : 0 < δ) :
    ∀ ν, Nonempty (Transfer (s.data.geometry s.large hη) ν δ) := by
  apply Geometry.transfer _ s.limits hδ s.vanishes
  have he : ∀ᶠ k in s.l, -(δ / 100) < s.error k :=
    s.vanishes.eventually_const_lt (by linarith)
  filter_upwards [s.selection, he] with k hk hk'
  exact hk.some.fits (by linarith)

/-- Order of the quantifiers in §§17 and 23. The height cap precedes
the reading time, and the RMS radius precedes every tolerance. -/
theorem construction_of_systems (hη : 0 < η₀) (hc : 0 ≤ C)
    (hs : ∀ t : ℕ, 1 ≤ t → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      Nonempty (System h d R t η₀ C δ)) : Construction h d R η₀ := by
  refine ⟨C, hc, fun t ht => ⟨radius t C, Real.sqrt_nonneg _, fun δ hδ hδ' => ?_⟩⟩
  obtain ⟨s⟩ := hs t ht δ hδ hδ'
  exact ⟨s.data.geometry s.large hη, s.transfer hη hδ⟩

end
end SectionConjecture.LogBound.Flags
