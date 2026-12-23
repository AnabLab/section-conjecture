import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Existence
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Compactness
import OAI.AlgebraicGeometry.ZilberPink.Transport.ThermalConstruction
import SectionConjecture.LogBound.Active.Construction
import SectionConjecture.LogBound.Active.Restrictions

/-!
# Existence on prescribed scales

Sections 13–14. Put the grids on a common scale drawn from the chosen
sequence. The pinned compactness theorem supplies a model satisfying
the necessary band rules.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid Transport Availability
open Filter

namespace SectionConjecture.LogBound.Active

noncomputable section

/-- Internal reading of a standard sequence of natural numbers. -/
def value [M : World] (u : ℕ → ℕ) (i : ★ ℕ) : ★ ℝ := ☆(u i : ℝ)

/-- One common index, arbitrarily large on both the scale and the
depth sequence. -/
theorem stages {u v : ℕ → ℕ} (hu : StrictMono u) (hv : StrictMono v) :
    ∀ᵂ M, ∃ i : ★ ℕ, Huge (value id i) ∧ Huge (value u i) ∧ Huge (value v i) := by
  eventually M =>
  obtain ⟨x, hx⟩ := exists_huge (M := M)
  have h : ∃ i : ★ ℕ, x ≤ value id i ∧ x ≤ value u i ∧ x ≤ value v i := by
    unfold value
    transfer +merge
    obtain ⟨i, hi⟩ := exists_nat_gt x
    exact ⟨i, hi.le, hi.le.trans (by exact_mod_cast hu.id_le i),
      hi.le.trans (by exact_mod_cast hv.id_le i)⟩
  obtain ⟨i, h₀, h₁, h₂⟩ := h
  exact ⟨i, fun n => (hx n).trans_le h₀, fun n => (hx n).trans_le h₁, fun n => (hx n).trans_le h₂⟩

theorem engines : ∀ᵂ M, ∀ k : ★ ℝ, Huge k → ∃ e : ★ Engine, engineK e = k := by
  eventually M =>
  intro k hk
  have h : 2 ≤ k := by simpa using (hk 2).le
  unfold engineK
  transfer +merge [h]
  obtain ⟨s⟩ := ThermalData.nonempty h
  exact ⟨s.engine, rfl⟩

/-- The arithmetic index and the grid theorem in a single model.
One can choose the engines later, with a nonempty choice at this scale. -/
structure Stage (u v : ℕ → ℕ) (c : ℕ) where
  world : World
  [arith : Arith world]
  [rules : BandRules world]
  i : ★ ℕ
  large : Huge (value id i)
  scale : Huge (value u i)
  depth : Huge (value v i)
  fuel : ∃ e : ★ Engine, engineK e = value u i
  grid : Equipped c

attribute [instance] Stage.arith Stage.rules

/-- Choose an absolute stability threshold. For each pair of increasing
sequences the models with a stage cover an eventual set. In particular
one can require any further finite list of transfer laws. -/
theorem cover :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {u v : ℕ → ℕ}, StrictMono u → StrictMono v →
      ∀ᶠ M in World.good, M ∈ Set.range (Stage.world (u := u) (v := v) (c := c)) := by
  obtain ⟨c, hc, h⟩ := grids
  refine ⟨c, hc, ?_⟩
  intro u v hu hv
  filter_upwards [Arith.event, BandRules.event, h, stages hu hv, engines] with M ar br g f e
  let : Arith M := ar
  let : BandRules M := br
  obtain ⟨i, hi, hu', hv'⟩ := f
  exact ⟨⟨M, i, hi, hu', hv', e _ hu', g⟩, rfl⟩

/-- Work above the nontrivial filter of good worlds. This keeps
the same stage when testing any fixed restriction of the register. -/
theorem ultrafilter :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {u v : ℕ → ℕ}, StrictMono u → StrictMono v →
      ∃ U : Ultrafilter (Stage u v c), Tendsto Stage.world U.toFilter World.good := by
  obtain ⟨c, hc, h⟩ := cover
  refine ⟨c, hc, ?_⟩
  intro u v hu hv
  have ne : (comap (Stage.world (u := u) (v := v) (c := c)) World.good).NeBot :=
    comap_neBot_iff_frequently.mpr (h hu hv).frequently
  exact ⟨Ultrafilter.of (comap Stage.world World.good), tendsto_iff_comap.mpr (Ultrafilter.of_le _)⟩

end

end SectionConjecture.LogBound.Active
