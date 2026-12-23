import OAI.AlgebraicGeometry.ZilberPink.Grid.Cells.Active
import SectionConjecture.LogBound.Scales.Range

/-!
# The lower bound for the active length

Section 14, formula (14.6) (`eq:size`). On a grid of the pinned Zilber–Pink
development the lower bound is uniform over the retained exponents.
Its constant only uses the interval chosen in (12.2).
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid PadCalculus ValuedLattice

namespace SectionConjecture.LogBound.Active

noncomputable section

/-- The margin left by the upper exponent `s₊ = 1 - δ/4` in §14. -/
def floor (b : Scales.Band) : ℝ := b.δ / 4

theorem floor_pos (b : Scales.Band) : 0 < floor b := by
  unfold floor Scales.Band.δ
  linarith only [b.positive]

/-- Interior of the interval in (12.2) (`eq:scales`). -/
def interval (b : Scales.Band) : Set ℝ := Set.Ioo (1 - b.δ) (1 - b.δ / 2)

theorem bounds {b : Scales.Band} {s : ℝ} (hs : s ∈ interval b) :
    0 < s ∧ s < 1 ∧ floor b ≤ 1 - s := by
  have h := hs.1
  have h' := hs.2
  unfold floor
  unfold Scales.Band.δ at *
  constructor
  · linarith only [h, b.small, b.gamma.2]
  constructor <;> linarith only [h', b.positive]

variable [M : World] [Arith M] [BandRules M]
variable {k : ★ ℝ} {a : ★ Arena} {c : ℕ} (m : GridSystem k a c) {β : ★ ℝ}

/-- Standard part of the active fraction in one orientation. -/
def length (β : ★ ℝ) : ℝ := st (m.eta β)

theorem limited (h : m.Generic β) : Limited (m.eta β) := by
  have lo := m.eta_lo h.listen
  rw [trim_of_limited h.limited] at lo
  exact Limited.between (Limited.one.sub (Limited.map_real realEmbed _))
    Limited.one lo (m.eta_hi β)

/-- Passing from the hyperreal grid inequality to the uniform positive
constant in §14. The same constant works for every engine. -/
theorem length_mem {b : Scales.Band} (hs : st β ∈ interval b) (h : m.Generic β) :
    length m β ∈ Set.Icc (floor b) 1 := by
  have lo := m.eta_lo h.listen
  rw [trim_of_limited h.limited] at lo
  have hl := (Limited.one.sub (Limited.map_real realEmbed _)).st_mono (limited m h) lo
  rw [Limited.one.st_sub (Limited.map_real realEmbed _), st_one, st_map_real] at hl
  have hu := (limited m h).st_mono Limited.one (m.eta_hi β)
  rw [st_one] at hu
  exact ⟨(bounds hs).2.2.trans hl, hu⟩

/-- Even before taking standard parts the active length is unchanged
when a lift of the regular exponent is replaced by another one. -/
theorem eta_eq {γ : ★ ℝ} (h : m.Generic β) (e : st β = st γ) :
    m.eta β = m.eta γ := by
  have g : m.hi 1 ∈ m.box 1 Unit := by
    rw [GridSystem.box_unit]
    exact ⟨m.lo_hi 1, le_rfl⟩
  have eq := (h.stable e g).1
  rw [tutti_unit] at eq
  have he := congrArg tally eq
  have le : south 1 ≤ north 1 := by
    exact ⟨by norm_num [south, north], by norm_num [south, north]⟩
  unfold GridSystem.lo GridSystem.hi at he
  rw [h.active_nodes le, (h.congr e).active_nodes le] at he
  norm_num [south, north] at he
  linarith only [he]

end

end SectionConjecture.LogBound.Active
