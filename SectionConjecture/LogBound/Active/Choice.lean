import SectionConjecture.LogBound.Active.Limits
import SectionConjecture.LogBound.Active.Retained

/-!
# Joint grid and exponent choices on the arithmetic scales

Sections 13–14. One sheet family before the engines, then the actual
grids before any exponent choice. The right endpoint used for the
lower bound is independent of all this data.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid Transport Availability
open Filter

namespace SectionConjecture.LogBound.Active

open Scales

noncomputable section

variable {K : ℕ → ℕ} {α : ℝ} {P : ℕ → Prop} (u : Rounded K α P) {c : ℕ}

/-- Choices at the internal scale. The exceptional sets for the two
exponents can include extra countable sets. Only the exponent s controls
the active lengths. -/
def Choices [M : World] [Arith M] [BandRules M] (c : ℕ) (i : ★ ℕ) : Prop :=
  ∃ S : ★ ScaleFamily, ∀ (ι : Type) [Countable ι] (e : ι → ★ Engine),
    (∀ j, engineK (e j) = value u.k i) →
    ∃ m : ∀ j, GridSystem (value u.k i) (engineArena (e j)) c,
      (∀ j, (m j).W = sheet S (e j)) ∧
      ∀ (b : Scales.Band) (A B : Set ℝ), A.Countable → B.Countable →
      ∃ a s : ★ ℝ, Retained u.depth i a ∧ Retained u.depth i s ∧
        st a ∈ Set.Ioo b.lower b.upper ∧ st s ∈ interval b ∧ st a ∉ A ∧ st s ∉ B ∧
        (∃ p q : ★ ℕ, value u.k i ^ s = ☆(p : ℝ) ∧ value u.k i ^ (1 - s) = ☆(q : ℝ)) ∧
        ∀ j, (m j).Generic s ∧ length (m j) s ∈ Set.Icc (floor b) 1 ∧
          ∀ β, st β = st s → (m j).eta β = (m j).eta s

private theorem first (b : Scales.Band) {A : Set ℝ} (h : A.Countable) :
    ∃ a ∈ Set.Ioo b.lower b.upper, a ∉ A ∧ a ∈ Set.Ioo (0 : ℝ) 1 := by
  have hex : ∃ a ∈ Set.Ioo b.lower b.upper, a ∉ A := by
    by_contra! he
    have ha := Cardinal.Real.Ioo_countable_iff.mp
      (h.mono (show Set.Ioo b.lower b.upper ⊆ A from fun _ ha => he _ ha))
    unfold Scales.Band.lower Scales.Band.upper at ha
    linarith only [ha, b.gamma.1]
  obtain ⟨a, ha, hn⟩ := hex
  refine ⟨a, ha, hn, ?_⟩
  simp only [Set.mem_Ioo, Scales.Band.lower, Scales.Band.upper] at ha ⊢
  constructor <;> linarith [b.gamma]

/-- The ordinary index filter of `Stage.limit_iff` is independent of the
choice of engines and of the flag and subgroup tests made downstream. -/
theorem choices {U : Filter (Stage u.k u.depth c)} (hU : Tendsto Stage.world U World.good) :
    ∀ᶠ q in U, Choices (M := q.world) u c q.i := by
  filter_upwards [hU.eventually (approximate u.depth), hU.eventually (integers u)]
    with q approximate' integral
  let : World := q.world
  obtain ⟨S, hs⟩ := q.grid _ q.scale
  refine ⟨S, ?_⟩
  intro ι _ e he
  obtain ⟨m, hm, grid⟩ := hs ι e he
  refine ⟨m, hm, ?_⟩
  intro b A B hA hB
  obtain ⟨s, h, hn, η, hz⟩ := grid b B hB
  obtain ⟨a, ha, hna, hia⟩ := first b hA
  obtain ⟨x, hx, ex⟩ := approximate' q.i q.depth a hia
  obtain ⟨y, hy, ey⟩ := approximate' q.i q.depth s ⟨(bounds h).1, (bounds h).2.1⟩
  refine ⟨x, y, hx, hy, ex.symm ▸ ha, ey.symm ▸ h, ex.symm ▸ hna, ey.symm ▸ hn,
    integral q.i q.depth y hy, ?_⟩
  intro j
  obtain ⟨g, eq⟩ := (hz j).2 y ey
  exact ⟨g, eq.symm ▸ (hz j).1, fun _ e => (eta_eq (m j) g e.symm).symm⟩

end

end SectionConjecture.LogBound.Active
