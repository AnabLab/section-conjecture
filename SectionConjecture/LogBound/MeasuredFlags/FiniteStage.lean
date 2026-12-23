import SectionConjecture.LogBound.MeasuredFlags.Box
import SectionConjecture.LogBound.MeasuredFlags.Geometry

/-!
# Simultaneous finite approximation on the selected indices

Sections 21 and 23. Only fixed rational neighbourhoods of
the actual stage readings need to be checked, and only at a
fixed positive tolerance. Each witness is joint over the
entire list.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.MeasuredFlags

noncomputable section

open Ranks Flags DigitBlocks
open Active Active.Stage

variable {u v w : ℕ → ℕ} {c N h d : ℕ} {U : Ultrafilter (Stage u v c)}
variable {hU : Tendsto Stage.world U.toFilter World.good}
variable {p : Diagram h d} [∀ k, Alphabet (p.A k)] [∀ k, Alphabet (p.B k)]
variable {a : ℕ → Registers} [∀ k, Alphabet (a k).A] [∀ k, Alphabet (a k).B]
variable {P : States p.r w u v c} {Q : States a w u v c}

variable {z : Charts p P Q U} {x : Values P hU} {y : Values Q hU}
variable {t R s : ℕ} {C η₀ δ : ℝ}

namespace Charts

/-- For any rational neighbourhood containing the actual stage
readings, the ordinary existence test succeeds on the selected
internal index. No limit of the charts is an input. -/
def Local (z : Charts p P Q U) (t : ℕ)
    (ok : ℕ → Targets h d → ℝ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ (b : Box h d) (r : ℚ), 0 < r →
    ∀ᶠ q in U.toFilter,
      b.inside (fun ν j => z.raw ν j t q) r →
        Stage.test (M := q.world) {i | ∃ a, b.accepts a r ∧ ok i a ε} q.i

namespace Result

variable {m : Request h d → Test → ℝ} (e : z.Result m C)

/-- Every strict simultaneous test at the limit holds at the
stages of one member of the ultrafilter. -/
theorem inside {b : Box h d} {r : ℚ} (hb : b.inside (e.g t) r) :
    ∀ᶠ q in U.toFilter, b.inside (fun ν j => z.raw ν j t q) r := by
  refine eventually_all.mpr fun ν => eventually_all.mpr fun j => ?_
  exact (((e.anchor t ν j).sub_const _).abs.eventually (gt_mem_nhds (hb ν j).1)).and
    (((e.rms t ν j).sub_const _).abs.eventually (gt_mem_nhds (hb ν j).2))

/-- Project to the genuine integer indices and choose one sequence
of targets and one vanishing allowance. -/
theorem approximate (hU : Tendsto Stage.world U.toFilter World.good)
    {bound : ℕ → ℕ} (hb : Tendsto bound (indices hU) atTop)
    {ok : ℕ → Targets h d → ℝ → Prop} (ho : z.Local t ok) :
    ∃ (f : ℕ → Targets h d) (δ : ℕ → ℝ), Limits (indices hU) f (e.g t) ∧
      Tendsto δ (indices hU) (𝓝 0) ∧ ∀ᶠ i in indices hU, ok i (f i) (δ i) := by
  apply choose_targets hb
  intro ε he
  obtain ⟨b, r, hr, small, hi⟩ := Box.cover (e.g t) he
  have h : {i | ∃ a, b.accepts a r ∧ ok i a ε} ∈ indices hU := by
    rw [mem]
    exact (e.inside hi).mp (ho ε he b r hr)
  filter_upwards [h] with i h'
  obtain ⟨a, ha, hk⟩ := h'
  exact ⟨a, b.near small hi ha, hk⟩

end Result
end Charts

end
end SectionConjecture.LogBound.MeasuredFlags
