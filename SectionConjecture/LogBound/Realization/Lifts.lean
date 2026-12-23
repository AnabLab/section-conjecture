import SectionConjecture.LogBound.MeasuredFlags.JointReadings

/-!
# Full averages and the good geometric lifts

Theorem 19.1 (`thm:pair5`) and §23.8. Use an index of
both lifts, with its given distribution. The tests at the
receiver see the full averages. Only the geometric realization
of the rank tests can discard the exceptional lifts.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.Realization

noncomputable section

open Active Active.Stage Flags MeasuredFlags

/-- Actual squared measurements at every index before throwing
out any bad ones. The probability law can also repeat the lifts
according to their markings and windows. -/
structure Lifts (h d : ℕ) where
  Γ : ℕ → Type
  [finite : ∀ i, Fintype (Γ i)]
  law : Population Γ
  x : ∀ i, Γ i → MeasuredFlags.Coordinates h d → ℝ
  good : ∀ i, Set (Γ i)

namespace Lifts

variable {h d : ℕ} (D : Lifts h d)
attribute [local instance] Lifts.finite

/-- The actual targets for the two comparisons. -/
def target : ℕ → Targets h d := targets (D.law.mean D.x)

/-- A fixed bound at the given time, and asymptotically full mass
for the simultaneous geometric tests. -/
structure Regular (l : Filter ℕ) : Prop where
  bounded : ∃ C : ℝ, ∀ᶠ i in l, ∀ a j, D.x i a j ∈ Set.Icc 0 C
  vanishes : Tendsto (D.law.loss D.good) l (𝓝 0)

/-- A sample of the required length for the whole reference list. -/
abbrev Sample := ∀ i, WeightedSample (D.Γ i) (Fintype.card (MeasuredFlags.Coordinates h d) + 1)

/-- Include the unused zero-weight slots in the good set. -/
def Good (s : D.Sample) (l : Filter ℕ) : Prop :=
  ∀ᶠ i in l, ∀ j, (s i).index j ∈ D.good i

variable {D} {u v w : ℕ → ℕ} {c t : ℕ} {U : Ultrafilter (Stage u v c)}
variable {p : DigitBlocks.Diagram h d} [∀ k, Alphabet (p.A k)] [∀ k, Alphabet (p.B k)]
variable {a : ℕ → Registers} [∀ k, Alphabet (a k).A] [∀ k, Alphabet (a k).B]

/-- Pick a good sample before fixing the slots on the two lists.
This selection suffices for every subsequent comparison predicate. -/
theorem Regular.choose {l : Filter ℕ} (hr : D.Regular l)
    (hU : Tendsto Stage.world U.toFilter World.good) (sync : indices hU = l)
    (hz : PreservesZero U l) :
    ∃ s : D.Sample, D.Good s l ∧
      ∀ (X : Points p.r w u v c) (Y : Points a w u v c),
        Probes p s X Y U t (slots s D.x) →
        ∃ z : Charts p (paired p.r s X) (paired a s Y) U,
          ∀ (ok : ℕ → Targets h d → ℝ → Prop),
            (∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ok i (D.target i) ε) →
              z.Local t ok := by
  subst l
  obtain ⟨C, hC⟩ := hr.bounded
  have ht := hr.vanishes.mul_const C
  rw [zero_mul] at ht
  refine D.law.joint D.x D.good hU hz ?_ (hr.vanishes.eventually_lt_const zero_lt_one) ht ?_
  · filter_upwards [hC] with i hi a b j
    obtain ⟨ha, ha'⟩ := hi a j
    obtain ⟨hb, hb'⟩ := hi b j
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hb).trans ha', (sub_le_self _ ha).trans hb'⟩
  · intro j
    refine ⟨C, ?_⟩
    filter_upwards [hC] with i hi a _
    rw [abs_of_nonneg (hi a j).1]
    exact (hi a j).2

end Lifts

end
end SectionConjecture.LogBound.Realization
