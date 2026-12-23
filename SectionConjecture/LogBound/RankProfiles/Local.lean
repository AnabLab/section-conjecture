import SectionConjecture.LogBound.RankProfiles.Batch

/-!
# Finite row tests with a common mean

Lemma 17.1. Use the weighted list of jet bounds before taking a
limit. Both coordinate sets, the six means at that stage, and the
product ensemble are fixed across the tests.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.RankProfiles

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open ScalarCopy Register Ranks RankTests

open Active Stage MeasuredFlags Flags ScalarCopy.Labels

variable {u v w : ℕ → ℕ} {c R : ℕ} {U : Ultrafilter (Stage u v c)}
variable {I J : FI} {r : ℕ → Registers}
variable [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B]
variable {p : Labels (fun j => (r (w j)).f) I J} {P : States r w u v c}
variable {h d : ℕ} {H : Ranks.Hodge h d R}
variable {side : Side} {z : Data} {a : Row} {b : Scales.Band}
variable {y : Stage u v c → Data}

/-- The first list at all sufficiently late stages. -/
def First (side : Side) (a : Row) (b : Scales.Band) (H : Ranks.Hodge h d R)
    (U : Ultrafilter (Stage u v c)) (y : Stage u v c → Data)
    (p : Labels (fun j => (r (w j)).f) I J) (P : States r w u v c)
    (X : Restrictions (fun k => (r k).A)) : Prop :=
  ∃ (D : FI) (e : RankTests.Chart p.left D (along w X)), ∀ᶠ q in U.toFilter,
    let : World := q.world
    ∃ (_ : Finite (columns D).E) (s : p.Batch u q.i c) (f : Batch b s (y q)),
      piece P q = s.bundle ∧ ∀ j, e.fullTest s side R j.val (value H a (f.data j))

/-- Apply the first bound to its weighted mean and then pass
to the limit on the original filter. -/
theorem First.result {X : Restrictions (fun k => (r k).A)}
    (h : First side a b H U y p P X) (e : Tendsto y U.toFilter (𝓝 z)) :
    RankTests.Primary side R U p P X (value H a z) := by
  obtain ⟨D, g, hg⟩ := h
  refine ⟨D, g, _, limit H e a, ?_⟩
  filter_upwards [hg] with q hq
  let : World := q.world
  obtain ⟨fd, s, f, hs, hf⟩ := hq
  exact ⟨fd, s, hs, f.apply hf⟩

/-- The second list at all sufficiently late stages. -/
def Second (side : Side) (a : Row) (b : Scales.Band) (H : Ranks.Hodge h d R)
    (U : Ultrafilter (Stage u v c)) (y : Stage u v c → Data)
    (p : Labels (fun j => (r (w j)).f) I J) (P : States r w u v c)
    (Y : Restrictions (fun k => (r k).B)) : Prop :=
  ∃ (D : FI) (e : RankTests.Chart p.right D (along w Y)), ∀ᶠ q in U.toFilter,
    let : World := q.world
    ∃ (_ : Finite (columns D).E) (s : p.Batch u q.i c) (f : Batch b s (y q)),
      piece P q = s.bundle ∧ ∀ j, e.scalarTest s side R j.val (value H a (f.data j))

/-- Apply the second bound to its weighted mean and then pass
to the limit on the original filter. -/
theorem Second.result {Y : Restrictions (fun k => (r k).B)}
    (h : Second side a b H U y p P Y) (e : Tendsto y U.toFilter (𝓝 z)) :
    RankTests.Scalar side R U p P Y (value H a z) := by
  obtain ⟨D, g, hg⟩ := h
  refine ⟨D, g, _, limit H e a, ?_⟩
  filter_upwards [hg] with q hq
  let : World := q.world
  obtain ⟨fd, s, f, hs, hf⟩ := hq
  exact ⟨fd, s, hs, f.apply hf⟩

/-- The same arithmetic lower bound survives averaging and taking
the limit, without restricting the ultrafilter to a single engine. -/
theorem First.interval {X : Restrictions (fun k => (r k).A)}
    (h : First side a b H U y p P X) (e : Tendsto y U.toFilter (𝓝 z)) :
    z .eta ∈ Set.Icc (Active.floor b) 1 := by
  obtain ⟨_, _, hg⟩ := h
  apply isClosed_Icc.mem_of_tendsto (tendsto_pi_nhds.mp e Slot.eta)
  filter_upwards [hg] with q hq
  let : World := q.world
  obtain ⟨_, _, f, _⟩ := hq
  exact f.bound

end
end SectionConjecture.LogBound.RankProfiles
