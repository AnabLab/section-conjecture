import SectionConjecture.LogBound.FlagLimits.Batch
import SectionConjecture.LogBound.FlagLimits.Limit

/-!
# A common sampling of all the flags

Sections 15–17. Representatives can be chosen before the finite
flag. All readings use the same points and weights.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.FlagLimits

noncomputable section

open FlagMetric Ranks Active Active.Stage

variable {A : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Alphabet (A k)]

variable {u v : ℕ → ℕ} {c n : ℕ}
variable {Y : ℕ → Restrictions A}

variable {D : Register.Ensemble A u v c} {U : Ultrafilter (Stage u v c)}

/-- Choose representatives on a common set of stages before making
any request. All probes at a stage use this same choice. -/
structure Sampling (D : Register.Ensemble A u v c) (U : Ultrafilter (Stage u v c)) where
  domain : Set (Stage u v c)
  large : domain ∈ U.toFilter
  points : ∀ q, q ∈ domain → Batch D q

/-- Representatives are only required on the support of the
outer ultrafilter. -/
theorem sampling (h : ∀ᶠ q in U.toFilter, Nonempty (Batch D q)) : Nonempty (Sampling D U) :=
  ⟨⟨{q | Nonempty (Batch D q)}, h, fun _ hq => Classical.choice hq⟩⟩

namespace Sampling

variable (P : Sampling D U)

/-- The profile is the weighted mean of the genuine readings at q.
The charts may be any chosen presentation of the requested cuts. -/
def Records (Y : ℕ → Restrictions A) (n : ℕ) (q : Stage u v c) (z : Profile) : Prop :=
  ∃ hq : q ∈ P.domain, ∃ F : Charts Y n q, z = average D q (P.points q hq) F

/-- For every fixed external flag there is a measured profile on
a large set of the original stages. -/
theorem exists_records (hU : Tendsto Stage.world U.toFilter World.good)
    (down : Antitone Y) (hn : 0 < n) :
    ∃ z : Stage u v c → Profile, ∀ᶠ q in U.toFilter, P.Records Y n q (z q) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h : ∀ᶠ q in U.toFilter, ∃ p, P.Records Y (m+1) q p := by
    filter_upwards [P.large, hU.eventually (cuts Y down m)] with q hq w
    let : World := q.world
    obtain ⟨f, he, h⟩ := w q.i
    let F : Charts Y (m+1) q := ⟨f, he, h⟩
    exact ⟨_, hq, F, rfl⟩
  let z := fun q => if hq : ∃ p, P.Records Y (m+1) q p then hq.choose else (0 : Profile)
  exact ⟨z, h.mono fun q hq => by simpa only [z, dite_eq_left hq] using hq.choose_spec⟩

variable {P} {z : Stage u v c → Profile}

/-- Each requested cut inherits its already specified subgroup
measurement, independently of how the colder labels were chosen. -/
theorem lengths (hz : ∀ᶠ q in U.toFilter, P.Records Y n q (z q)) {j : ℕ} (hj : j < n) :
    (fun q => z q (.len (j+1))) =ᶠ[U.toFilter] Register.reading D (Y j) := by
  filter_upwards [hz] with q hq
  obtain ⟨h, F, e⟩ := hq
  exact e ▸ average_term (P.points q h) F hj

/-- Every admissible family of recorded coordinates obeys the
geometric laws with one time-independent bound. -/
theorem valid (hU : Tendsto Stage.world U.toFilter World.good)
    (hz : ∀ᶠ q in U.toFilter, P.Records Y n q (z q)) (hn : 0 < n)
    {N : ℝ} (hc : ∀ᶠ q in U.toFilter, Register.Fits (M := q.world) u A q.i N)
    {d : ℕ} (hd : n ≤ d) :
    ∀ᶠ q in U.toFilter, Valid n (((d : ℝ)^2 + 1) * N) (z q) := by
  filter_upwards [hz, hc, hU.eventually Rules.event, hU.eventually Discard.event,
    hU.eventually Chord.event] with q hw hb hr hk hg
  let : World := q.world
  let : Rules q.world := hr
  let : Discard q.world := hk
  let : Chord q.world := hg
  obtain ⟨h, F, e⟩ := hw
  rw [e]
  exact average_valid (P.points q h) F hn hb hd

end Sampling

end
end SectionConjecture.LogBound.FlagLimits
