import SectionConjecture.LogBound.FlagLimits.Run
import SectionConjecture.LogBound.FlagLimits.Squares

/-!
# Weighted readings of prescribed individual representatives

Lemma 15.2 (`lem:source`) and Theorem 19.1 (`thm:pair5`).
Identify both coordinates of a measured chart from one frame
on the representatives already fixed by the sampling.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.FlagLimits

noncomputable section

open Active Active.Stage Ranks

/-- Decode two squared measurements at the end of the average. -/
def fromSquares (f : Part → ℝ) : Reading where
  anchorSq := f .anchor
  rms := Real.sqrt (f .distance)
  nonneg := Real.sqrt_nonneg _

/-- Reading commutes with averaging before decoding. -/
theorem reading_sum {ι : Type*} [Fintype ι] (b t : ℕ) (w : ι → ℝ) (z : ι → Profile) :
    reading b (∑ i, w i • z i) t =
      fromSquares (fun j => ∑ i, w i * square b t (z i) j) := by
  have e : square b t (∑ i, w i • z i) = fun j => ∑ i, w i * square b t (z i) j :=
    funext (square_sum b t w z)
  rw [← e]
  rfl

variable {A : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Alphabet (A k)]
variable {u v : ℕ → ℕ} {c n t : ℕ} {Y : ℕ → Restrictions A}
variable {D : Register.Ensemble A u v c} {U : Ultrafilter (Stage u v c)}

namespace Sampling

/-- At a good stage find one frame that gives the prescribed
measurements on all the representatives in this sampling. -/
def Observes (P : Sampling D U) (Y : ℕ → Restrictions A) (n t : ℕ)
    (x : ∀ q, Fin (D.n q) → Part → ℝ) : Prop :=
  ∀ᶠ q in U.toFilter, let : World := q.world
    ∃ hq : q ∈ P.domain, ∃ F : Charts Y n q, ∀ i,
      square n t ((P.points q hq i).sample F) = x q i

/-- Choose a measured chart for the original restriction sequence.
The new data record the entire profile, including times other than t. -/
theorem Observes.run {P : Sampling D U} {x : ∀ q, Fin (D.n q) → Part → ℝ}
    (h : P.Observes Y n t x) :
    ∃ r : Run P Y n, ∀ᶠ q in U.toFilter,
      r.target t q = fromSquares (fun j => ∑ i, D.weight q i * x q i j) := by
  classical
  let good (q : Stage u v c) (z : Profile) :=
    P.Records Y n q z ∧ reading n z t = fromSquares (fun j => ∑ i, D.weight q i * x q i j)
  have he : ∀ᶠ q in U.toFilter, ∃ z, good q z := by
    filter_upwards [h] with q hh
    let : World := q.world
    obtain ⟨hq, F, hf⟩ := hh
    refine ⟨average D q (P.points q hq) F, ⟨hq, F, rfl⟩, ?_⟩
    unfold average
    rw [reading_sum]
    simp only [hf]
  let z := fun q => if hq : ∃ p, good q p then hq.choose else (0 : Profile)
  have hz : ∀ᶠ q in U.toFilter, good q (z q) :=
    he.mono fun q hq => by simpa only [z, dite_eq_left hq] using hq.choose_spec
  exact ⟨⟨z, hz.mono fun _ a => a.1⟩, hz.mono fun _ a => a.2⟩

end Sampling

end
end SectionConjecture.LogBound.FlagLimits
