import SectionConjecture.LogBound.FlagLimits.Geometry
import SectionConjecture.LogBound.FlagLimits.Sampling

/-!
# Geometric profiles on the given filter

Lemmas 15.2 and 21.1 (`lem:source`, `lem:depth`). Take the
limit of the weighted measurements on the original ultrafilter.
The time and the requested subgroup sequence cause no extraction.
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

/-- Fixed measured charts. The same sequence is used in the
comparison with finite targets and in the geometric passage. -/
structure Run (P : Sampling D U) (Y : ℕ → Restrictions A) (n : ℕ) where
  data : Stage u v c → Profile
  records : ∀ᶠ q in U.toFilter, P.Records Y n q (data q)

/-- Existence for any fixed nonempty flag, before the reading time
is chosen. -/
theorem Sampling.run (P : Sampling D U) (hU : Tendsto Stage.world U.toFilter World.good)
    (down : Antitone Y) (hn : 0 < n) : Nonempty (Run P Y n) := by
  obtain ⟨z, h⟩ := P.exists_records hU down hn
  exact ⟨z, h⟩

namespace Run

variable {P : Sampling D U} (r : Run P Y n)

/-- One profile limit for the prescribed sequence. The total is
computed using the limits on the given subgroup sequences. -/
theorem limit (hU : Tendsto Stage.world U.toFilter World.good) (hn : 0 < n)
    {N : ℝ} (hc : ∀ᶠ q in U.toFilter, Register.Fits (M := q.world) u A q.i N)
    {d : ℕ} (hd : n ≤ d) {m : ℕ → ℝ}
    (hm : ∀ j < n, Tendsto (Register.reading D (Y j)) U.toFilter (𝓝 (m j))) :
    ∃ z : Profile, Tendsto r.data U.toFilter (𝓝 z) ∧
      Valid n (((d : ℝ)^2 + 1) * N) z ∧ amount n z = ∑ j ∈ Finset.range n, m j := by
  obtain ⟨z, hz, hv⟩ := Valid.exists_limit (Sampling.valid hU r.records hn hc hd)
  exact ⟨z, hz, hv, amount_eq hz fun j hj =>
    (hm j hj).congr' (Sampling.lengths r.records hj).symm⟩

/-- Actual squared anchor and root mean square distance at the
ordinary time t, read from the recorded stages. -/
def target (t : ℕ) (q : Stage u v c) := reading n (r.data q) t

/-- Conclusion of Lemma 15.2 at every time, with exactly the same
limiting lengths as in the lattice. Both components converge on U. -/
theorem geometry (hU : Tendsto Stage.world U.toFilter World.good) (hn : 0 < n)
    {N : ℝ} (hc : ∀ᶠ q in U.toFilter, Register.Fits (M := q.world) u A q.i N)
    {d : ℕ} (hd : n ≤ d) {m : ℕ → ℝ}
    (hm : ∀ j < n, Tendsto (Register.reading D (Y j)) U.toFilter (𝓝 (m j))) :
    let C := ((d : ℝ)^2 + 1) * N
    let M := ∑ j ∈ Finset.range n, m j
    0 ≤ M ∧ ∃ g : ℕ → Reading, ∀ t : ℕ,
      (g t).anchorSq ≤ (t : ℝ)^2 * C ∧ Nonempty (Flags.Geometric t C M (g t)) ∧
      Tendsto (fun q => (r.target t q).anchorSq) U.toFilter (𝓝 (g t).anchorSq) ∧
      Tendsto (fun q => (r.target t q).rms) U.toFilter (𝓝 (g t).rms) := by
  obtain ⟨z, hz, hv, he⟩ := r.limit hU hn hc hd hm
  dsimp only
  rw [← he]
  refine ⟨hv.nonneg, reading n z, fun t => ⟨hv.anchor_bound t, ⟨hv.geometric t⟩, ?_⟩⟩
  have hs : Tendsto (fun q => speed n (r.data q)) U.toFilter (𝓝 (speed n z)) :=
    tendsto_finsetSum _ fun j _ => tendsto_pi_nhds.mp hz (.layer j)
  have ht := hs.const_mul ((t : ℝ) ^ 2)
  exact ⟨ht, (ht.sub (tendsto_pi_nhds.mp hz (.signal t))).sqrt⟩

end Run

end
end SectionConjecture.LogBound.FlagLimits
