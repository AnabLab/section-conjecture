import SectionConjecture.LogBound.FlagLimits.Cuts
import SectionConjecture.LogBound.FlagLimits.Mean
import SectionConjecture.LogBound.Register.Means

/-!
# One measured family at a fixed stage

Lemma 15.2 (`lem:source`) and Theorem 17.4 (`thm:short`).
Representatives are chosen on the given states. Every flag uses
the weights of the ensemble of those states.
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

section
variable [M : World] [Arith M] [DistanceKit M] {i : ★ ℕ}

/-- A representative in the original arena of the very state on
which all the restriction lengths were taken. -/
structure Point (S : Register.State u A i) where
  a : ★ Arena
  t : Temp
  b : RegisterModel (sLog (Active.value u i)) a t
  X : b.Obj (Register.wire A i)
  x : (Register.wire A i).Register a
  rep : b.Rep x X
  state : (⟨b.toValuedLattice, X⟩ : Register.State u A i) = S

/-- One chain of charts presenting the assigned restriction terms.
Each cut of the chain is tested on every object of the register. -/
structure Frame (Y : ℕ → Restrictions A) (n : ℕ) (i : ★ ℕ) where
  chain : Chain (Register.wire A i)
  count : chain.count = n
  reads : ∀ {ρ : ★ ℝ} {a : ★ Arena} {t : Temp} {b : RegisterModel ρ a t}
    (X : b.Obj (Register.wire A i)) (j : ℕ), j < n →
      chain.term X j = Register.amount X (Y j)

variable {S : Register.State u A i}

/-- The complete measured profile of a representative in this frame. -/
def Point.sample (P : Point S) (F : Frame Y n i) : Profile :=
  F.chain.profile P.X P.x

/-- The restriction of the given state, with no change of its
valued lattice or point. -/
theorem Point.exact (P : Point S) (F : Frame Y n i) {j : ℕ} (hj : j < n) :
    P.sample F (.len (j+1)) = st (Register.amount S.point (Y j)) := by
  change st (F.chain.term P.X j) = _
  rw [F.reads _ _ hj]
  exact congrArg (fun Z : Register.State u A i => st (Register.amount Z.point (Y j))) P.state

/-- Uniformity in the number of levels and the wire size bound. -/
theorem Point.valid [Rules M] [Discard M] [Chord M] (P : Point S) (F : Frame Y n i)
    (hn : 0 < n) {N : ℝ} (hc : Register.Fits u A i N) {d : ℕ} (hd : n ≤ d) :
    Valid n (((d : ℝ)^2 + 1) * N) (P.sample F) := by
  have h := F.chain.cap_of_mass P.b.huge.nonneg hc.1 hc.2 (F.count.le.trans hd)
  have w := h.valid (F.count.symm ▸ hn) P.rep
  rwa [F.count] at w

end

/-- Same family for all tests. The representatives and their number
may vary from stage to stage. -/
abbrev Batch (D : Register.Ensemble A u v c) (q : Stage u v c) :=
  let : World := q.world
  ∀ j : Fin (D.n q), Point (D.points j.val q)

/-- A family of actual chains of successive subgroup coordinates. -/
abbrev Charts (Y : ℕ → Restrictions A) (n : ℕ) (q : Stage u v c) :=
  let : World := q.world
  Frame Y n q.i

variable {D : Register.Ensemble A u v c} {q : Stage u v c}

/-- A single profile averaged with the existing weights. -/
def average (D : Register.Ensemble A u v c) (q : Stage u v c)
    (P : Batch D q) (F : Charts Y n q) : Profile :=
  let : World := q.world
  ∑ j, D.weight q j • (P j).sample F

/-- The length of every term after averaging is exactly the
coordinate used by the common lattice construction. -/
theorem average_term (P : Batch D q) (F : Charts Y n q) {k : ℕ} (hk : k < n) :
    average D q P F (.len (k+1)) = Register.reading D (Y k) q := by
  let : World := q.world
  simp only [average, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Register.reading, Register.mean]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(P j).exact F hk]
  rfl

/-- Uniform control even if the number of states grows. -/
theorem average_valid [Rules q.world] [Discard q.world] [Chord q.world]
    (P : Batch D q) (F : Charts Y n q) (hn : 0 < n)
    {N : ℝ} (hc : Register.Fits (M := q.world) u A q.i N) {d : ℕ} (hd : n ≤ d) :
    Valid n (((d : ℝ)^2 + 1) * N) (average D q P F) := by
  let : World := q.world
  exact Valid.mean (fun j => (P j).sample F) (D.weight q) (D.nonneg q) (D.total q)
    fun j => (P j).valid F hn hc hd

end
end SectionConjecture.LogBound.FlagLimits
