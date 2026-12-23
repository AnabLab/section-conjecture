import SectionConjecture.LogBound.Shear.Product

/-!
# Taking the weighted reading after a shear

Lemma 17.3 (`lem:inclusion`). The same inclusion of untested
states works for every pair of subgroups. Take standard parts
before averaging over a possibly varying number of terms.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.Shear

noncomputable section

open Ranks
open Register (wire sub inc amount)

variable {A B : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]

variable [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)]
variable {u v : ℕ → ℕ} {c : ℕ}
open Active Active.Stage

namespace Product

variable (P : Product A B u v c)
variable {U : Filter (Stage u v c)} (hU : Tendsto Stage.world U World.good)

include hU

/-- All unsheared restrictions are allowed. -/
theorem compatible_zero : ∀ᶠ q in U, P.Compatible 0 q := by
  filter_upwards [hU.eventually (twice_zero A B)] with q hz
  let : World := q.world
  intro j
  rw [hz q.i]
  exact arr_zero _ _

variable {f : ∀ j, B j →+ A j} {C D : ℝ}

/-- The length reading at each stage separates with no error
and with the original weights on both factors. -/
theorem reading_add (hf : ∀ᶠ q in U, P.Compatible f q)
    (ha : ∀ᶠ q in U, Register.Fits (M := q.world) u (twice A) q.i C)
    (hb : ∀ᶠ q in U, Register.Fits (M := q.world) u (twice B) q.i D)
    (S : Restrictions A) (T : Restrictions B) :
    ∀ᶠ q in U, Register.reading P.both (Register.paired (test f S T)) q =
      Register.reading P.left (Register.paired S) q +
        Register.reading P.right (Register.paired T) q := by
  filter_upwards [hf, hU.eventually (bij f S T), hU.eventually (commutes f S T),
    Register.Single.limited hU ha (Register.paired S),
    Register.Single.limited hU hb (Register.paired T)] with q compat hi hs l r
  let : World := q.world
  unfold Register.reading Register.mean both left right
  erw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_add]
  apply congrArg (P.weight q j * ·)
  have he : amount (P.points j.val q).combined.point (Register.paired (test f S T)) =
      amount (P.points j.val q).X (Register.paired S) +
        amount (P.points j.val q).Y (Register.paired T) :=
    paired (compat j) (inc (Register.paired S) q.i) (inc (Register.paired T) q.i)
      (group A B q.i) (inc _ q.i) (inside f S T q.i) (hi q.i) (hs q.i)
  exact (congrArg st he).trans
    ((l (P.left.points j.val)).1.st_add (r (P.right.points j.val)).1)

/-- Separation of the length limits for each fixed reference. -/
theorem limit_add (hf : ∀ᶠ q in U, P.Compatible f q)
    (ha : ∀ᶠ q in U, Register.Fits (M := q.world) u (twice A) q.i C)
    (hb : ∀ᶠ q in U, Register.Fits (M := q.world) u (twice B) q.i D)
    {S : Restrictions A} {T : Restrictions B} {a b : ℝ}
    (hs : Tendsto (Register.reading P.left (Register.paired S)) U (𝓝 a))
    (ht : Tendsto (Register.reading P.right (Register.paired T)) U (𝓝 b)) :
    Tendsto (Register.reading P.both (Register.paired (test f S T))) U (𝓝 (a + b)) :=
  (hs.add ht).congr' <| (P.reading_add hU hf ha hb S T).mono fun _ h => h.symm

end Product

end
end SectionConjecture.LogBound.Shear
