import SectionConjecture.LogBound.ArchDecay.Gates

/-!
# Common bounds of composite complex gates

Lemma 22.1 (`lem:compile5`, trmean.tex l.57–60) and the Addendum to it, (W5) (l.1202, 1215), at
infinity. The gate of a leaf is a port permutation followed by the evaluated leaf gate (the plan
for Lemma 22.1 on #2100). The operator norm is submultiplicative, so composing two gates adds
their common bounds; permutation matrices have norm at most one, so a permutation before a gate
keeps its common bound. The temperatures are positive, so an eventual bound `exp (a / t)` on the
norms gives `Within` without the `ε` of its definition.

* `Within.of_norm_le`: eventual norm bounds give the common bound.
* `Within.seq`: composition adds the common bounds.
* `perm`: permutations cost nothing.
* `Within.mul_perm`: a permutation before the gate keeps its common bound.
-/

namespace SectionConjecture.LogBound.ArchDecay

open OAI.NumberTheory.Transcendence
open Schanuel.Presentation Schanuel.Circuit
open scoped Matrix.Norms.L2Operator

variable {ι : Type} {W : Env ι} {X : ThermalReg W.thermalScale}

/-- **Eventual norm bounds give the common bound.** If eventually `‖T i‖ ≤ exp (a / t_i)` and
`‖T i⁻¹‖ ≤ exp (a / t_i)`, then `T` has the common bound `a`. -/
theorem Within.of_norm_le {T : X ⇝ X} {a : ℝ}
    (h : ∀ᶠ i in W.U, ‖T.mat i‖ ≤ Real.exp (a / W.t i))
    (h' : ∀ᶠ i in W.U, ‖T.back i‖ ≤ Real.exp (a / W.t i)) : Within T a := by
  have key (ε : ℝ) (hε : 0 < ε) (i : ι) : Real.exp (a / W.t i) ≤ Real.exp ((a + ε) / W.t i) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (W.t_pos i).le)
  exact ⟨fun ε hε => h.mono fun i hi => hi.trans (key ε hε i),
    fun ε hε => h'.mono fun i hi => hi.trans (key ε hε i)⟩

/-- **Composition adds the common bounds.** If `T` and `S` have the common bounds `a` and `b`,
the gate `T ⨟ S` (first `T`, then `S`) has the common bound `a + b`. -/
theorem Within.seq {T S : X ⇝ X} {a b : ℝ} (h : Within T a) (k : Within S b) :
    Within (T ⨟ S) (a + b) := by
  have e (ε : ℝ) (i : ι) : Real.exp ((b + ε / 2) / W.t i) * Real.exp ((a + ε / 2) / W.t i) =
      Real.exp ((a + b + ε) / W.t i) := by
    rw [← Real.exp_add, ← add_div]
    ring_nf
  refine ⟨fun ε hε => ?_, fun ε hε => ?_⟩
  · filter_upwards [h.1 _ (half_pos hε), k.1 _ (half_pos hε)] with i hi ki
    exact (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul ki hi (norm_nonneg _) (Real.exp_pos _).le).trans_eq (e ε i))
  · filter_upwards [h.2 _ (half_pos hε), k.2 _ (half_pos hε)] with i hi ki
    exact (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul hi ki (norm_nonneg _) (Real.exp_pos _).le).trans_eq
        (by rw [mul_comm]; exact e ε i))

/-- **Permutations cost nothing**: a permutation gate has the common bound `0`. -/
theorem perm (f : ∀ i, Equiv.Perm (X i)) : Within (MatrixIso.perm f : X ⇝ X) 0 := by
  refine Within.of_norm_le (.of_forall fun i => ?_) (.of_forall fun i => ?_) <;>
    rw [zero_div, Real.exp_zero] <;> exact Equiv.norm_pmat_le _

/-- **A permutation before a gate keeps its common bound**: the matrices of
`MatrixIso.perm f ⨟ T` are `T i * P_{f i}`. -/
theorem Within.mul_perm {T : X ⇝ X} {a : ℝ} (h : Within T a) (f : ∀ i, Equiv.Perm (X i)) :
    Within (MatrixIso.perm f ⨟ T) a := by
  simpa only [zero_add] using (perm f).seq h

end SectionConjecture.LogBound.ArchDecay
