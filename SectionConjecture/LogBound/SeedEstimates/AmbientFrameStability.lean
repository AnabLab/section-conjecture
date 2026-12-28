import SectionConjecture.LogBound.SeedEstimates.DisplacedLeaf

/-!
# From ambient column errors to both flag comparisons

Trrank 179–198. Only the inverse of the ideal frame is priced.
The perturbed columns are automatically independent. The argument
applies before any central restriction or quotient.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport
open FlagInterpolation hiding ht Maps

section Generic

variable {V K I : Type} [Field V] [LinearOrder V] [IsStrictOrderedRing V]
    [Field K] [Readout V K] [DecidableEq I] [Fintype I]
    {p q : V → Prop} [AddCut p] [Alcove q] [MulTo p q p]

/-- A change of columns with small error in the original basis.
The displaced matrix does not need an invertibility hypothesis. -/
theorem ambient_push_near (drop : BoundLE p (Mist q))
    {A : Matrix I I K} {g : GL I K}
    (diff : MaxEntry p (A - g.val)) (inv : MaxEntry q g⁻¹.val) (F : ModuleFlag K I) :
    IsUnit A ∧ NearFlags p (push A F) (push g.val F) := by
  have err : MaxEntry p (A * g⁻¹.val - 1) := by
    simpa only [Matrix.sub_mul, g.mul_inv] using diff.mul inv
  obtain ⟨u, hu⟩ := (err.relax drop).mist_unit
  have e : u.val * g.val = A := by
    rw [hu, Matrix.mul_assoc, g.inv_mul, Matrix.mul_one]
  refine ⟨⟨u * g, e⟩, NearFlags.symm ⟨u, Pert.of_mist ?_ drop, ?_⟩⟩
  · rwa [hu]
  · rw [← push_mul, e]

end Generic

variable [M : World] [Arith M] [BandRules M]
    {k β : ★ℝ} {a : ★Arena} {c : ℕ} {I : Type} [Fintype I] [DecidableEq I]

/-- Both precision premises of the shifted page, from the two ambient
changes of columns at the centre. The same estimate applies at each of
the two returns. -/
theorem ambient_flags (o : OrientationData k β a c)
    {A B : Matrix I I (★ℂ)} {g h : GL I (★ℂ)}
    (active : MaxEntry (sharp k (c + 3)) (A - g.val))
    (dormant : MaxEntry (sharp k (c + 3)) (B - h.val))
    (ga : MaxEntry (Subpower (sExp k)) g⁻¹.val)
    (ha : MaxEntry (Subpower (sExp k)) h⁻¹.val)
    (F G : ModuleFlag (★ℂ) I) :
    IsUnit A ∧ IsUnit B ∧
      NearFlags (sharp k (c + 3)) (push A F) (push g.val F) ∧
      ∃ ε : ℝ, 0 < ε ∧ NearFlags (vague k β ε) (push B G) (push h.val G) := by
  have : Giant (sExp k) := ⟨o.huge_k.exp⟩
  have drop : BoundLE (sharp k (c + 3)) (Mist (Subpower (sExp k))) :=
    BoundLE.drop o.huge_k.exp (neg_neg_of_pos (by positivity))
  obtain ⟨ua, fa⟩ := ambient_push_near drop active ga F
  obtain ⟨ub, fb⟩ := ambient_push_near drop dormant ha G
  exact ⟨ua, ub, fa, 1, one_pos, fb.relax (active_le_circle o)⟩

/-- The loss in the exponent may be any quantity at most half the
chosen depth. In particular, it can include both jet and frame costs. -/
theorem sharp_of_ambient_error {C loss : ★ℝ}
    (hk : 0 ≤ k) (depth : 2 * ((c + 3 : ℕ) : ★ℝ) ≤ C)
    (hl : loss ≤ C * k / 2) {A : Matrix I I (★ℂ)}
    (err : ∀ i j, cnorm (A i j) ≤ sExp (-(C * k) + loss)) :
    MaxEntry (sharp k (c + 3)) A := by
  intro i j
  change sharp k (c + 3) (cnorm (A i j))
  exact (Displaced.sharp_cusp hk depth).of_le
    ((err i j).trans (RealAPI.exp_le_exp.mpr (by linarith)))

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
