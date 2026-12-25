import SectionConjecture.LogBound.ScalarGates.RelativeRun
import SectionConjecture.LogBound.FrequencySlots.Taylor

/-!
# The relative ports under a passive factor of the labels

manuscript/pojunction.tex (`prop:scajunction`, `#542`). The labels `Λ` of a run may split as
`R × L`, with the label action acting only on the second factor (`hact`, as for the choices of
the J run: `split : Λ₀ ≃ base × Ambient`). Every relative port of a step on `Λ` is then the
relative port of the same step on `L`, repeated over `R`. This is the block identity
`FrequencySlots.Blocks` for the order `FrequencySlots.Blocks.step e D : Fin D × Λ ≃ R × Fin D × L`
which puts the fresh modes next to the active labels. It is used to compare ordered products
with the relative products `Shared.relRun`.

* `pmat_blocks`, `extra_blocks`, `extra_inv_blocks`: the permutation matrices of the actions,
  and the changes of markings on the enlarged labels.
* `scaleModes_blocks`, `scaleModes_inv_blocks`: the rescalings of the fresh modes
  (`FrequencySlots.Blocks.one.tensor`).
* `Route.basic_blocks`: the step itself, from `FrequencySlots.transport` (Fourier projectors,
  frames, truncated products and the jet translation all keep the passive index), as in
  `ArcGates.basic_extend_apply`.
* `keep_blocks`, `extend_split`: an earlier operator on a fresh mode slot, and the hypothesis
  `hact` for the extended actions and `FrequencySlots.Blocks.step e D`, so that the identity
  propagates along a run.
* `Route.relPort_blocks`: the relative port for arbitrary markings at the two ends
  (`FrequencySlots.Blocks.mul`), and its entrywise form `Route.relPort_apply`;
  `Route.relPort_self_blocks` for the markings of the route itself.

No finiteness of `R` is assumed: `R` embeds in the finite `Λ` unless `L` is empty, in which case
the identity is vacuous.
-/

namespace SectionConjecture.LogBound.TorusCovariance

noncomputable section

open OAI.LinearAlgebra.Matrix (permuteJets)
open OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.Analysis.PermutationMatrix (pmat_apply')
open Polylogarithm FourierFrames Matrix
open ScalarGates (modeScale)
open TorusActions
open Equiv (Perm)
open scoped Kronecker

set_option autoImplicit false

variable {s : Shape} {n : ℕ} [NeZero n] {Λ R L : Type} [Fintype Λ] [DecidableEq Λ]
  [Fintype L] [DecidableEq L] [DecidableEq R]
  {p : GL s.Wire (ZMod n) →* Perm Λ} {q : GL s.Wire (ZMod n) →* Perm L} {e : Λ ≃ R × L}

omit [NeZero n] [Fintype Λ] [DecidableEq Λ] [Fintype L] [DecidableEq L] [DecidableEq R] in
/-- The split form of the hypothesis on the actions used by `FrequencySlots`. -/
theorem symm_of_split (hact : ∀ g x, e (p g x) = ((e x).1, q g (e x).2)) (g : GL s.Wire (ZMod n))
    (j : R) (x : L) : p g (e.symm (j, x)) = e.symm (j, q g x) := by
  rw [Equiv.eq_symm_apply, hact, Equiv.apply_symm_apply]

omit [NeZero n] [DecidableEq Λ] [Fintype L] [DecidableEq L] in
/-- A block identity on `Fin D × Λ` may assume `R` finite. -/
theorem blocks_step_of_fintype {D : ℕ} {b : Matrix (Fin D × Λ) (Fin D × Λ) ℂ}
    {a : Matrix (Fin D × L) (Fin D × L) ℂ}
    (h : Fintype R → FrequencySlots.Blocks (FrequencySlots.Blocks.step e D) b a) :
    FrequencySlots.Blocks (FrequencySlots.Blocks.step e D) b a := by
  rcases isEmpty_or_nonempty L with hL | hL
  · intro _ _ x
    exact (hL.false x.2).elim
  · obtain ⟨l⟩ := hL
    exact h (Fintype.ofInjective (fun r => e.symm (r, l)) fun r r' hr => by
      simpa using congrArg (fun x => (e x).1) hr)

omit [NeZero n] [Fintype Λ] [Fintype L] in
/-- The permutation matrices of the two actions. -/
theorem pmat_blocks (hact : ∀ g x, e (p g x) = ((e x).1, q g (e x).2))
    (g : GL s.Wire (ZMod n)) :
    FrequencySlots.Blocks e ((p g).pmat ℂ) ((q g).pmat ℂ) := by
  intro i j x y
  simp only [pmat_apply', symm_of_split hact, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
    ite_and]

/-- The changes of markings on the enlarged labels. -/
theorem extra_blocks (hact : ∀ g x, e (p g x) = ((e x).1, q g (e x).2)) (D : ℕ)
    {y : s.Q → ℂˣ} (a b : Endpoint n y) :
    FrequencySlots.Blocks (FrequencySlots.Blocks.step e D) (extra p D a b).val
      (extra q D a b).val :=
  (pmat_blocks hact _).tensor (1 : Matrix (Fin D) (Fin D) ℂ)

/-- The inverse changes of markings on the enlarged labels. -/
theorem extra_inv_blocks (hact : ∀ g x, e (p g x) = ((e x).1, q g (e x).2)) (D : ℕ)
    {y : s.Q → ℂˣ} (a b : Endpoint n y) :
    FrequencySlots.Blocks (FrequencySlots.Blocks.step e D) ((extra p D a b)⁻¹).val
      ((extra q D a b)⁻¹).val := by
  rw [extra, extra, ← map_inv (permuteJets D) (p _), ← map_inv p,
    ← map_inv (permuteJets D) (q _), ← map_inv q]
  exact (pmat_blocks hact _).tensor (1 : Matrix (Fin D) (Fin D) ℂ)

omit [NeZero n] in
/-- The rescalings of the fresh modes. -/
theorem scaleModes_blocks (D : ℕ) (c : ℂˣ) :
    FrequencySlots.Blocks (FrequencySlots.Blocks.step e D) (scaleModes (m := Λ) D c).val
      (scaleModes (m := L) D c).val :=
  FrequencySlots.Blocks.one.tensor _

omit [NeZero n] in
/-- The inverse rescalings of the fresh modes. -/
theorem scaleModes_inv_blocks (D : ℕ) (c : ℂˣ) :
    FrequencySlots.Blocks (FrequencySlots.Blocks.step e D) ((scaleModes (m := Λ) D c)⁻¹).val
      ((scaleModes (m := L) D c)⁻¹).val :=
  FrequencySlots.Blocks.one.tensor _

omit [NeZero n] in
/-- An earlier operator kept on a fresh mode slot. -/
theorem keep_blocks {g : GL Λ ℂ} {g' : GL L ℂ} (h : FrequencySlots.Blocks e g.val g'.val)
    (D : ℕ) :
    FrequencySlots.Blocks (FrequencySlots.Blocks.step e D) (keep D g).val (keep D g').val :=
  h.tensor (1 : Matrix (Fin D) (Fin D) ℂ)

omit [NeZero n] [Fintype Λ] [DecidableEq Λ] [Fintype L] [DecidableEq L] [DecidableEq R] in
/-- **The split survives a fresh mode slot**: the extended actions satisfy the same hypothesis
for `FrequencySlots.Blocks.step e D`, so the block identity propagates along a run. -/
theorem extend_split (hact : ∀ g x, e (p g x) = ((e x).1, q g (e x).2)) (D : ℕ)
    (g : GL s.Wire (ZMod n)) (x : Fin D × Λ) :
    FrequencySlots.Blocks.step e D (extend p D g x) =
      ((FrequencySlots.Blocks.step e D x).1,
        extend q D g (FrequencySlots.Blocks.step e D x).2) := by
  obtain ⟨d, l⟩ := x
  change ((e (p g l)).1, d, (e (p g l)).2) = ((e l).1, d, q g (e l).2)
  rw [hact]

namespace Route

variable (v : AbsoluteValue ℂ ℝ) (cd : s.Code) (D : ℕ) {i : s.Q} {y z : s.Q → ℂˣ}
  (A : Route n i y z)

/-- **The step under a passive factor** is the step on the active labels, repeated. -/
theorem basic_blocks (hact : ∀ g x, e (p g x) = ((e x).1, q g (e x).2)) :
    FrequencySlots.Blocks (FrequencySlots.Blocks.step e D) (basic p v cd D A).val
      (basic q v cd D A).val := by
  refine blocks_step_of_fintype fun _ => ?_
  unfold basic Vertex.leg
  exact FrequencySlots.transport (fun g j x => symm_of_split hact g j x) D
    (IsPrimitiveRoot.coe_units_iff.mpr A.left.primitive) _ _

/-- **The relative port under a passive factor**, for arbitrary markings at the two ends, is
the relative port on the active labels, repeated. -/
theorem relPort_blocks (hact : ∀ g x, e (p g x) = ((e x).1, q g (e x).2)) (a : Endpoint n y)
    (b : Endpoint n z) :
    FrequencySlots.Blocks (FrequencySlots.Blocks.step e D) (relPort p v cd D A a b).val
      (relPort q v cd D A a b).val := by
  refine blocks_step_of_fintype fun _ => ?_
  simp only [relPort, port, Units.val_mul]
  exact ((scaleModes_blocks D _).mul (((extra_blocks hact D _ _).mul
    (basic_blocks v cd D A hact)).mul (extra_inv_blocks hact D _ _))).mul
    (scaleModes_inv_blocks D _)

/-- The relative port with the markings of the route itself under a passive factor. -/
theorem relPort_self_blocks (hact : ∀ g x, e (p g x) = ((e x).1, q g (e x).2)) :
    FrequencySlots.Blocks (FrequencySlots.Blocks.step e D)
      (relPort p v cd D A A.left A.right).val (relPort q v cd D A A.left A.right).val :=
  relPort_blocks v cd D A hact A.left A.right

/-- **The relative port under a passive factor**, entrywise: it keeps the passive index and is
the relative port on the active labels. -/
theorem relPort_apply (hact : ∀ g x, e (p g x) = ((e x).1, q g (e x).2)) (a : Endpoint n y)
    (b : Endpoint n z) (d d' : Fin D) (r r' : R) (l l' : L) :
    (relPort p v cd D A a b : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) (d', e.symm (r', l'))
        (d, e.symm (r, l)) =
      if r' = r then (relPort q v cd D A a b : Matrix (Fin D × L) (Fin D × L) ℂ) (d', l') (d, l)
      else 0 :=
  relPort_blocks v cd D A hact a b r' r (d', l') (d, l)

end Route

end

end SectionConjecture.LogBound.TorusCovariance
