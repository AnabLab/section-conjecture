import SectionConjecture.LogBound.Statement
import SectionConjecture.Inputs.AbelianZP

/-!
# Draft Proposition 7.4 (`prop:omit`) over `ℚ̄`

The draft states Proposition 7.4 for an abelian variety `B/ℚ`, a basis `P` of
`B(ℚ)` modulo torsion and the defect `δ_p(B/ℚ)`. The proof takes place over `ℚ̄`
and uses only the following.
* `P` is a tuple of algebraic points.
* At `p` the logarithms of `P` span a space of dimension `r_* = dim B − δ_p`.
* `δ_p > 2e`, that is `r_* + 2e < dim B`.

We state that form here, over `k ≅ ℚ̄`, for an arbitrary tuple `P`. The draft's
replacement of `P` by a multiple lying in `H` happens inside the proof. The
passage from `δ_p(B/ℚ)` to the rank at `p` is a separate step.

The proof (not yet formalized) combines the following pieces.
* (L) at `p` for the singleton `{P}` in `B^s`. This shows the logarithms of `P`
  are generic in `Lie H`.
* Lemma 7.3 inside `H × B` (`lem_zpopen_in`).
* (L) at `ℓ` on `V° ⊂ {P} × U`.
* The count `trdeg_le_of_generic` (`PartI/GenericRank.lean`).
* `HasLog.eq_zero_of_mem_subvariety` (`PartI/TangentIdeal.lean`).
-/

open SAV

namespace SectionConjecture.PartI

open AV

variable {k : Type} [Field k]

/-- The differences of `U` generate `B`: no translate of a proper abelian
subvariety contains the algebraic points of `U`. -/
def DifferencesGenerate (B : AbVar k) (U : Set B.sch.left) : Prop :=
  ∀ (C : Subvariety B) (u : B.Point k),
    (∀ x : B.Point k, image x ∈ U → x - u ∈ C.points) → B.dim ≤ C.dim

/-- (7.lincut) in one origin chart. The logarithm of the local point `Q` lies
in the span, over the field of `Q`, of the logarithms of the algebraic points
`P i`. -/
def LogInSpan {L : Type} [Field L] [Algebra k L] [TopologicalSpace L] {B : AbVar k} {s : ℕ}
    (P : Fin s → B.Point k) (Q : B.Point L) : Prop :=
  ∃ (O : OriginChart B) (z : Fin s → O.R → L) (w : O.R → L),
    (∀ i, O.HasLog (B.map (Algebra.ofId k L) (P i)) (z i)) ∧ O.HasLog Q w ∧
      w ∈ Submodule.span L (Set.range z)

/-- In every origin chart, the logarithms of `P` at `p` exist and span a space
of dimension at most `r` over `PadicAlgCl p`. With `r = dim B − δ_p` this is
(7.rankcut). -/
def LogRankLE (p : ℕ) [Fact p.Prime] [Algebra k (PadicAlgCl p)] {B : AbVar k} {s : ℕ}
    (P : Fin s → B.Point k) (r : ℕ) : Prop :=
  ∀ O : OriginChart B, ∃ z : Fin s → O.R → PadicAlgCl p,
    (∀ i, O.HasLog (B.map (Algebra.ofId k (PadicAlgCl p)) (P i)) (z i)) ∧
      Module.finrank (PadicAlgCl p) (Submodule.span (PadicAlgCl p) (Set.range z)) ≤ r

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

/-- **Proposition 7.4** (`prop:omit`), over `ℚ̄`. Let `U ⊆ B` be closed and
irreducible of dimension `e`, with differences generating `B`, and suppose the
logarithms of `P` at `p` have rank `r` with `r + 2e < dim B`. Then a proper
closed `Z ⊊ U` contains every local point `Q ∈ U`, at every odd prime `ℓ` and
for every embedding, whose logarithm lies in the span of the logarithms of `P`
over the field of `Q`. -/
theorem prop_omit (hL : LogBound) (hZP : Inputs.RelativeAbelianZP) (B : AbVar k) {s : ℕ}
    (P : Fin s → B.Point k) (U : Set B.sch.left) (hU : IsClosed U) (hirr : IsIrreducible U)
    {e : ℕ} (he : topologicalKrullDim U = e) (hgen : DifferencesGenerate B U)
    (p : ℕ) [Fact p.Prime] (hp : Odd p) [Algebra k (PadicAlgCl p)] {r : ℕ}
    (hr : LogRankLE p P r) (hδ : ((r + 2 * e : ℕ) : WithBot ℕ∞) < B.dim) :
    ∃ Z : Set B.sch.left, IsClosed Z ∧ Z ⊆ U ∧ Z ≠ U ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], Odd ℓ → ∀ [Algebra k (PadicAlgCl ℓ)]
        (Q : B.Point (PadicAlgCl ℓ)), image Q ∈ U → LogInSpan P Q → image Q ∈ Z := by
  sorry

end SectionConjecture.PartI
