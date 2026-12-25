import SectionConjecture.LogBound.ScalarGates.RelativeBlocks
import SectionConjecture.LogBound.FrequencySlots.Still

/-!
# The relative products under a passive factor of the labels

manuscript/pojunction.tex (`prop:scajunction`, `#542`). `RelativeBlocks.lean` shows that each
relative port on labels `Λ ≃ R × L`, with the action moving only `L`, is the relative port on
`L` repeated over `R`. Here this is carried along an ordered list of steps
(`TorusCovariance.Ordered`), for both relative products `Ordered.relProducts`.

* `Ordered.passiveSplit`: the split of the labels of the run, `e₀ = e` and
  `eₙ₊₁ = FrequencySlots.Blocks.step eₙ D`. The passive factor `R` stays in front, and the fresh
  modes of every step go to the active side: they are not repeated over `R`.
* `Ordered.passiveSplit_act`: the actions of the run respect the split (`extend_split`).
* `Ordered.relCommon_blocks`, `Ordered.relArc_blocks`: both relative products on `Λ` are those on
  `L`, repeated over `R` (`Route.relPort_blocks`, `keep_blocks`, `FrequencySlots.Blocks.mul`).
* `Ordered.relCommon_reindex`, `Ordered.relArc_reindex`: the same after reindexing by
  `passiveSplit.trans (Equiv.prodComm _ _)`, as `active ⊗ₖ 1_R`, the orientation of
  `EndpointFlags.Cloud.relSquare`.
* `Ordered.relCommon_reindex_fin`, `Ordered.relArc_reindex_fin`: for `ρ : R ≃ Fin d`, after
  reindexing by `passiveSplit.trans (ρ.prodCongr (Equiv.refl _))`, `keep d` of the active
  products. By `FrequencySlots.relCommon_extend` and `FrequencySlots.relArc_extend` (the relative
  port of the stationary step `still` is the identity), these are the relative products of the
  active list extended by the frequency register, `FrequencySlots.extend c i d q h`
  (`Ordered.relCommon_reindex_extend`, `Ordered.relArc_reindex_extend`).

No finiteness of `R` is assumed.
-/

/-! ### Repeated operators in the orders of the registers -/

namespace SectionConjecture.LogBound.FrequencySlots.Blocks

open Matrix
open scoped Kronecker

variable {L M R R' : Type} [DecidableEq R] [DecidableEq R'] {A : Type*} [Semiring A]
  {e : M ≃ R × L} {b : Matrix M M A} {a : Matrix L L A}

/-- **A repeated operator in the order `L × R`**, active labels first: the active operator
tensored with the identity of the passive factor. -/
theorem reindex_prodComm (h : Blocks e b a) :
    Matrix.reindex (e.trans (Equiv.prodComm R L)) (e.trans (Equiv.prodComm R L)) b =
      a ⊗ₖ (1 : Matrix R R A) := by
  ext ⟨x, r⟩ ⟨y, r'⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [h, Matrix.kronecker_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- **A repeated operator with the passive factor numbered by `ρ : R ≃ R'`**, in the order
`R' × L`: the identity of the passive factor tensored with the active operator. -/
theorem reindex_prodCongr (h : Blocks e b a) (ρ : R ≃ R') :
    Matrix.reindex (e.trans (ρ.prodCongr (Equiv.refl L)))
        (e.trans (ρ.prodCongr (Equiv.refl L))) b =
      (1 : Matrix R' R' A) ⊗ₖ a := by
  ext ⟨r, x⟩ ⟨r', y⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_trans_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map, Equiv.refl_symm, Equiv.refl_apply]
  rw [h, Matrix.kronecker_apply, Matrix.one_apply]
  simp only [ρ.symm.injective.eq_iff]
  split_ifs <;> simp

end SectionConjecture.LogBound.FrequencySlots.Blocks

/-! ### The frequency register on the relative products -/

namespace SectionConjecture.LogBound.FrequencySlots

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm TorusActions TorusCovariance

attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

variable {S : Shape} {N : ℕ} [NeZero N] {L : Type} [Fintype L] [DecidableEq L]
  (p : GL S.Wire (ZMod N) →* Equiv.Perm L) {v : AbsoluteValue ℂ ℝ} (c : S.Code) (i : S.Q)
  (D : ℕ) {o x : Vertex S N}

/-- The relative common product with the frequency register is `keep` of the product without
it: the relative port of the stationary step is the identity. -/
theorem relCommon_extend (q : Ordered v o x) (h : Small v c i x.y) :
    Ordered.relCommon p (extend c i D q h) = keep D (Ordered.relCommon p q) := by
  change (still i x.first).relPort (q.products p).act v c D x.first x.first *
    keep D (Ordered.relCommon p q) = _
  rw [Route.relPort, trivial_port, mul_one, mul_inv_cancel, one_mul]

/-- The relative arc product with the frequency register is `keep` of the product without it. -/
theorem relArc_extend (q : Ordered v o x) (h : Small v c i x.y) :
    Ordered.relArc p (extend c i D q h) = keep D (Ordered.relArc p q) := by
  change (still i x.second).relPort (q.products p).act v c D x.second x.second *
    keep D (Ordered.relArc p q) = _
  rw [Route.relPort, trivial_port, mul_one, mul_inv_cancel, one_mul]

end

end SectionConjecture.LogBound.FrequencySlots

/-! ### The relative products along a run -/

namespace SectionConjecture.LogBound.TorusCovariance

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel
open Polylogarithm Matrix
open TorusActions
open Equiv (Perm)
open scoped Kronecker

set_option autoImplicit false

attribute [local instance] Run.fin Run.dec

namespace Ordered

variable {s : Shape} {n : ℕ} [NeZero n] {Λ R L : Type} [Fintype Λ] [DecidableEq Λ]
  [Fintype L] [DecidableEq L] [DecidableEq R]
  (p : GL s.Wire (ZMod n) →* Perm Λ) (p' : GL s.Wire (ZMod n) →* Perm L)
  {v : AbsoluteValue ℂ ℝ} {o : Vertex s n}

/-- **The split of the labels of a run**: the passive factor `R` stays in front, and every step
puts its fresh modes on the active side (`FrequencySlots.Blocks.step`). -/
def passiveSplit (e : Λ ≃ R × L) : {x : Vertex s n} → (q : Ordered v o x) →
    (products p q).labels ≃ R × (products p' q).labels
  | _, .start => e
  | _, .add q _ _ D _ _ _ _ => FrequencySlots.Blocks.step (passiveSplit e q) D

variable {p p'} {e : Λ ≃ R × L} (hact : ∀ g x, e (p g x) = ((e x).1, p' g (e x).2))
include hact

omit [DecidableEq R] in
/-- **The actions of the run respect the split.** -/
theorem passiveSplit_act {x : Vertex s n} (q : Ordered v o x) :
    ∀ (g : GL s.Wire (ZMod n)) (y : (products p q).labels),
      passiveSplit p p' e q ((products p q).act g y) =
        ((passiveSplit p p' e q y).1, (products p' q).act g (passiveSplit p p' e q y).2) := by
  induction q with
  | start => exact hact
  | add q i c D A B hx hz ih => exact extend_split ih D

/-- **The relative common product under a passive factor** is the relative common product on
the active labels, repeated. -/
theorem relCommon_blocks {x : Vertex s n} (q : Ordered v o x) :
    FrequencySlots.Blocks (passiveSplit p p' e q) (relCommon p q).val (relCommon p' q).val := by
  induction q with
  | start => exact FrequencySlots.Blocks.one
  | add q i c D A B hx hz ih =>
    refine blocks_step_of_fintype fun _ => ?_
    exact (Route.relPort_blocks v c D A (passiveSplit_act hact q) _ _).mul (keep_blocks ih D)

/-- **The relative arc product under a passive factor** is the relative arc product on the
active labels, repeated. -/
theorem relArc_blocks {x : Vertex s n} (q : Ordered v o x) :
    FrequencySlots.Blocks (passiveSplit p p' e q) (relArc p q).val (relArc p' q).val := by
  induction q with
  | start => exact FrequencySlots.Blocks.one
  | add q i c D A B hx hz ih =>
    refine blocks_step_of_fintype fun _ => ?_
    exact (Route.relPort_blocks v c D B (passiveSplit_act hact q) _ _).mul (keep_blocks ih D)

/-- The relative common product in the order `active × R`: the active product tensored with
the identity of the passive factor. -/
theorem relCommon_reindex {x : Vertex s n} (q : Ordered v o x) :
    Matrix.reindex ((passiveSplit p p' e q).trans (Equiv.prodComm _ _))
        ((passiveSplit p p' e q).trans (Equiv.prodComm _ _)) (relCommon p q).val =
      (relCommon p' q).val ⊗ₖ (1 : Matrix R R ℂ) :=
  (relCommon_blocks hact q).reindex_prodComm

/-- The relative arc product in the order `active × R`: the active product tensored with the
identity of the passive factor. -/
theorem relArc_reindex {x : Vertex s n} (q : Ordered v o x) :
    Matrix.reindex ((passiveSplit p p' e q).trans (Equiv.prodComm _ _))
        ((passiveSplit p p' e q).trans (Equiv.prodComm _ _)) (relArc p q).val =
      (relArc p' q).val ⊗ₖ (1 : Matrix R R ℂ) :=
  (relArc_blocks hact q).reindex_prodComm

/-- The relative common product with the passive factor numbered by `ρ : R ≃ Fin d`: `keep d`
of the active product. -/
theorem relCommon_reindex_fin {x : Vertex s n} (q : Ordered v o x) {d : ℕ} (ρ : R ≃ Fin d) :
    Matrix.reindex ((passiveSplit p p' e q).trans (ρ.prodCongr (Equiv.refl _)))
        ((passiveSplit p p' e q).trans (ρ.prodCongr (Equiv.refl _))) (relCommon p q).val =
      (keep d (relCommon p' q)).val :=
  (relCommon_blocks hact q).reindex_prodCongr ρ

/-- The relative arc product with the passive factor numbered by `ρ : R ≃ Fin d`: `keep d` of
the active product. -/
theorem relArc_reindex_fin {x : Vertex s n} (q : Ordered v o x) {d : ℕ} (ρ : R ≃ Fin d) :
    Matrix.reindex ((passiveSplit p p' e q).trans (ρ.prodCongr (Equiv.refl _)))
        ((passiveSplit p p' e q).trans (ρ.prodCongr (Equiv.refl _))) (relArc p q).val =
      (keep d (relArc p' q)).val :=
  (relArc_blocks hact q).reindex_prodCongr ρ

/-- **The relative common product under a passive factor `R ≃ Fin d`** is the relative common
product of the active list extended by the frequency register (`FrequencySlots.extend`). -/
theorem relCommon_reindex_extend {x : Vertex s n} (q : Ordered v o x) {d : ℕ} (ρ : R ≃ Fin d)
    (c : s.Code) (i : s.Q) (h : Small v c i x.y) :
    Matrix.reindex ((passiveSplit p p' e q).trans (ρ.prodCongr (Equiv.refl _)))
        ((passiveSplit p p' e q).trans (ρ.prodCongr (Equiv.refl _))) (relCommon p q).val =
      (relCommon p' (FrequencySlots.extend c i d q h)).val := by
  rw [FrequencySlots.relCommon_extend]
  exact relCommon_reindex_fin hact q ρ

/-- **The relative arc product under a passive factor `R ≃ Fin d`** is the relative arc product
of the active list extended by the frequency register (`FrequencySlots.extend`). -/
theorem relArc_reindex_extend {x : Vertex s n} (q : Ordered v o x) {d : ℕ} (ρ : R ≃ Fin d)
    (c : s.Code) (i : s.Q) (h : Small v c i x.y) :
    Matrix.reindex ((passiveSplit p p' e q).trans (ρ.prodCongr (Equiv.refl _)))
        ((passiveSplit p p' e q).trans (ρ.prodCongr (Equiv.refl _))) (relArc p q).val =
      (relArc p' (FrequencySlots.extend c i d q h)).val := by
  rw [FrequencySlots.relArc_extend]
  exact relArc_reindex_fin hact q ρ

end Ordered

end

end SectionConjecture.LogBound.TorusCovariance
