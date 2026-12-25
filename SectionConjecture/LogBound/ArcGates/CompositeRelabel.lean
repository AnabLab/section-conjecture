import SectionConjecture.LogBound.ArcGates.CompositeEval

/-!
# The evaluated composite of the two final arc steps under a relabelling

trchoice §23.1 item 3 (`#542`, R5). `exists_actual_arcPairUnit` writes the evaluated composite
`arcPairUnit` of the two final arc steps, for a label action `pc` on `Λ`, as the actual terminal
unit `TerminalFrames.Correction.actual T₁ T₂` with `T₁`, `T₂` aligned with `Route.basic` for `pc`.
Here the labels are moved along an equivalence `e : Λ ≃ Λ'` intertwining `pc` with an action
`pc'` on `Λ'`. The same composite, reordered along `((λ, j), ℓ) ↦ (e λ, ℓ, j)`, is the actual
terminal unit on `Λ'`, with `T₁`, `T₂` aligned with `Route.basic` for `pc'`. The data of the two
steps (`ArcStepAligned`) do not depend on the action. For instance `e` may be a split of the
labels of a run followed by a numbering of its passive factor
(`Ordered.passiveSplit.trans (ρ.prodCongr (Equiv.refl _))`), without splitting point states.

* `basic_reindex`: `Route.basic` is equivariant, from the block calculation
  `FrequencySlots.transport` with a trivial passive factor.
* `reindexUnit` and the compatibilities `reindex_modeScale`, `keep_reindexUnit`,
  `slots_reindex`, `unit_reindexUnit`: moving the labels of units, of the jet rescaling, of
  `keep`, and of the tapped order `TerminalFrames.slots`.
* `exists_actual_arcPairUnit_reindex`: the evaluated composite and its inverse, reordered along
  `(pairOrder Λ D E).trans (e.prodCongr (Equiv.refl _))`, are `Correction.actual T₁ T₂` on `Λ'`
  and its inverse, with `T₁ · (diag((x_i)^k) ⊗ 1) = Route.basic pc'` along `A` and
  `T₂ = Route.basic (extend pc' D)` along `B`: the hypotheses `hT₁`, `hT₂` of
  `Correction.collected_actual` and `Cloud.compare_actual` for `pc'`.
-/

namespace SectionConjecture.LogBound.ArcGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames
open ScalarGates
open TorusActions TorusCovariance
open Equiv (Perm)
open scoped Kronecker

set_option autoImplicit false

/-! ### Moving the labels -/

section Relabel

variable {Λ Λ' : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Λ'] [DecidableEq Λ']

/-- A unit with its rows and columns moved along `f`. -/
def reindexUnit {m m' : Type} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
    (f : m ≃ m') : GL m ℂ →* GL m' ℂ :=
  Units.map (Matrix.reindexAlgEquiv ℂ ℂ f).toRingEquiv.toMonoidHom

theorem reindexUnit_val {m m' : Type} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
    (f : m ≃ m') (T : GL m ℂ) :
    (reindexUnit f T : Matrix m' m' ℂ) = Matrix.reindex f f (T : Matrix m m ℂ) :=
  rfl

omit [Fintype Λ] [Fintype Λ'] in
/-- The jet rescaling does not see the labels. -/
theorem reindex_modeScale (e : Λ ≃ Λ') (D : ℕ) (a : ℂ) :
    Matrix.reindex ((Equiv.refl (Fin D)).prodCongr e) ((Equiv.refl (Fin D)).prodCongr e)
        (modeScale D a ⊗ₖ (1 : Matrix Λ Λ ℂ)) = modeScale D a ⊗ₖ (1 : Matrix Λ' Λ' ℂ) := by
  ext ⟨d, l⟩ ⟨d', l'⟩
  simp [Matrix.reindex_apply, Matrix.one_apply]

/-- `keep` commutes with moving the labels. -/
theorem keep_reindexUnit (e : Λ ≃ Λ') (D E : ℕ) (T : GL (Fin D × Λ) ℂ) :
    keep E (reindexUnit ((Equiv.refl (Fin D)).prodCongr e) T) =
      reindexUnit ((Equiv.refl (Fin E)).prodCongr ((Equiv.refl (Fin D)).prodCongr e))
        (keep E T) := by
  apply Units.ext
  change (1 : Matrix (Fin E) (Fin E) ℂ) ⊗ₖ Matrix.reindex _ _ T.val =
    Matrix.reindex _ _ ((1 : Matrix (Fin E) (Fin E) ℂ) ⊗ₖ T.val)
  ext ⟨a, d, l⟩ ⟨a', d', l'⟩
  simp [Matrix.reindex_apply]

omit [Fintype Λ] [DecidableEq Λ] [Fintype Λ'] [DecidableEq Λ'] in
/-- The tapped order commutes with moving the labels. -/
theorem slots_reindex (e : Λ ≃ Λ') (D E : ℕ)
    (X : Matrix (Fin E × Fin D × Λ) (Fin E × Fin D × Λ) ℂ) :
    Matrix.reindex (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _))
        (TerminalFrames.slots D E X) =
      TerminalFrames.slots D E (Matrix.reindex
        ((Equiv.refl (Fin E)).prodCongr ((Equiv.refl (Fin D)).prodCongr e))
        ((Equiv.refl (Fin E)).prodCongr ((Equiv.refl (Fin D)).prodCongr e)) X) := by
  ext ⟨l, a, d⟩ ⟨l', a', d'⟩
  simp [TerminalFrames.slots, Matrix.reindex_apply]

/-- The terminal unit of a unit with moved labels. -/
theorem unit_reindexUnit (e : Λ ≃ Λ') (D E : ℕ) (U : GL (Fin E × Fin D × Λ) ℂ) :
    (TerminalFrames.unit (reindexUnit
        ((Equiv.refl (Fin E)).prodCongr ((Equiv.refl (Fin D)).prodCongr e)) U)).val =
        Matrix.reindex (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _))
          (TerminalFrames.unit U).val ∧
      (TerminalFrames.unit (reindexUnit
        ((Equiv.refl (Fin E)).prodCongr ((Equiv.refl (Fin D)).prodCongr e)) U)).inv =
        Matrix.reindex (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _))
          (TerminalFrames.unit U).inv := by
  refine ⟨?_, ?_⟩
  · change TerminalFrames.slots D E (reindexUnit _ U).val =
      Matrix.reindex _ _ (TerminalFrames.slots D E U.val)
    rw [slots_reindex, reindexUnit_val]
  · change TerminalFrames.slots D E ((reindexUnit _ U)⁻¹ : GL _ ℂ).val =
      Matrix.reindex _ _ (TerminalFrames.slots D E (U⁻¹ : GL _ ℂ).val)
    rw [slots_reindex, ← map_inv, reindexUnit_val]

end Relabel

/-! ### Equivariance of the step -/

section Basic

variable {S : Polylogarithm.Shape} {n : ℕ} [NeZero n] {Λ Λ' : Type} [Fintype Λ] [DecidableEq Λ]
  [Fintype Λ'] [DecidableEq Λ'] {p : Matrix.GeneralLinearGroup S.Wire (ZMod n) →* Perm Λ}
  {p' : Matrix.GeneralLinearGroup S.Wire (ZMod n) →* Perm Λ'} {e : Λ ≃ Λ'}

/-- **`Route.basic` is equivariant**: for `e : Λ ≃ Λ'` intertwining the actions, the step on
`Λ'` is the step on `Λ` with its labels moved along `e` (`FrequencySlots.transport` with a
trivial passive factor). -/
theorem basic_reindex (he : ∀ g l, e (p g l) = p' g (e l)) (ν : AbsoluteValue ℂ ℝ)
    (c : S.Code) (D : ℕ) {i : S.Q} {y y' : S.Q → ℂˣ} (A : Route n i y y') :
    Matrix.reindex ((Equiv.refl (Fin D)).prodCongr e) ((Equiv.refl (Fin D)).prodCongr e)
        (Route.basic p ν c D A : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) =
      (Route.basic p' ν c D A : Matrix (Fin D × Λ') (Fin D × Λ') ℂ) := by
  set e' : Λ ≃ Unit × Λ' := e.trans (Equiv.uniqueProd Λ' Unit).symm with he'
  have h : ∀ g j l, p g (e'.symm (j, l)) = e'.symm (j, p' g l) := fun g j l => by
    simp only [he', Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.uniqueProd_apply]
    exact e.injective (by rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  have hb : FrequencySlots.Blocks (FrequencySlots.Blocks.step e' D)
      (Route.basic p ν c D A).val (Route.basic p' ν c D A).val := by
    unfold Route.basic Vertex.leg
    exact FrequencySlots.transport h D (IsPrimitiveRoot.coe_units_iff.mpr A.left.primitive) _ _
  ext ⟨d, l⟩ ⟨d', l'⟩
  have := hb () () (d, l) (d', l')
  simpa [he', FrequencySlots.Blocks.step, Matrix.reindex_apply] using this

omit [NeZero n] [Fintype Λ] [DecidableEq Λ] [Fintype Λ'] [DecidableEq Λ'] in
/-- The extended actions are intertwined by `e` on the enlarged labels. -/
theorem extend_reindex (he : ∀ g l, e (p g l) = p' g (e l)) (D : ℕ) (g) (l : Fin D × Λ) :
    (Equiv.refl (Fin D)).prodCongr e (extend p D g l) =
      extend p' D g ((Equiv.refl (Fin D)).prodCongr e l) := by
  obtain ⟨d, l⟩ := l
  change (d, e (p g l)) = (d, p' g (e l))
  rw [he]

end Basic

/-! ### The composite on the relabelled registers -/

section Pair

variable {L K : Type} [Fintype L] [Field K] [CharZero K] {W : Type} [NormedField W]
  [CompleteSpace W] {σ : K →+* W} {z : L → W} (ι : W →+* ℂ)
  {S : Polylogarithm.Shape} {n : ℕ} [NeZero n] {Λ Λ' : Type} [Fintype Λ] [DecidableEq Λ]
  [Fintype Λ'] [DecidableEq Λ'] (pc : Matrix.GeneralLinearGroup S.Wire (ZMod n) →* Perm Λ)
  (pc' : Matrix.GeneralLinearGroup S.Wire (ZMod n) →* Perm Λ') (ν : AbsoluteValue ℂ ℝ)
  {c c' : S.Code} {i : S.Q} {x y : S.Q → ℂˣ} (D E : ℕ) {A : Route n i x y} {B : Route n i y y}
  {ζ : K} (hζ : IsPrimitiveRoot ζ n) {mon₁ : S.active c i → Puiseux L K}
  {deg₁ : S.active c i → ℕ} {mon₂ : S.active c' i → Puiseux L K} {deg₂ : S.active c' i → ℕ}
  {p m q : ArcCentre L K}

/-- **The evaluated composite of the two final arc steps on relabelled registers.** For
`e : Λ ≃ Λ'` intertwining `pc` with `pc'`, the value of `arcPairUnit` for `pc` and of its
inverse, reordered along `((λ, j), ℓ) ↦ (e λ, ℓ, j)`, are `Correction.actual T₁ T₂` on `Λ'` and
its inverse, where `T₁` agrees with `Route.basic pc'` along `A` up to `diag((x_i)^k)` at the start
and `T₂` is `Route.basic (extend pc' D)` along `B`. The steps are aligned as in
`exists_actual_arcPairUnit`; `ArcStepAligned` does not involve the action. -/
theorem exists_actual_arcPairUnit_reindex (e : Λ ≃ Λ') (he : ∀ g l, e (pc g l) = pc' g (e l))
    (h₁ : ArcStepAligned (σ := σ) (z := z) ι ν c A ζ mon₁ deg₁ p m)
    (h₂ : ArcStepAligned (σ := σ) (z := z) ι ν c' B ζ mon₂ deg₂ m q)
    (hv : Radicals.Tame n ν) (hx : Small ν c i x) (hy : Small ν c i y) (hy' : Small ν c' i y)
    (hy1 : (y i : ℂ) = 1) :
    ∃ (T₁ : Matrix.GeneralLinearGroup (Fin D × Λ') ℂ)
      (T₂ : Matrix.GeneralLinearGroup (Fin E × Fin D × Λ') ℂ),
      (T₁ : Matrix (Fin D × Λ') (Fin D × Λ') ℂ) *
          (modeScale D (x i : ℂ) ⊗ₖ (1 : Matrix Λ' Λ' ℂ)) =
          (Route.basic pc' ν c D A : Matrix (Fin D × Λ') (Fin D × Λ') ℂ) ∧
        (T₂ : Matrix (Fin E × Fin D × Λ') (Fin E × Fin D × Λ') ℂ) =
          (Route.basic (extend pc' D) ν c' E B :
            Matrix (Fin E × Fin D × Λ') (Fin E × Fin D × Λ') ℂ) ∧
        ((evalM σ z (arcPairUnit D E hζ (sheetAction_add pc c i) (sheetAction_add pc c' i)
            (translationAction_add pc i) mon₁ deg₁ mon₂ deg₂ p m q :
              Matrix ((Λ × Fin D) × Fin E) ((Λ × Fin D) × Fin E) (Puiseux L K))).map ι).reindex
            ((pairOrder Λ D E).trans (e.prodCongr (Equiv.refl _)))
            ((pairOrder Λ D E).trans (e.prodCongr (Equiv.refl _))) =
          (TerminalFrames.Correction.actual T₁ T₂).val ∧
        ((evalM σ z (↑(arcPairUnit D E hζ (sheetAction_add pc c i) (sheetAction_add pc c' i)
            (translationAction_add pc i) mon₁ deg₁ mon₂ deg₂ p m q)⁻¹ :
              Matrix ((Λ × Fin D) × Fin E) ((Λ × Fin D) × Fin E) (Puiseux L K))).map ι).reindex
            ((pairOrder Λ D E).trans (e.prodCongr (Equiv.refl _)))
            ((pairOrder Λ D E).trans (e.prodCongr (Equiv.refl _))) =
          (TerminalFrames.Correction.actual T₁ T₂).inv := by
  obtain ⟨T₁, T₂, hT₁, hT₂, hval, hinv⟩ :=
    exists_actual_arcPairUnit ι pc ν D E hζ h₁ h₂ hv hx hy hy' hy1
  set f₁ : Fin D × Λ ≃ Fin D × Λ' := (Equiv.refl (Fin D)).prodCongr e with hf₁
  set f₂ : Fin E × Fin D × Λ ≃ Fin E × Fin D × Λ' := (Equiv.refl (Fin E)).prodCongr f₁ with hf₂
  have hU : reindexUnit f₂ T₂ * keep E (reindexUnit f₁ T₁) = reindexUnit f₂ (T₂ * keep E T₁) := by
    rw [keep_reindexUnit, map_mul]
  have hre : ∀ M : Matrix ((Λ × Fin D) × Fin E) ((Λ × Fin D) × Fin E) ℂ,
      M.reindex ((pairOrder Λ D E).trans (e.prodCongr (Equiv.refl _)))
          ((pairOrder Λ D E).trans (e.prodCongr (Equiv.refl _))) =
        (M.reindex (pairOrder Λ D E) (pairOrder Λ D E)).reindex (e.prodCongr (Equiv.refl _))
          (e.prodCongr (Equiv.refl _)) := fun M => rfl
  obtain ⟨hv₁, hv₂⟩ := unit_reindexUnit e D E (T₂ * keep E T₁)
  refine ⟨reindexUnit f₁ T₁, reindexUnit f₂ T₂, ?_, ?_, ?_, ?_⟩
  · rw [reindexUnit_val, ← reindex_modeScale e D (x i : ℂ), Matrix.reindex_apply,
      Matrix.reindex_apply, Matrix.submatrix_mul_equiv, ← Matrix.reindex_apply, hT₁,
      basic_reindex he]
  · rw [reindexUnit_val, hT₂]
    exact basic_reindex (extend_reindex he D) ν c' E B
  · rw [hre, hval]
    change _ = (TerminalFrames.unit (reindexUnit f₂ T₂ * keep E (reindexUnit f₁ T₁))).val
    rw [hU, hv₁]
    rfl
  · rw [hre, hinv]
    change _ = (TerminalFrames.unit (reindexUnit f₂ T₂ * keep E (reindexUnit f₁ T₁))).inv
    rw [hU, hv₂]
    rfl

end Pair

end

end SectionConjecture.LogBound.ArcGates
