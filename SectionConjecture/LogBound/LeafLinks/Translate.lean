import SectionConjecture.LogBound.LeafLinks.Prism
import SectionConjecture.LogBound.LeafGates.Reading

/-!
# Reading a moving unit in the variables of the bank

Trchoice 25–28 and trwindow 209–221. The bank stores a full array over
one number field. Its variables may include more than the two arguments
of the sample. The comparison is made at the specified embedding and
at the restriction of the bank's own port.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux Groups
open FullRows

variable {I J F K : Type} [Field F] [Field K] {X Y A B : Type}
    [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

section Pump

variable (n : ℕ) [NeZero n] (r : X ≃ Y) (js jc : I)
    (rel : Fin n × (X × A) ≃ B) (φ : F →+* qbar) (g : Air I F Y)

/-- Passing to algebraic coefficients gives precisely the one-branch
leaf gate, with the shear still to be installed by the bank. -/
theorem upU_paddedPump (ι : K →+* qbar) :
    upU φ (paddedPump n r js jc rel g) =
      leafGate js jc n 1 ι IsPrimitiveRoot.one ((singleOrder n A r).symm.trans rel) 1
        (upU φ g) := by
  rw [paddedPump, upU_glReindex, upU_glTens, map_one,
    ← FourierPump.pumpU_upU js jc 1 n 1 φ IsPrimitiveRoot.one, leafGate,
    map_one (glPerm (Puiseux I qbar)), one_mul]
  apply Units.ext
  simp only [glReindex_val, glTens_val, FourierPump.pumpU_val, map_one]

private theorem rename_pump (ψ : I ↪ J) :
    renameGate ψ (FourierPump.pumpU js jc 1 n 1 IsPrimitiveRoot.one g) =
      FourierPump.pumpU (ψ js) (ψ jc) 1 n 1 IsPrimitiveRoot.one (renameGate ψ g) := by
  apply Units.ext
  simp only [renameGate_val, FourierPump.pumpU_val]
  refine FourierPump.viaCoeff fun i => ?_
  by_cases hi : i ∈ Set.range (Puiseux.pad ψ)
  · obtain ⟨a, rfl⟩ := hi
    simp only [coeffM_rename, FourierPump.coeffM_pump, Puiseux.pad_apply]
  · rw [coeffM_rename_off _ _ hi, FourierPump.coeffM_pump, coeffM_rename_off _ _ hi]
    simp

/-- Renaming before rotating the samples gives the identical array when
both distinguished variables are transported to their assigned slots. -/
theorem rename_paddedPump (ψ : I ↪ J) :
    renameGate ψ (paddedPump n r js jc rel g) =
      paddedPump n r (ψ js) (ψ jc) rel (renameGate ψ g) := by
  rw [paddedPump, paddedPump, ← rename_pump n js jc g ψ]
  ext i j
  simp [glReindex_val, glTens_val, Matrix.reindex_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, apply_ite]

/-- The unit in the full alphabet can be formed directly as a leaf gate
over the renamed raw family. -/
theorem loaded_paddedPump (ψ : I ↪ J) (ι : K →+* qbar) :
    renameGate ψ (upU φ (paddedPump n r js jc rel g)) =
      leafGate (ψ js) (ψ jc) n 1 ι IsPrimitiveRoot.one ((singleOrder n A r).symm.trans rel) 1
        (renameGate ψ (upU φ g)) := by
  rw [renameGate_upU, rename_paddedPump, upU_paddedPump n r _ _ rel φ _ ι, renameGate_upU]

variable [Fintype I] [Fintype J] [NumberField K] {ι : K →+* qbar}
    {d : I → ℕ+} {e : J → ℕ+} {s : GrowthBudget K d}

/-- A budget over the bank's field for the unpadded unit suffices for
the whole array. The unused variables get zero slopes. -/
theorem stored_paddedPump (ψ : I ↪ J) (he : e ∘ ψ = d)
    (h : Stored ι s (upU φ g)) :
    Stored ι (s.rename ψ e) (renameGate ψ (upU φ (paddedPump n r js jc rel g))) := by
  rw [loaded_paddedPump n r js jc rel φ g ψ ι]
  exact stored_leafGate (ψ js) (ψ jc) n 1 ι IsPrimitiveRoot.one (h.rename ψ he) _ _

end Pump

section Read

variable [Fintype I] [Fintype J] (φ : F →+* qbar) (ι : K →+* qbar)
    (ψ : I ↪ J) (σ : qbar →+* ℂ) {p : Port J K .arch} {q : Port I F .arch}
    (hp : p.σ = σ.comp ι) (hq : q = ⟨σ.comp φ, p.z ∘ ψ⟩)
    {g : Air I F B} {u : Air J K B}

include hp hq in
private theorem translated_eval (hu : upU ι u = renameGate ψ (upU φ g)) :
    p.evalM u.val = q.evalM g.val := by
  subst q
  change Puiseux.evalM p.σ p.z u.val = Puiseux.evalM (σ.comp φ) (p.z ∘ ψ) g.val
  rw [hp, ← evalM_up ι σ, ← upU_val, hu, renameGate_val, evalM_rename, upU_val, evalM_up]

include hp hq in
/-- The bank and the source can use different coefficient fields.
Both matrix readings at the restricted port survive descent. -/
theorem translated_reads (hu : upU ι u = renameGate ψ (upU φ g))
    (ha : q.Absolute g.val ∧ q.Absolute g.inv) :
    LeafGates.Reads p u (q.evalM g.val) (q.evalM g.inv) := by
  have hi : upU ι u⁻¹ = renameGate ψ (upU φ g⁻¹) := by rw [map_inv, hu, map_inv, map_inv]
  have hab : AbsoluteGate σ (p.z ∘ ψ) (upU φ g) := by
    subst q
    exact ⟨(absoluteM_up φ σ _ g.val).mpr ha.1, (absoluteM_up φ σ _ g.inv).mpr ha.2⟩
  have H : AbsoluteGate p.σ p.z u := hp.symm ▸ (hab.rename ψ).descend ι hu
  exact ⟨H.1, H.2, translated_eval φ ι ψ σ hp hq hu, translated_eval φ ι ψ σ hp hq hi⟩

end Read

section Slice

variable [Fintype I] [DecidableEq I] (n : ℕ) [NeZero n] (r : X ≃ Y)
    (rel : Fin n × (X × A) ≃ B) {js jc : I} (hj : js ≠ jc)
    (p : Port I F .arch) (q : Port Bool K .arch) (g : Air I F Y) (u : Air Bool K Y)

include hj in
/-- If the inactive arguments of the full family are frozen only after
evaluation, the resulting two-variable slice can have complex coefficients.
Equality at the sampled rotations suffices for equality on the full belt. -/
theorem paddedPump_eval_of_samples
    (hg : p.Absolute g.val) (hu : q.Absolute u.val)
    (hs : ∀ l, (samplePort n js jc p l).evalM g.val =
      (samplePort n true false q l).evalM u.val) :
    p.evalM (paddedPump n r js jc rel g).val =
      q.evalM (paddedPump n r true false rel u).val := by
  have hg' : p.Absolute (FourierPump.pumpU js jc 1 n 1 IsPrimitiveRoot.one g).val :=
    FourierPump.absolute_pump js jc 1 n 1 p.σ p.z g.val IsPrimitiveRoot.one hg
  have hu' : q.Absolute (FourierPump.pumpU true false 1 n 1 IsPrimitiveRoot.one u).val :=
    FourierPump.absolute_pump true false 1 n 1 q.σ q.z u.val IsPrimitiveRoot.one hu
  have he : p.evalM (FourierPump.pumpU js jc 1 n 1 IsPrimitiveRoot.one g).val =
      q.evalM (FourierPump.pumpU true false 1 n 1 IsPrimitiveRoot.one u).val := by
    have h₁ := single_pump_eval n (Equiv.refl Y) js jc hj p g hg
    have h₂ := single_pump_eval n (Equiv.refl Y) true false (by decide) q u hu
    simp only [hs] at h₁
    have hh := h₁.trans h₂.symm
    ext i j
    obtain ⟨i, rfl⟩ := (singleHub n (Equiv.refl Y)).surjective i
    obtain ⟨j, rfl⟩ := (singleHub n (Equiv.refl Y)).surjective j
    exact congrFun (congrFun hh i) j
  rw [paddedPump, paddedPump, glReindex_val, glReindex_val, Port.evalM_reindex,
    Port.evalM_reindex, glTens_val, glTens_val, Units.val_one, Units.val_one,
    Port.evalM_kron hg' Puiseux.absoluteM_one, Port.evalM_kron hu' Puiseux.absoluteM_one,
    Port.evalM_one, Port.evalM_one, he]

end Slice

section Leaves

open Filter

variable {α L R : Type} {W : Filter α} [Fintype I] [Fintype J]
    (φ : α → F →+* qbar) (ι : α → K →+* qbar)
    (ψ : α → I ↪ J) (σ : α → qbar →+* ℂ)
    (p : α → Port J K .arch) (q : α → Port I F .arch)
    {Y B : α → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (g : ∀ i, L → Air I F (B i)) (u : ∀ i, L → Air J K (B i))
    (M : L ⊕ R → ∀ i, Matrix (Y i) (Y i) ℂ) (rel : ∀ i, Y i ≃ B i)

local notation "src" => (fun i => Sum.elim (g i) (fun _ : R => 1))
local notation "dst" => (fun i => Sum.elim (u i) (fun _ : R => 1))

/-- Transfer the two conclusions of `all_readings` to the first two
hypotheses of `PriceChange.copies_eval`. Only the moving entries need
a coefficient identity. A reference is the unit in both fields. -/
theorem translated_leaves
    (hp : ∀ᶠ i in W, (p i).σ = (σ i).comp (ι i))
    (hq : ∀ᶠ i in W, q i = ⟨(σ i).comp (φ i), (p i).z ∘ ψ i⟩)
    (hu : ∀ l, ∀ᶠ i in W, upU (ι i) (u i l) = renameGate (ψ i) (upU (φ i) (g i l)))
    (ha : ∀ l, ∀ᶠ i in W,
      (q i).Absolute (src i l).val ∧ (q i).Absolute (src i l).inv)
    (he : ∀ l, ∀ᶠ i in W, M l i =
      ((q i).evalM (src i l).val).submatrix (rel i) (rel i)) :
    (∀ l, ∀ᶠ i in W, (p i).Absolute (dst i l).val) ∧
    (∀ l, ∀ᶠ i in W, M l i =
      ((p i).evalM (dst i l).val).submatrix (rel i) (rel i)) := by
  have hc (l : L ⊕ R) : ∀ᶠ i in W,
      upU (ι i) (dst i l) = renameGate (ψ i) (upU (φ i) (src i l)) := by
    cases l with
    | inl l => exact hu l
    | inr l => exact .of_forall fun i => by simp only [Sum.elim_inr, map_one]
  have h (l : L ⊕ R) : ∀ᶠ i in W, LeafGates.Reads (p i) (dst i l)
      ((q i).evalM (src i l).val) ((q i).evalM (src i l).inv) := by
    filter_upwards [hp, hq, hc l, ha l] with i a b c d
    exact translated_reads (φ i) (ι i) (ψ i) (σ i) a b c d
  refine ⟨fun l => (h l).mono fun _ hi => hi.abs, ?_⟩
  intro l
  filter_upwards [he l, h l] with i hi hi'
  rw [hi'.mat, hi]

end Leaves

end
end SectionConjecture.LogBound.LeafLinks
