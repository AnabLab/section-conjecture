import SectionConjecture.LogBound.PriceChange.Atoms

/-!
# From the issued budget to the bound on all letters

Trmean 57–60 and addendum W5. The estimate uses the growth budget
of the moving units before repeating them on the occupied slots.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison
open Schanuel Presentation Circuit ShiftedLattice Window
open Puiseux PlacementMean ArchProducts OperandLetters OperandSheets
open scoped Classical

variable {ι : Type} {W : Env ι} {X : ThermalReg W.thermalScale}
    {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (D : Design) (A : ∀ l, Fin (D.g l) → ThermalReg W.thermalScale)
    (cf : ∀ l j i, GHZ.Config (A l j i)) (π : ∀ l i, X i ≃ ∀ j, A l j i)
    (U : D.I ⊕ D.J → (beltP P m ◇ X ⇝ beltP P m ◇ X))
    {J K : Type} [Fintype J] [Field K] [NumberField K]
    (M : ι → PortLayout) (a : ∀ i, Placement D (M i) J K)
    (rel : ∀ i, (beltP P m ◇ (X ◇ ampR X D.q)) i ≃ (M i).port)

local notation "V" => templatesGate U (fun l => shearGate (π l) (cf l)) D.q

variable (e : ι → J → ℕ+) (S : ι → J → ℝ)
    (σ : ι → K →+* ℂ) (θ : ι → J → Circle)
    (d : ι → Level) (s : ∀ i, GrowthBudget K (e i)) {R N : ℝ}

local notation "read₀" => fun i => Port.tinted (σ i) (e i) (S i) (θ i)

/-- Use the same cutoff and pit budget at every address, with
no factor for the number of leaves or occupied copies. -/
theorem issued_within
    (levels : ∀ᶠ i in W.U, (d i).lam = W.t i ∧ (d i).R = R)
    (hs : ∀ᶠ i in W.U, (∀ j, 0 < S i j) ∧ RowMean.safe (s i) (d i) (S i) 1 none (σ i) ∧
      (d i).lam * (s i).pit (S i) ≤ (d i).R * N ∧
      ∀ l, (s i).Carries ((a i).motion l))
    (he : ∀ l, ∀ᶠ i in W.U,
      (invG assocG ⨟ (U l ⨷ idG) ⨟ assocG :
          beltP P m ◇ (X ◇ ampR X D.q) ⇝ _).mat i =
        (((read₀) i).evalM ((a i).leaf l).val).submatrix (rel i) (rel i))
    (hp : ∀ l r, ∀ᶠ i in W.U, (a i).prep l r =
      (rel i).permCongr (templatesPorts π cf D.q (l, some r) i))
    (hk : R * (1 / 4 + 3 * N / 2) ≤ R * D.K) (b : D.α) :
    ArchDecay.Within (W := W) (D.copies idG (V) b) (R * D.K) := by
  have ha (l : D.I ⊕ D.J) :
      ∀ᶠ i in W.U, ((read₀) i).Absolute ((a i).leaf l).val := by
    cases l with
    | inr j => exact .of_forall fun _ => Puiseux.absoluteM_one
    | inl j =>
      filter_upwards [hs] with i hi
      exact (FullRows.tinted_metered (σ i) (θ i) _ (hi.2.2.2 j) (d i) hi.1
        hi.2.1 hi.2.2.1).1.abs
  have ev := copies_eval D A cf π U M a (read₀) rel ha he hp b
  have hw : ArchDecay.Within (W := W) (D.copies idG (V) b) (R * (1 / 4 + 3 * N / 2)) := by
    refine FullRows.evaluated_within _ (P' := fun i => (M i).port)
      (read₀) rel (fun i => (a i).gates b) ev ?_
    filter_upwards [levels, hs] with i hi hh
    have h := FullRows.tinted_metered (σ i) (θ i) _
      ((a i).carries hh.2.2.2 b) (d i) hh.1 hh.2.1 hh.2.2.1
    rw [hi.1, hi.2] at h
    exact h
  constructor
  · intro ε hε
    exact (hw.1 ε hε).mono fun i hi => hi.trans
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (add_le_add_left hk _) (W.t_pos i).le))
  · intro ε hε
    exact (hw.2 ε hε).mono fun i hi => hi.trans
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (add_le_add_left hk _) (W.t_pos i).le))

end
end SectionConjecture.LogBound.PriceChange
