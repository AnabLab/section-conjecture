import SectionConjecture.LogBound.JointPlan.Centres.AmbientColumnPrice

/-!
# Restricting the scalar comparison to the shared list

Apply the restriction to the two ordinary comparison matrices and
their common source tape. The short list therefore inherits the same
entry bounds, without a continuity assertion for arbitrary pullbacks
of nearby flags.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open FlagInterpolation MarkedWires Restriction Matrix
open scoped Alphabet

section Restriction

variable {I J : Type} [Fintype I] [Fintype J]

/-- The common zero set of the extra inputs is preserved in both directions. -/
def KeepsShared (M : Matrix (I ⊕ J) (I ⊕ J) ℂ) : Prop :=
  ∀ v, (M *ᵥ v) ∘ Sum.inl = 0 ↔ v ∘ Sum.inl = 0

variable {A B : Matrix (I ⊕ J) (I ⊕ J) ℂ}

theorem KeepsShared.mul (a : KeepsShared A) (b : KeepsShared B) :
    KeepsShared (A * B) := by
  intro v
  rw [← mulVec_mulVec, a _, b _]

theorem KeepsShared.act (a : KeepsShared A) (v : J → ℂ) :
    A *ᵥ Sum.elim (0 : I → ℂ) v = Sum.elim (0 : I → ℂ) (A.toBlocks₂₂ *ᵥ v) := by
  funext j
  rcases j with j | j
  · exact congrFun ((a (Sum.elim (0 : I → ℂ) v)).mpr rfl) j
  · change (∑ l, A (.inr j) l * Sum.elim (0 : I → ℂ) v l) =
      ∑ l, A (.inr j) (.inr l) * v l
    rw [Fintype.sum_sum_type]
    change (∑ l : I, A (.inr j) (.inl l) * (0 : ℂ)) +
      (∑ l, A (.inr j) (.inr l) * v l) = _
    simp only [mul_zero, Finset.sum_const_zero, zero_add]

variable [DecidableEq J]

theorem KeepsShared.pull_push (a : KeepsShared A) (F : Tape ℂ (I ⊕ J)) :
    pull (Groups.matInr I J ℂ) (push A F) =
      push A.toBlocks₂₂ (pull (Groups.matInr I J ℂ) F) := by
  funext k
  apply Submodule.ext
  intro v
  change (∃ w : I ⊕ J → ℂ, w ∈ F k ∧ A *ᵥ w = Groups.matInr I J ℂ *ᵥ v) ↔
    ∃ w : J → ℂ, Groups.matInr I J ℂ *ᵥ w ∈ F k ∧ A.toBlocks₂₂ *ᵥ w = v
  simp only [Groups.matInr_mulVec]
  constructor
  · rintro ⟨w, hw, eq⟩
    have z : w ∘ Sum.inl = 0 := (a w).mp (by rw [eq]; rfl)
    have e : Sum.elim (0 : I → ℂ) (w ∘ Sum.inr) = w := by
      funext j
      rcases j with j | j
      · exact (congrFun z j).symm
      · rfl
    refine ⟨w ∘ Sum.inr, by rw [e]; exact hw, ?_⟩
    have he := a.act (w ∘ Sum.inr)
    rw [e, eq] at he
    exact congrArg (fun t : I ⊕ J → ℂ => t ∘ Sum.inr) he.symm
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, hw, a.act w⟩

variable [DecidableEq I]

theorem KeepsShared.inverse (a : KeepsShared A) (unit : IsUnit A) :
    KeepsShared A⁻¹ := by
  intro v
  have he := a (A⁻¹ *ᵥ v)
  rw [mulVec_mulVec, FlagInterpolation.matR unit, one_mulVec] at he
  exact he.symm

theorem KeepsShared.block_inverse (a : KeepsShared A) (unit : IsUnit A) :
    IsUnit A.toBlocks₂₂ ∧ A.toBlocks₂₂⁻¹ = (A⁻¹).toBlocks₂₂ := by
  have inv : A.toBlocks₂₂ * (A⁻¹).toBlocks₂₂ = 1 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    have he := a.act ((A⁻¹).toBlocks₂₂ *ᵥ v)
    rw [← (a.inverse unit).act, mulVec_mulVec, FlagInterpolation.matR unit, one_mulVec] at he
    rw [← mulVec_mulVec, one_mulVec]
    exact congrArg (fun t : I ⊕ J → ℂ => t ∘ Sum.inr) he.symm
  exact ⟨isUnit_of_mul_isUnit_left (y := (A⁻¹).toBlocks₂₂) (by rw [inv]; exact isUnit_one),
    Matrix.inv_eq_right_inv inv⟩

theorem ColumnComparison.shared {S F G : Tape ℂ (I ⊕ J)} {δ K : ℝ}
    (q : ColumnComparison B A S F G δ K) (b : KeepsShared B) (a : KeepsShared A) :
    ColumnComparison B.toBlocks₂₂ A.toBlocks₂₂ (pull (Groups.matInr I J ℂ) S)
      (pull (Groups.matInr I J ℂ) F) (pull (Groups.matInr I J ℂ) G) δ K := by
  obtain ⟨u, inv⟩ := b.block_inverse q.unit
  refine ⟨u, ?_, ?_, fun i j => q.diff (.inr i) (.inr j), ?_⟩
  · rw [← b.pull_push, q.first]
  · rw [← a.pull_push, q.second]
  · intro i j
    rw [inv]
    exact q.inv (.inr i) (.inr j)

end Restriction

variable {W I X O : FI} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData (systems W h d R I X O).shape H}
    {arc arc' : Bool} {p : Location A arc} {p' : Location A arc'}
    (E : Extension p) (E' : Extension p')

local notation "L" => LongScalar (systems W h d R I X O)

theorem keepsShared_split : KeepsShared (splitScalarFrame E).mat := by
  intro v
  obtain ⟨D, i, t, x, n, o, rfl⟩ := exists_scalarVector v
  rw [splitScalarFrame_mulVec]
  constructor
  · intro hz
    have hd : centredCoeff (-E.endpoint) D = 0 := funext fun l => congrFun hz (.inl l)
    have he : D = 0 := centredCoeff_injective (-E.endpoint) (hd.trans (map_zero _).symm)
    funext l
    rcases l with l | l
    · exact congrFun he l
    · exact congrFun hz (.inr l)
  · intro hz
    have hd : D = 0 := funext fun l => congrFun hz (.inl l)
    funext l
    rcases l with l | l
    · exact congrFun (show centredCoeff (-E.endpoint) D = 0 by rw [hd, map_zero]) l
    · exact congrFun hz (.inr l)

theorem keepsShared_lift (C : (L → ℂ) →ₗ[ℂ] (O.α → ℂ)) : KeepsShared (liftScalarMatrix C) := by
  intro v
  have eq : (liftScalarMatrix C *ᵥ v) ∘ Sum.inl = v ∘ Sum.inl := by
    rw [liftScalarMatrix, LinearMap.toMatrix'_mulVec]
    funext l
    rcases l with l | l
    · exact sub_zero (v (.inl (.inl l)))
    · exact sub_zero (v (.inl (.inr l)))
  rw [eq]

theorem keepsShared_aligned (j : Fin R) (C : (L → ℂ) →ₗ[ℂ] (O.α → ℂ)) :
    KeepsShared (alignedScalarMatrix E E' j C) :=
  (keepsShared_split E').mul (keepsShared_lift _)

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
