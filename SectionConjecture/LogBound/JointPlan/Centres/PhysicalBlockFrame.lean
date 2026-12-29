import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Reindexing
import SectionConjecture.LogBound.JointPlan.Centres.AlignedScalar
import SectionConjecture.LogBound.JointPlan.Centres.DisplacedScalarCut

/-!
# The ambient comparison in the original display order

The ideal and physical columns act on one source tape. On the active
side it contains the ideal scalar shear. Only the inverse of the split
basis is used in the estimate. The two blocks are independent until
the diagonal and the preliminary restrictions are imposed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open FlagInterpolation MarkedWires Restriction Matrix MarkedSystems.FormalFlags
open scoped Alphabet

/-- Data before applying the near-flags criterion to transferred columns. -/
structure ColumnComparison {ι : Type} [Fintype ι] [DecidableEq ι]
    (B A : Matrix ι ι ℂ) (source ideal physical : Tape ℂ ι) (δ K : ℝ) : Prop where
  unit : IsUnit B
  first : push B source = ideal
  second : push A source = physical
  diff : ∀ i j, ‖A i j - B i j‖ ≤ δ
  inv : ∀ i j, ‖B⁻¹ i j‖ ≤ K

section Blocks

variable (Z : Systems)

/-- Put the two matrices back into the actual column order. -/
def ambientColumns (M : Matrix Z.moving.α Z.moving.α ℂ)
    (A : Matrix (LongScalar Z) (LongScalar Z) ℂ) :
    Matrix (ListIndex Z.shape) (ListIndex Z.shape) ℂ :=
  Matrix.reindex (listOrder Z) (listOrder Z) (fromBlocks M 0 0 A)

/-- Direct sum in the same order, allowing arbitrary source tapes. -/
def ambientTape (F : Tape ℂ Z.moving.α) (G : Tape ℂ (LongScalar Z)) :
    Tape ℂ (ListIndex Z.shape) :=
  let e : (ListIndex Z.shape → ℂ) →ₗ[ℂ] (Z.moving.α ⊕ LongScalar Z → ℂ) :=
    { toFun := fun v => v ∘ listOrder Z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  fun k => (pairTape F G k).comap e

theorem ambientTape_reindex (F : Tape ℂ Z.moving.α) (G : Tape ℂ (LongScalar Z)) :
    ReindexesFlags (listOrder Z) (pairTape F G) (ambientTape Z F G) := by
  intro k v
  change v ∈ pairTape F G k ↔ (v ∘ (listOrder Z).symm) ∘ listOrder Z ∈ pairTape F G k
  simp [Function.comp_assoc]

private theorem ambientTape_eq {F : Tape ℂ Z.moving.α} {G : Tape ℂ (LongScalar Z)}
    {D : Tape ℂ (ListIndex Z.shape)}
    (h : ReindexesFlags (listOrder Z) (pairTape F G) D) :
    ambientTape Z F G = D := by
  funext k
  apply Submodule.ext
  intro v
  change v ∘ listOrder Z ∈ pairTape F G k ↔ v ∈ D k
  simpa [Function.comp_assoc] using h k (v ∘ listOrder Z)

theorem ambientTape_of_uncut {F : Tape ℂ Z.moving.α} {G : Tape ℂ (LongScalar Z)}
    {D : Tape ℂ (ListIndex Z.shape)}
    (h : uncut Z D = ModuleFlag.plus F G) :
    ambientTape Z F G = D := by
  apply ambientTape_eq
  intro k v
  change v ∈ pairTape F G k ↔ v ∈ uncut Z D k
  rw [h] <;> rfl

theorem mem_ambientTape (F : Tape ℂ Z.moving.α) (G : Tape ℂ (LongScalar Z))
    (k : ℤ) (v : Z.moving.α ⊕ LongScalar Z → ℂ) :
    v ∘ (listOrder Z).symm ∈ ambientTape Z F G k ↔
      v ∘ Sum.inl ∈ F k ∧ v ∘ Sum.inr ∈ G k :=
  (ambientTape_reindex Z F G k v).symm.trans mem_pairTape

theorem short_ambientTape (F : Tape ℂ Z.moving.α) (G : Tape ℂ (LongScalar Z)) :
    FlagInterpolation.pull (Groups.matInr Z.shape.extra.α Z.shape.shared.α ℂ) (ambientTape Z F G) =
      FlagInterpolation.pull (Groups.matInr (Z.duplicate.α ⊕ Z.equations.α) Z.shape.shared.α ℂ) G := by
  apply short_of_uncut Z (M := F)
  funext k
  apply Submodule.ext
  exact mem_ambientTape Z F G k

theorem push_ambientColumns (M : Matrix Z.moving.α Z.moving.α ℂ)
    (A : Matrix (LongScalar Z) (LongScalar Z) ℂ)
    (F : Tape ℂ Z.moving.α) (G : Tape ℂ (LongScalar Z)) :
    push (ambientColumns Z M A) (ambientTape Z F G) = ambientTape Z (push M F) (push A G) := by
  have h := (ambientTape_reindex Z F G).push (fromBlocks M 0 0 A)
  rw [push_pair] at h
  exact (ambientTape_eq Z h).symm

theorem ambientColumns_diff {M M' : Matrix Z.moving.α Z.moving.α ℂ}
    {A A' : Matrix (LongScalar Z) (LongScalar Z) ℂ} {δ ε : ℝ}
    (hε : 0 ≤ ε) (hm : ∀ i j, ‖M' i j - M i j‖ ≤ δ)
    (ha : ∀ i j, ‖A' i j - A i j‖ ≤ ε) (i j : ListIndex Z.shape) :
    ‖ambientColumns Z M' A' i j - ambientColumns Z M A i j‖ ≤ max δ ε := by
  change ‖fromBlocks M' 0 0 A' ((listOrder Z).symm i) ((listOrder Z).symm j) -
    fromBlocks M 0 0 A ((listOrder Z).symm i) ((listOrder Z).symm j)‖ ≤ _
  cases (listOrder Z).symm i <;> cases (listOrder Z).symm j
  · exact (hm _ _).trans (le_max_left ..)
  · simpa using hε.trans (le_max_right δ ε)
  · simpa using hε.trans (le_max_right δ ε)
  · exact (ha _ _).trans (le_max_right ..)

theorem blockMatrix_inv_le (M : BlockFrame Z.moving.α) (A : BlockFrame (LongScalar Z))
    {K B : ℝ} (hK : 0 ≤ K) (hm : M.Bounded K) (ha : A.Bounded B) (i j : ListIndex Z.shape) :
    ‖(blockMatrix Z M A).mat⁻¹ i j‖ ≤ max K B := by
  rw [blockMatrix_inv]
  change ‖fromBlocks M.mat⁻¹ 0 0 A.mat⁻¹ ((listOrder Z).symm i) ((listOrder Z).symm j)‖ ≤ _
  cases (listOrder Z).symm i <;> cases (listOrder Z).symm j
  · exact (hm _ _).2.trans (le_max_left ..)
  · simpa using hK.trans (le_max_left K B)
  · simpa using hK.trans (le_max_left K B)
  · exact (ha _ _).2.trans (le_max_right ..)

set_option maxHeartbeats 400000 in
/-- A single block comparison works for either flag. The physical
scalar matrix need not come with a separate inverse estimate. -/
theorem compare_ambientColumns (M M' : BlockFrame Z.moving.α) (A : BlockFrame (LongScalar Z))
    (A' : Matrix (LongScalar Z) (LongScalar Z) ℂ)
    (G G' : Tape ℂ (LongScalar Z)) (D : Tape ℂ (ListIndex Z.shape))
    (deg : M'.degree = M.degree)
    (old : uncut Z D = ModuleFlag.plus M.tape (push A.mat G))
    (actual : push A' G = G') {δ ε K B : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hm : M.Bounded K) (ha : A.Bounded B)
    (dm : ∀ i j, ‖M'.mat i j - M.mat i j‖ ≤ δ)
    (da : ∀ i j, ‖A' i j - A.mat i j‖ ≤ ε) :
    ColumnComparison (blockMatrix Z M A).mat (ambientColumns Z M'.mat A')
      (ambientTape Z (std M.degree) G) D (ambientTape Z M'.tape G')
      (max δ ε) (max K B) := by
  refine ⟨(blockMatrix Z M A).unit, ?_, ?_, ambientColumns_diff Z hε dm da,
    blockMatrix_inv_le Z M A hK hm ha⟩
  · exact (push_ambientColumns Z M.mat A.mat (std M.degree) G).trans
      (ambientTape_of_uncut Z old)
  · rw [push_ambientColumns, actual, ← deg] <;> rfl

end Blocks

variable {W I X O : FI} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData (systems W h d R I X O).shape H} {arc arc' : Bool}
    {p : Location A arc} {p' : Location A arc'} {m : Matrices W I X O h d R}
    (q : RawBlocks m) (E : Extension p) (E' : Extension p')
    (M M' : BlockFrame W.α)

local notation "Z₀" => systems W h d R I X O
local notation "L" => LongScalar Z₀

set_option maxHeartbeats 400000 in
/-- The two tape hypotheses are the landing on the moving columns and
the full scalar reading of the nomination. The scalar error comes from
`eventually_physical_frame`. -/
theorem RawBlocks.active_comparison (j : Fin R) (C : (L → ℂ) →ₗ[ℂ] (O.α → ℂ))
    (deg : M'.degree = M.degree) (move : M.tape = q.activeMoving)
    (scalar : push (splitScalarFrame E).mat (centredScalarTape E j) = q.activeScalar)
    (actual : push (alignedScalarMatrix E E' j C) (centredScalarTape E j) =
      push (liftScalarMatrix C) (splitScalarFrame E').tape)
    {δ ε K B : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hm : M.Bounded K) (ha : (splitScalarFrame E).Bounded B)
    (dm : ∀ i l, ‖M'.mat i l - M.mat i l‖ ≤ δ)
    (da : ∀ i l, ‖alignedScalarMatrix E E' j C i l - (splitScalarFrame E).mat i l‖ ≤ ε) :
    ColumnComparison (blockMatrix Z₀ M (splitScalarFrame E)).mat
      (ambientColumns Z₀ M'.mat (alignedScalarMatrix E E' j C))
      (ambientTape Z₀ (std M.degree) (centredScalarTape E j)) m.first.tape
      (ambientTape Z₀ M'.tape (push (liftScalarMatrix C) (splitScalarFrame E').tape))
      (max δ ε) (max K B) := by
  refine compare_ambientColumns Z₀ M M' (splitScalarFrame E) _ _ _ _ deg ?_
    actual hε hK hm ha dm da
  rw [move, scalar]
  exact q.active

set_option maxHeartbeats 400000 in
/-- The dormant scalar source is the ordinary split degree tape. -/
theorem RawBlocks.dormant_comparison
    (deg : M'.degree = M.degree) (move : M.tape = q.dormantMoving)
    (scalar : (splitScalarFrame E).tape = q.dormantScalar)
    {δ ε K B : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hm : M.Bounded K) (ha : (splitScalarFrame E).Bounded B)
    (dm : ∀ i l, ‖M'.mat i l - M.mat i l‖ ≤ δ)
    (da : ∀ i l, ‖(splitScalarFrame E').mat i l - (splitScalarFrame E).mat i l‖ ≤ ε) :
    ColumnComparison (blockMatrix Z₀ M (splitScalarFrame E)).mat
      (ambientColumns Z₀ M'.mat (splitScalarFrame E').mat)
      (ambientTape Z₀ (std M.degree) (std (splitScalarDegree A))) m.second.tape
      (ambientTape Z₀ M'.tape (splitScalarFrame E').tape) (max δ ε) (max K B) := by
  refine compare_ambientColumns Z₀ M M' (splitScalarFrame E) (splitScalarFrame E').mat
    (std (splitScalarDegree A)) (splitScalarFrame E').tape m.second.tape deg ?_
    rfl hε hK hm ha dm da
  change uncut Z₀ m.second.tape = ModuleFlag.plus M.tape (splitScalarFrame E).tape
  rw [move, scalar]
  exact q.dormant

open FactorialColumns (torusAt)

set_option maxHeartbeats 400000 in
/-- At a physical step the two independent tests are the displaced
moving flag and the actual scalar equation on the independent copy. -/
theorem mem_physical_ambient (b : Location A arc) (τ : ℂˣ) (y : A.outputVariables.α → ℂˣ)
    (Y : A.outputVariables.α → ℂ) (u f : A.outputVariables.α)
    {i j : Fin R} (hij : i.val ≤ j.val) (F : Tape ℂ W.α) (v : W.α ⊕ L → ℂ) :
    v ∘ (listOrder Z₀).symm ∈ ambientTape Z₀ F
      (push (liftScalarMatrix (displacedScalarCorrection b j τ y Y u f))
        (splitScalarFrame (torusAt b τ y Y u f)).tape) ((i.val : ℤ) + 1) ↔
    v ∘ Sum.inl ∈ F ((i.val : ℤ) + 1) ∧ physicalScalarJet b τ y Y u f i (v ∘ Sum.inr) = 0 := by
  rw [mem_ambientTape, mem_liftScalarMatrix_iff _ (displacedScalarCorrection_pure b j τ y Y u f),
    splitScalarFrame_mem_jet, outJet_displacedScalarCorrection_cut b τ y Y u f hij]

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
