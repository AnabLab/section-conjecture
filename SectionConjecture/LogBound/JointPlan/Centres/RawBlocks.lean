import SectionConjecture.LogBound.JointPlan.Centres.RetainedLift

/-!
# The two blocks of each ordinary flag before restriction

Trmark 7–63, trperiod 1160–1210 and trrank 74–99. Choose ordinary
bases for the moving and scalar blocks on the full list. The moving
basis still contains the forgotten and cold columns. The second copy
of D is a free column in the scalar block. The matrix selected to exhibit
the row subspaces may differ from the block basis. Test its two changes
of basis on all columns before passing to the diagonal.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open FlagInterpolation MarkedWires Restriction MeasuredFlags
open MarkedSystems.FormalFlags Matrix
open scoped Alphabet Classical

namespace WireSide

/-- One ordinary basis, with the filtration index of each column. -/
structure BlockFrame (I : Type) [Fintype I] [DecidableEq I] where
  degree : I → ℤ
  mat : Matrix I I ℂ
  unit : IsUnit mat

namespace BlockFrame

variable {I : Type} [Fintype I] [DecidableEq I] (M : BlockFrame I)

/-- Use the basis itself to specify the whole filtration. -/
def tape : Tape ℂ I := push M.mat (std M.degree)

theorem shows : Shows M.tape M.degree M.mat := ⟨M.unit, rfl⟩

/-- Realize a prescribed finite filtration in an ordinary basis. -/
theorem exists_of_finite {F : Tape ℂ I}
    (h : OAI.NumberTheory.PadicHodge.FiniteFiltration F) :
    ∃ N : BlockFrame I, N.tape = F := by
  obtain ⟨d, A, hA⟩ := exists_shows h
  exact ⟨⟨d, A, hA.unit⟩, hA.eq⟩

end BlockFrame

variable (Z : Systems) (M : BlockFrame Z.moving.α) (A : BlockFrame (LongScalar Z))

/-- The independent moving and scalar columns, returned to the actual
order of the display. The same permutation is used on rows and columns. -/
def blockMatrix : FlagMatrix Z.shape where
  degree := (Sum.elim M.degree A.degree) ∘ (listOrder Z).symm
  mat := reindex (listOrder Z) (listOrder Z) (fromBlocks M.mat 0 0 A.mat)
  unit := (isUnit_submatrix_equiv (listOrder Z).symm (listOrder Z).symm).mpr
    (M.shows.pair A.shows).unit

/-- Inversion preserves the positions of both blocks. -/
theorem blockMatrix_inv :
    (blockMatrix Z M A).mat⁻¹ =
      reindex (listOrder Z) (listOrder Z) (fromBlocks M.mat⁻¹ 0 0 A.mat⁻¹) := by
  have iffU : IsUnit M.mat ↔ IsUnit A.mat := iff_of_true M.unit A.unit
  change (reindex _ _ (fromBlocks M.mat 0 0 A.mat))⁻¹ = _
  rw [inv_reindex, inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ iffU]
  simp

/-- Compare on an arbitrary vector. In particular, no equation between
the two copies of a coefficient is used in this calculation. -/
theorem blockMatrix_passes (r : ℤ) (v : Z.moving.α ⊕ LongScalar Z → ℂ) :
    (blockMatrix Z M A).passes r (v ∘ (listOrder Z).symm) ↔
      v ∘ Sum.inl ∈ M.tape r ∧ v ∘ Sum.inr ∈ A.tape r := by
  rw [← mem_pairTape, (M.shows.pair A.shows).mem]
  let e := listOrder Z
  change (∀ j, Sum.elim M.degree A.degree (e.symm j) < r →
    ((reindex e e (fromBlocks M.mat 0 0 A.mat))⁻¹ *ᵥ (v ∘ e.symm)) j = 0) ↔ _
  rw [inv_reindex, reindex_apply, submatrix_mulVec_equiv]
  simp only [Equiv.symm_symm, Function.comp_def, Equiv.symm_apply_apply]
  constructor
  · intro h i
    simpa using h (e i)
  · exact fun h j => h (e.symm j)

/-- The full flag is a direct sum before taking the short list. -/
theorem blockMatrix_uncut :
    uncut Z (blockMatrix Z M A).tape = ModuleFlag.plus M.tape A.tape :=
  (uncut_eq_plus_iff Z _ _ _).mpr (blockMatrix_passes Z M A)

/-- Entry bounds for a block and its inverse. Quantifying over entries
also works for a block with no columns. -/
def BlockFrame.Bounded {I : Type} [Fintype I] [DecidableEq I]
    (B : BlockFrame I) (C : ℝ) : Prop :=
  ∀ i j, ‖B.mat i j‖ ≤ C ∧ ‖B.mat⁻¹ i j‖ ≤ C

/-- Reindexing the block diagonal preserves the common entry bound in
both directions, without any factor for the dimensions. -/
theorem blockMatrix_cost {C : ℝ} (hc : 0 ≤ C) (hm : M.Bounded C) (ha : A.Bounded C) :
    (blockMatrix Z M A).cost ≤ C := by
  apply (FlagMatrix.cost_le_iff _ _).mpr
  intro i j
  rw [blockMatrix_inv]
  change ‖fromBlocks M.mat 0 0 A.mat ((listOrder Z).symm i) ((listOrder Z).symm j)‖ ≤ C ∧
    ‖fromBlocks M.mat⁻¹ 0 0 A.mat⁻¹ ((listOrder Z).symm i) ((listOrder Z).symm j)‖ ≤ C
  cases (listOrder Z).symm i <;> cases (listOrder Z).symm j
  · exact hm _ _
  · simpa using hc
  · simpa using hc
  · exact ha _ _

/-- A common range for the two degree lists is exact. -/
theorem blockMatrix_range (P : ℕ) :
    Fits P (blockMatrix Z M A).tape ↔ InScale P M.degree ∧ InScale P A.degree := by
  rw [FlagMatrix.fits_iff]
  constructor
  · intro h
    have hl (i) := h (listOrder Z i)
    simp only [blockMatrix, Function.comp_apply, Equiv.symm_apply_apply] at hl
    exact ⟨fun i => hl (.inl i), fun j => hl (.inr j)⟩
  · rintro ⟨hm, ha⟩ i
    change -(P : ℤ) ≤ Sum.elim M.degree A.degree ((listOrder Z).symm i) ∧
      Sum.elim M.degree A.degree ((listOrder Z).symm i) ≤ P
    cases (listOrder Z).symm i with
    | inl i => exact hm i
    | inr j => exact ha j

end WireSide

namespace FlagMatrix

variable {S : Shape} (U V : FlagMatrix S)

/-- Read the columns of U in the basis of V. A column of degree r
has no components in degrees strictly below r. -/
def Respects : Prop := ShiftGE V.degree U.degree 0 (V.mat⁻¹ * U.mat)

theorem respects_iff : U.Respects V ↔ U.tape ≤ V.tape := by
  rw [← maps_one_iff, U.shows.maps_iff V.shows, Matrix.mul_one]
  rfl

/-- A basis chosen to exhibit other subspaces gives the very same flag
when both changes of basis preserve the filtration degrees. -/
theorem tape_eq_iff : U.tape = V.tape ↔ U.Respects V ∧ V.Respects U := by
  rw [respects_iff, respects_iff, le_antisymm_iff]

theorem respects_self : U.Respects U := (respects_iff _ _).mpr le_rfl

/-- For equal lists of degrees the second triangular test follows by inversion.
This includes all changes of basis within a fixed degree. -/
theorem respects_symm_of_degree (hd : U.degree = V.degree) (h : U.Respects V) :
    V.Respects U := by
  let x : GL (ListIndex S) ℂ := V.unit.unit⁻¹ * U.unit.unit
  have hx : x.val = V.mat⁻¹ * U.mat := by
    simp [x, Matrix.coe_units_inv]
  have hi : (x⁻¹).val = U.mat⁻¹ * V.mat := by
    simp [x, Matrix.coe_units_inv]
  unfold Respects at *
  rw [hd, ← hx] at h
  rw [hd, ← hi]
  exact ShiftGE.inv h

/-- Adapt a display to new columns in the same degree order. -/
def adapt (T : Matrix (ListIndex S) (ListIndex S) ℂ) (hT : IsUnit T) : FlagMatrix S where
  degree := U.degree
  mat := U.mat * T
  unit := U.unit.mul hT

theorem adapt_respects {T : Matrix (ListIndex S) (ListIndex S) ℂ} (hT : IsUnit T)
    (hr : ShiftGE U.degree U.degree 0 T) : (U.adapt T hT).Respects U := by
  change ShiftGE U.degree U.degree 0 (U.mat⁻¹ * (U.mat * T))
  rwa [← Matrix.mul_assoc, matL U.unit, Matrix.one_mul]

theorem adapt_tape {T : Matrix (ListIndex S) (ListIndex S) ℂ} (hT : IsUnit T)
    (hr : ShiftGE U.degree U.degree 0 T) : (U.adapt T hT).tape = U.tape := by
  have h := U.adapt_respects hT hr
  exact (tape_eq_iff _ _).mpr ⟨h, respects_symm_of_degree _ _ rfl h⟩

end FlagMatrix

namespace WireSide

/-- The four ordinary bases at one centre. Nothing is identified
between the moving columns and the independent scalar columns. -/
structure BlockBases (Z : Systems) where
  moving : BlockFrame Z.moving.α
  scalar : BlockFrame (LongScalar Z)
  dormantMoving : BlockFrame Z.moving.α
  dormantScalar : BlockFrame (LongScalar Z)

variable {W I X O : FI} {h d R : ℕ}

namespace BlockBases

variable {Z : Systems} (q : BlockBases Z)

/-- Build the first full basis in the ordinary ordering of the display. -/
def first : FlagMatrix Z.shape := blockMatrix Z q.moving q.scalar

/-- The second full basis uses the same ordering. -/
def second : FlagMatrix Z.shape := blockMatrix Z q.dormantMoving q.dormantScalar

variable (Q : BlockBases (systems W h d R I X O))

/-- The literal pair of block matrices. The moving marker and the conversion
allowance are passed through unchanged. -/
def matrices (moving : W.α → ℝ) (allowance : ℝ) : Matrices W I X O h d R :=
  ⟨moving, Q.first, Q.second, allowance⟩

/-- The actual bases may also have been adapted to the row subspaces.
Only four entry vanishing tests are needed on the change-of-basis matrices. -/
structure Presents (M : Matrices W I X O h d R) : Prop where
  activeTo : M.first.Respects Q.first
  activeFrom : Q.first.Respects M.first
  dormantTo : M.second.Respects Q.second
  dormantFrom : Q.second.Respects M.second

theorem presents_matrices (moving : W.α → ℝ) (allowance : ℝ) :
    Q.Presents (Q.matrices moving allowance) :=
  ⟨Q.first.respects_self, Q.first.respects_self,
    Q.second.respects_self, Q.second.respects_self⟩

variable {Q} {M : Matrices W I X O h d R}

/-- The decomposition refers to the selected matrices themselves. -/
def raw (hQ : Q.Presents M) : RawBlocks M where
  activeMoving := Q.moving.tape
  activeScalar := Q.scalar.tape
  dormantMoving := Q.dormantMoving.tape
  dormantScalar := Q.dormantScalar.tape
  active := by
    rw [(FlagMatrix.tape_eq_iff M.first Q.first).mpr ⟨hQ.activeTo, hQ.activeFrom⟩]
    exact blockMatrix_uncut _ _ _
  dormant := by
    rw [(FlagMatrix.tape_eq_iff M.second Q.second).mpr ⟨hQ.dormantTo, hQ.dormantFrom⟩]
    exact blockMatrix_uncut _ _ _

/-- In the literal block ordering no extra certificate is required. -/
def raw_matrices (Q : BlockBases (systems W h d R I X O)) (moving : W.α → ℝ) (allowance : ℝ) :
    RawBlocks (Q.matrices moving allowance) :=
  raw (Q.presents_matrices moving allowance)

/-- If the two adaptations keep the degrees, one triangular test per
orientation suffices. The inverse changes automatically preserve the tapes. -/
theorem presents_of_degrees (hm : M.first.degree = Q.first.degree)
    (ha : M.second.degree = Q.second.degree)
    (hu : M.first.Respects Q.first) (hv : M.second.Respects Q.second) :
    Q.Presents M :=
  ⟨hu, FlagMatrix.respects_symm_of_degree _ _ hm hu,
    hv, FlagMatrix.respects_symm_of_degree _ _ ha hv⟩

/-- Adapt the two full bases independently. Neither the moving list of
weights nor the allowance is recomputed in this operation. -/
def adapt (Q : BlockBases (systems W h d R I X O)) (moving : W.α → ℝ) (allowance : ℝ)
    {U V : Matrix (ListIndex (systems W h d R I X O).shape)
      (ListIndex (systems W h d R I X O).shape) ℂ} (hu : IsUnit U) (hv : IsUnit V) :
    Matrices W I X O h d R :=
  ⟨moving, Q.first.adapt U hu, Q.second.adapt V hv, allowance⟩

/-- With these degree tests the actual display on the adapted matrices
still uses the original four block tapes. -/
def raw_adapt (Q : BlockBases (systems W h d R I X O)) (moving : W.α → ℝ) (allowance : ℝ)
    {U V : Matrix (ListIndex (systems W h d R I X O).shape)
      (ListIndex (systems W h d R I X O).shape) ℂ} (hu : IsUnit U) (hv : IsUnit V)
    (hu' : ShiftGE Q.first.degree Q.first.degree 0 U)
    (hv' : ShiftGE Q.second.degree Q.second.degree 0 V) :
    RawBlocks (Q.adapt moving allowance hu hv) :=
  raw (Q := Q) (presents_of_degrees rfl rfl (Q.first.adapt_respects hu hu')
    (Q.second.adapt_respects hv hv'))

/-- Return the identities needed at transfer directly on the selected
display. The moving twist is still present on every moving column. -/
theorem Presents.display (hQ : Q.Presents M) {b : CentralBand} (c : WireSide W h d R b)
    {H : Ranks.Hodge h d R} (A : HodgeData (systems W h d R I X O).shape H)
    (energy : ℝ) (w : ℕ) :
    let Z := systems W h d R I X O
    let D := c.display A energy w M
    uncut Z D.active = ModuleFlag.plus Q.moving.tape Q.scalar.tape ∧
    uncut Z D.dormant = ModuleFlag.plus Q.dormantMoving.tape Q.dormantScalar.tape ∧
    D.marker ∘ listOrder Z =
      Sum.elim (twistMarker R energy M.moving) (longScalarMarker A energy) :=
  (raw hQ).display c A energy w

end BlockBases
end WireSide

variable {W I X O : FI} {h d R : ℕ} {b : CentralBand}
  {c a : WireSide W h d R b} {B : Scales.Band} {energy : ℝ} {w u : ℕ}
  {z : LiftMatrices W I X O h d R}

/-- Keep both full decompositions with the centre data of this very lift.
The two displays, ordinary embedding and locations are unchanged. -/
def LiftMatrices.CentresAt.ofBlockBases (p : z.CentresAt c a B energy w u)
    {M A : WireSide.BlockBases (systems W h d R I X O)}
    (hm : M.Presents z.common) (ha : A.Presents z.arc) :
    z.Nomination c a B energy w u :=
  ⟨p, WireSide.BlockBases.raw hm, WireSide.BlockBases.raw ha⟩

end
end SectionConjecture.LogBound.JointPlan.Centres
