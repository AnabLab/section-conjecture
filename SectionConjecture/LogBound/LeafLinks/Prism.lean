import SectionConjecture.LogBound.FullRows.EvaluatedPerm
import SectionConjecture.LogBound.FullRows.LeafSeries

/-!
# The Fourier change at one prescribed cusp branch

Trwindow.tex 209–221, trmean.tex 53–58, addendum W1 and W5. Hold the chosen
cusp argument fixed as the sampling angle runs around the full belt. The
singleton branch of the Fourier pump gives the DFT of this one row of blocks.
The input unit may be written in its own coordinates. Reindex the padded
output to the actual ports of the bank.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open Filter Matrix OAI.Analysis.MatrixNorm
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds.FourierGates
open Schanuel Presentation Circuit Window VolumeComparison Groups
open scoped Kronecker

section Single

variable {X Y A B : Type} (n : ℕ)

/-- Insert the unique branch and transport the coordinates of a sample. -/
def singleHub (r : X ≃ Y) : Fin n × X ≃ Pump.Hub n 1 Y :=
  (Equiv.refl _).prodCongr (r.trans (Equiv.uniqueProd Y (Fin 1)).symm)

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (r : X ≃ Y)

/-- At one prescribed branch, the two block diagonals in the prism
reduce to the single block diagonal in sample order. -/
theorem single_prism (M : Fin n → Fin 1 → Matrix Y Y ℂ) :
    (Pump.prism M).submatrix (singleHub n r) (singleHub n r) =
      (dft n ⊗ₖ 1) * rowBlockDiagonal (fun j => (M j 0).submatrix r r) * ((dft n)ᴴ ⊗ₖ 1) := by
  have scalar (D : Matrix (Fin n) (Fin n) ℂ) :
      (D ⊗ₖ (1 : Matrix (Fin 1 × Y) (Fin 1 × Y) ℂ)).submatrix
        (singleHub n r) (singleHub n r) = D ⊗ₖ 1 := by
    ext ⟨j,x⟩ ⟨k,y⟩
    simp [singleHub, Matrix.one_apply]
  have blocks : (rowBlockDiagonal fun j => rowBlockDiagonal (M j)).submatrix
      (singleHub n r) (singleHub n r) = rowBlockDiagonal fun j => (M j 0).submatrix r r := by
    ext ⟨j,x⟩ ⟨k,y⟩
    simp [singleHub, rowBlockDiagonal_apply, Subsingleton.elim (default : Fin 1) 0]
  rw [Pump.prism, ← submatrix_mul_equiv _ _ _ (singleHub n r),
    ← submatrix_mul_equiv _ _ _ (singleHub n r), scalar, scalar, blocks]

variable {J K : Type} [Field K] (js jc : J) [NeZero n]

/-- The series argument at sample `j`. The auxiliary branch coordinate
has order one in the pump, regardless of the cusp root order in the series. -/
def samplePort [DecidableEq J] (p : Port J K .arch) (j : Fin n) : Port J K .arch :=
  ⟨p.σ, FourierPump.read js jc 1 p.z j (0 : Fin 1)⟩

omit [NeZero n] in
/-- In the two variables of a marked sample, the first angle rotates while
the other angle stays at the prescribed value. -/
theorem samplePort_tinted (σ : K →+* ℂ) (e : Bool → ℕ+) (S : Bool → ℝ)
    {θ θ' : Bool → Circle} (j : Fin n)
    (hs : θ' true = θ true * Window.sample j) (hc : θ' false = θ false) :
    samplePort n true false (Port.tinted σ e S θ) j = Port.tinted σ e S θ' := by
  refine congrArg (Port.mk (f := .arch) σ) ?_
  change FourierPump.read true false 1 (Puiseux.tint e S θ) j (0 : Fin 1) = Puiseux.tint e S θ'
  funext a
  cases a <;> simp [FourierPump.read, Puiseux.tint, hs, hc, mul_assoc]

variable [Fintype J]

/-- Evaluate the pump under the chosen numbering of each sample.
The forward DFT acts on the left and its adjoint on the right. -/
theorem single_pump_eval [DecidableEq J] (h : js ≠ jc) (p : Port J K .arch)
    (U : Air J K Y) (ha : p.Absolute U.val) :
    (p.evalM (FourierPump.pumpU js jc 1 n 1 IsPrimitiveRoot.one U).val).submatrix
      (singleHub n r) (singleHub n r) =
    (dft n ⊗ₖ 1) * rowBlockDiagonal (fun j =>
      ((samplePort n js jc p j).evalM U.val).submatrix r r) * ((dft n)ᴴ ⊗ₖ 1) := by
  change (Puiseux.evalM p.σ p.z (FourierPump.pump js jc 1 n 1 U.val)).submatrix _ _ = _
  rw [FourierPump.pump_eval js jc 1 p.σ p.z U.val IsPrimitiveRoot.one h ha, single_prism, map_one]
  rfl

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The raw port order, from the belt and padded template to the hub with
its extra register on the right. -/
def singleOrder (A : Type) (r : X ≃ Y) :
    Fin n × (X × A) ≃ Pump.Hub n 1 Y × A :=
  (Equiv.prodAssoc _ _ _).symm.trans ((singleHub n r).prodCongr (Equiv.refl _))

/-- Store the one-branch pump with the identity on the added register,
in any numbering of the full ports. -/
def paddedPump (rel : Fin n × (X × A) ≃ B) (U : Air J K Y) : Air J K B :=
  glReindex ((singleOrder n A r).symm.trans rel)
    (glTens (FourierPump.pumpU js jc 1 n 1 IsPrimitiveRoot.one U, (1 : Air J K A)))

omit [Fintype X] [DecidableEq X] in
/-- Both matrices of the stored unit converge absolutely at the same port
as the corresponding matrices of the single-sample unit. -/
theorem paddedPump_absolute (rel : Fin n × (X × A) ≃ B)
    (p : Port J K .arch) (U : Air J K Y) (ha : p.Absolute U.val ∧ p.Absolute U.inv) :
    p.Absolute (paddedPump n r js jc rel U).val ∧ p.Absolute (paddedPump n r js jc rel U).inv := by
  have H : FullRows.AbsoluteGate p.σ p.z U := ha
  exact ((H.pump js jc 1 n 1 IsPrimitiveRoot.one).kron .one).reindex
    ((singleOrder n A r).symm.trans rel)

omit [Fintype X] [DecidableEq X] in
private theorem paddedPump_submatrix (rel : Fin n × (X × A) ≃ B)
    (p : Port J K .arch) (U : Air J K Y) :
    (p.evalM (paddedPump n r js jc rel U).val).submatrix rel rel =
      (p.evalM (glTens (FourierPump.pumpU js jc 1 n 1 IsPrimitiveRoot.one U,
        (1 : Air J K A))).val).submatrix (singleOrder n A r) (singleOrder n A r) := by
  rw [paddedPump, glReindex_val, Port.evalM_reindex]
  ext i j
  simp [Matrix.reindex_apply]

omit [Fintype J] [Fintype X] [DecidableEq X] in
/-- Over the algebraic numbers the stored pump is the standard full-row
leaf with identity output permutation. The digit preparation is separate. -/
theorem paddedPump_eq_leafGate (rel : Fin n × (X × A) ≃ B)
    (φ : K →+* qbar) (U : Air J qbar Y) :
    paddedPump n r js jc rel U =
      FullRows.leafGate js jc n 1 φ IsPrimitiveRoot.one
        ((singleOrder n A r).symm.trans rel) 1 U := by
  rw [FullRows.leafGate, map_one, one_mul]
  apply Units.ext
  simp only [paddedPump, glReindex_val, glTens_val, FourierPump.pumpU_val, map_one]

end Single

variable {ι J K : Type} [Fintype J] [DecidableEq J] [Field K] {W : Env ι}
    (n : ι → ℕ) [∀ i, NeZero (n i)] {X A : ThermalReg W.thermalScale}
    {Y B : ι → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (r : ∀ i, X i ≃ Y i) {js jc : J} (h : js ≠ jc)
    (p : ι → Port J K .arch) (U : ∀ i, Air J K (Y i))
    (g : rackP n ◇ X ⇝ rackP n ◇ X)

include h in
/-- The matrix identity of `ArchLeaves.eval` for a row of sampled units.
At page `i`, number the samples by `Fin (n i)` and put the identity on
the padding `A i`. Use the same port equivalence on the two sides. -/
theorem paddedPump_eval (rel : ∀ i, Fin (n i) × (X i × A i) ≃ B i)
    (ha : ∀ᶠ i in W.U, (p i).Absolute (U i).val)
    (hg : ∀ᶠ i in W.U, g.mat i = rowBlockDiagonal fun j : Fin (n i) =>
      ((samplePort (n i) js jc (p i) j).evalM (U i).val).submatrix (r i) (r i)) :
    ∀ᶠ i in W.U,
      (invG assocG ⨟ ((invG (dftGate n ⨷ idG) ⨟ g ⨟ (dftGate n ⨷ idG)) ⨷ idG) ⨟ assocG :
        rackP n ◇ (X ◇ A) ⇝ _).mat i =
        ((p i).evalM (paddedPump (n i) (r i) js jc (rel i) (U i)).val).submatrix
          (rel i) (rel i) := by
  let V := fun i => FourierPump.pumpU js jc 1 (n i) 1 IsPrimitiveRoot.one (U i)
  let D : rackP n ◇ X ⇝ rackP n ◇ X := dftGate n ⨷ idG
  have ab : ∀ᶠ i in W.U, (p i).Absolute (V i).val :=
    ha.mono fun i hi => FourierPump.absolute_pump js jc 1 (n i) 1
      (p i).σ (p i).z (U i).val IsPrimitiveRoot.one hi
  have ev : ∀ᶠ i in W.U, (invG D ⨟ g ⨟ D).mat i =
      ((p i).evalM (V i).val).submatrix (singleHub (n i) (r i)) (singleHub (n i) (r i)) := by
    filter_upwards [ha, hg] with i hi he
    rw [he]
    exact (single_pump_eval (n i) (r i) js jc h (p i) (U i) hi).symm
  have ext := FullRows.evaluated_extend (W := W) (Z := rackP n) (X := X) (Y := A)
    (U := invG D ⨟ g ⨟ D) p (fun i => singleHub (n i) (r i)) V ab ev
  filter_upwards [ext] with i hi
  rw [paddedPump_submatrix]
  exact hi

end
end SectionConjecture.LogBound.LeafLinks
