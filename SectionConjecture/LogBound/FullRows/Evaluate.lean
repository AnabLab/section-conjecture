import SectionConjecture.LogBound.FullRows.Row
import SectionConjecture.LogBound.Pivot.MapFrame
import SectionConjecture.LogBound.ValuedStack.Window
import SectionConjecture.LogBound.Scored.Plain

/-!
# The negative full row at a point is the internal row of the readings

Lemma 22.2 (`lem:pivot`) and (22.3), at a sample. The negative row of a marked full row
(`FullRows.row … false`) and the internal program of a window of the readings
(`Stack.Window.internalₚ`) are both the internal row of a gated frame with the same scalar
pivot minor, compiled once over `ℚ`, and the same two fills. They differ in the ring of blocks:
Puiseux series on the ports of the modem for the row, complex matrices on the wire rows for the
window.

Take a commutative ring `S` of series with an inclusion `ι` into the Puiseux series (for
example the series that converge absolutely at the point, `absoluteRing`) and an evaluation
`φ : S →+* ℂ`, and a homomorphism `Φ` of the block rings over `φ` that also relabels the ports
by the rows of the wire, `Φ N x y = φ (N (r x) (r y))`. If the leaf gates and the fills of the
row are the images under `ι` of gates and fills over `S`, and those of the window are their
images under `Φ`, then the frame changes scalars along `ι` and along `Φ` (`Pivot.Frame.gated_map`)
and so does its internal row (`Pivot.Frame.map_internal`). With a plain wire (`Scored.Wire.Plain`)
the blocks of the internal program of the window are the scaled evaluated blocks of the negative
row (`internalₚ_A_apply`). This is the block identity asked by
`ValuedOutput.program_volₚ_eq_limit_of_scored`, with the scalars `scoresₚ` of the window.

* `frameOver`, `fillsOver`: the frame and the fills of the full row over any ring of blocks;
  `frame_eq`, `fills_eq`: over the Puiseux series they are `frame` and `fills`.
* `frameOver_map`, `fillsOver_map`: changes of scalars.
* `minor_eq`, `stackFills_eq`: the frame and the fills of a window are `frameOver` and
  `fillsOver` of its gates and projections.
* `row_false_block_map`: the negative row of the images of gates over `S`.
* `internalₚ_A`, `internalₚ_A_apply`: the internal program of the window of the evaluated gates.
-/

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation Schanuel.Pairing Pivot Matrix
open scoped Classical

variable {α : Type} {u v : Term α}

section Over

variable {P P' S S' : Type} [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
  [CommRing S] [CommRing S']

/-- The leaf gates of the full row over any ring of blocks. -/
def leafGatesOver (gate : α → (Matrix P P S)ˣ) : Cols u v → (Matrix P P S)ˣ :=
  Sum.elim (fun l => gate ((Branch.compile u).label l).1)
    (fun l => gate ((Branch.compile v).label l).1)

variable (u v) in
/-- The gated frame of the full row over any ring of blocks. -/
def frameOver (ψ : ℚ →+* S) (gate : α → (Matrix P P S)ˣ) :
    Frame (Matrix P P S) (Rows u v) (Cols u v) :=
  (((Branch.compile u).operands (Branch.compile v)).map ψ).gated (leafGatesOver gate)

variable (u v) in
/-- The two fills of the full row over any ring of blocks. -/
def fillsOver (f₁ f₂ : Matrix P P S) : Matrix (Rows u v) Fills (Matrix P P S) :=
  Matrix.of fun r b =>
    match r, b with
    | .inl none, false => f₁
    | .inr none, true => f₂
    | _, _ => 0

/-- **Changes of scalars of the frame.** A homomorphism `Ψ` of the block rings over `f`, carrying
scalar blocks to scalar blocks, carries the frame of the gates to the frame of their images. -/
theorem frameOver_map (f : S →+* S') (Ψ : Matrix P P S →+* Matrix P' P' S')
    (hΨ : ∀ k, Ψ (Matrix.scalar P k) = Matrix.scalar P' (f k)) (ψ : ℚ →+* S) (ψ' : ℚ →+* S')
    (gate : α → (Matrix P P S)ˣ) :
    (frameOver u v ψ gate).map Ψ =
      frameOver u v ψ' fun a => Units.map Ψ.toMonoidHom (gate a) := by
  unfold frameOver
  rw [Frame.gated_map _ _ f Ψ hΨ, Frame.map_map, Subsingleton.elim (f.comp ψ) ψ']
  congr 1
  funext l
  cases l <;> rfl

/-- Changes of scalars of the fills. -/
theorem fillsOver_map (Ψ : Matrix P P S →+* Matrix P' P' S') (f₁ f₂ : Matrix P P S) :
    (fillsOver u v f₁ f₂).map Ψ = fillsOver u v (Ψ f₁) (Ψ f₂) := by
  ext r b : 2
  rcases r with (_ | _) | (_ | _) <;> cases b <;> simp [fillsOver]

end Over

section Puiseux

variable {M : PortLayout} {L K : Type} [Field K] [CharZero K]

/-- Over the Puiseux series, `frameOver` is the frame of the full row. -/
theorem frame_eq (gate : α → (Block M L K)ˣ) :
    frame u v gate = frameOver u v (algebraMap ℚ (Puiseux L K)) gate := rfl

omit [CharZero K] in
/-- Over the Puiseux series, `fillsOver` are the fills of the full row. -/
theorem fills_eq (fill₁ fill₂ : Block M L K) : fills u v fill₁ fill₂ = fillsOver u v fill₁ fill₂ :=
  rfl

variable {S : Type} [CommRing S] (ι : S →+* Puiseux L K)

omit [CharZero K] in
theorem mapMatrix_scalar (k : S) :
    ι.mapMatrix (Matrix.scalar M.port k) = Matrix.scalar M.port (ι k) := by
  ext x y
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite ι]

/-- **The negative row of the images of gates over `S`** is the image of the internal row of the
frame over `S`. -/
theorem row_false_block_map (ψ : ℚ →+* S) (gate : α → (Matrix M.port M.port S)ˣ)
    (f₁ f₂ : Matrix M.port M.port S) (L₁ L₂ : (Block M L K)ˣ) (qProj : Block M L K)
    {Y : Finset ℝ} (hY : Y.Nonempty) (score : Cols u v ⊕ Fills → ℝ) (i : Rows u v)
    (c : Cols u v ⊕ Fills) :
    (row u v (fun a => Units.map ι.mapMatrix.toMonoidHom (gate a)) L₁ L₂ qProj (f₁.map ι)
        (f₂.map ι) false hY score).block i c =
      ((frameOver u v ψ gate).internal (fillsOver u v f₁ f₂) i c).map ι := by
  simp only [row, shearOf, Bool.false_eq_true, ↓reduceIte, test_block, Frame.minus]
  rw [frame_eq, fills_eq, ← frameOver_map ι ι.mapMatrix (mapMatrix_scalar ι) ψ,
    show f₁.map ι = ι.mapMatrix f₁ from rfl, show f₂.map ι = ι.mapMatrix f₂ from rfl,
    ← fillsOver_map, Frame.map_internal]
  rfl

end Puiseux

section Window

variable {X : Type} [Fintype X] [DecidableEq X] {B : Scored.Bank X} {t : ℝ}

/-- The frame of a window is the frame of the full row of its gates. -/
theorem minor_eq (T : Stack.Window B t (Branch.compile u) (Branch.compile v)) :
    T.minor = frameOver u v (Rat.castHom ℂ) T.V := by
  unfold Stack.Window.minor Stack.embedded frameOver
  congr 1
  funext l
  cases l <;> rfl

/-- The fills of a window are the fills of the full row of its projections. -/
theorem stackFills_eq (T : Stack.Window B t (Branch.compile u) (Branch.compile v)) :
    Stack.fills (Stack.index (Branch.compile u) (Branch.compile v)) T.P =
      fillsOver u v (T.P false) (T.P true) := by
  ext r b : 2
  rcases r with (_ | _) | (_ | _) <;> cases b <;> rfl

variable [PadicSchanuel.LocalWeights.HasFullValueGroup]
  {S : Type} [CommRing S] (Φ : Matrix B.Leg B.Leg S →+* Matrix X X ℂ) (φ : S →+* ℂ)
  (hΦ : ∀ k, Φ (Matrix.scalar B.Leg k) = Matrix.scalar X (φ k)) (ψ : ℚ →+* S)
  (gate : α → (Matrix B.Leg B.Leg S)ˣ) (f₁ f₂ : Matrix B.Leg B.Leg S)

include hΦ in
/-- **The internal program of the window of the evaluated gates.** If the gates and projections
of a window are the images under `Φ` of gates and fills over `S`, its internal program is the
image of the internal row of the frame over `S`, with the scores of the window. -/
theorem internalₚ_A (T : Stack.Window B t (Branch.compile u) (Branch.compile v))
    (hV : ∀ a, T.V a = Units.map Φ.toMonoidHom (gate a)) (hP₁ : T.P false = Φ f₁)
    (hP₂ : T.P true = Φ f₂) :
    T.internalₚ.A =
      Stack.block B T.scoresₚ (((frameOver u v ψ gate).internal (fillsOver u v f₁ f₂)).map Φ) := by
  unfold Stack.Window.internalₚ
  rw [Stack.negative, minor_eq, stackFills_eq, hP₁, hP₂, ← fillsOver_map,
    show T.V = fun a => Units.map Φ.toMonoidHom (gate a) from funext hV,
    ← frameOver_map φ Φ hΦ ψ, Frame.map_internal]

include hΦ in
/-- **The block identity.** With a plain wire (`Scored.Wire.Plain B.W r`) and `Φ` the
evaluation `φ` followed by the relabelling of the ports by `r`, every entry of the internal
program of the window is the score of its column times the entry of the evaluated block of the
negative row of the images under `ι` of the same gates and fills, at the relabelled row. -/
theorem internalₚ_A_apply {L K : Type} [Field K] [CharZero K] [Fintype L] (ψ : ℚ →+* S)
    (ι : S →+* Puiseux L K) {box : DenseValueField} {Y : Finset ℝ} (hY : Y.Nonempty)
    (p : Port L K (.frost box)) (hφ : ∀ N : Matrix B.Leg B.Leg S, p.evalM (N.map ι) = N.map φ)
    (r : X ≃ B.Leg) (hW : B.W.Plain r) (hΦr : ∀ N x y, Φ N x y = φ (N (r x) (r y)))
    (T : Stack.Window B t (Branch.compile u) (Branch.compile v))
    (hV : ∀ a, T.V a = Units.map Φ.toMonoidHom (gate a)) (hP₁ : T.P false = Φ f₁)
    (hP₂ : T.P true = Φ f₂) (L₁ L₂ : (Block B.W.gen.portLayout L K)ˣ)
    (qProj : Block B.W.gen.portLayout L K) (score : Cols u v ⊕ Fills → ℝ)
    (i : Rows u v) (c : Cols u v ⊕ Fills) (x : X) (q : B.Leg) :
    T.internalₚ.A i c x q = T.scoresₚ c *
      p.evalM ((row u v (M := B.W.gen.portLayout)
        (fun a => Units.map ι.mapMatrix.toMonoidHom (gate a)) L₁ L₂ qProj (f₁.map ι)
        (f₂.map ι) false hY score).block i c) (r x) q := by
  rw [internalₚ_A Φ φ hΦ ψ gate f₁ f₂ T hV hP₁ hP₂, row_false_block_map ι ψ, hφ]
  simp only [Stack.block, Matrix.map_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  rw [hW.mul_mat, hΦr, Equiv.apply_symm_apply]

end Window

end

end SectionConjecture.LogBound.FullRows
