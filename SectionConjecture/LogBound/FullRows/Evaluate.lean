import SectionConjecture.LogBound.FullRows.Row
import SectionConjecture.LogBound.Pivot.MapFrame
import SectionConjecture.LogBound.ValuedStack.Window
import SectionConjecture.LogBound.Scored.Plain
import SectionConjecture.LogBound.ValuedOutput.TestBank
import SectionConjecture.LogBound.SignalTerms.Rows
import SectionConjecture.LogBound.FullRows.ColumnScores
import SectionConjecture.LogBound.ValuedWindow.Price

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
the blocks of the negative program of the evaluated gates are the scaled evaluated blocks of the
negative row (`program_A_apply`). This is the block identity asked by
`ValuedOutput.program_volₚ_eq_limit_of_scored`.

At a receiver, `S` is the series converging absolutely in `ℂ_[p]` at the embedded tuple, which
the frozen port evaluates through `ℂ_[p]` (`frozen_evalM`). The internal program of a window of
evaluated gates then has the hub volume of the receiver row of the negative full row
(`internalₚ_volₚ_eq_limit`), with exact scores (`scored_scoresₚ`). A struck window lives over the
bumped second operand, whose compiled branch only has its scores shifted (`compile_bump`). Its
frame and fills are those of the unstruck row, so it gives the receiver row of the unstruck full
row with the canonical scores `canonicalScore u v q C₁ C₂` (`struck_volₚ_eq_limit`).

* `frameOver`, `fillsOver`: the frame and the fills of the full row over any ring of blocks;
  `frame_eq`, `fills_eq`: over the Puiseux series they are `frame` and `fills`.
* `frameOver_map`, `fillsOver_map`: changes of scalars.
* `minor_eq`, `stackFills_eq` (and `_scores_eq` for struck windows): the frame and the fills of a
  window are `frameOver` and `fillsOver` of its gates and projections.
* `row_false_block_map`: the negative row of the images of gates over `S`.
* `evalProgram`, `program_A`, `program_A_apply`: the negative program of the evaluated gates.
* `internalₚ_eq`, `internalₚ_scores_eq`: the internal program of a window of evaluated gates.
* `relabel`, `frozen_evalM`, `program_volₚ_eq_limit`, `internalₚ_volₚ_eq_limit`,
  `struck_volₚ_eq_limit`: the receiver row at a point of the common torus.
* `minus_eq_limit`: the negative reading `ValuedWindow.Reading.minus` at one window, which is
  what `ValuedWindow.Samples` and `ValuedWindow.Rows.negative` see.
* `liftM`, `liftUnit`, `frozen_submatrix`, `minus_eq_limit_of_absolute`: the same for the leaf
  gates and fills of a full row over the Puiseux series, when they and the inverse gates converge
  absolutely at the embedded tuple and the window carries their frozen evaluations.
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

section Strike

/-- Dilating by `1` changes nothing. -/
theorem dilate_one (v : Term α) : SignalTerms.dilate 1 v = v := by
  induction v <;> simp only [SignalTerms.dilate, one_mul, *]

/-- **A strike only moves the scores.** The compiled branch of a bumped term is the compiled
branch of the term with all scores shifted (`SignalTerms.strike` at scale `1`). -/
theorem compile_bump (v : Term α) (q : ℝ) :
    Branch.compile (v.bump q) = SignalTerms.scores 1 q (Branch.compile v) := by
  simpa only [dilate_one, one_mul] using SignalTerms.strike 1 q v

end Strike

section Window

variable {X : Type} [Fintype X] [DecidableEq X] {B : Scored.Bank X} {t : ℝ}

/-- The frame of a window is the frame of the full row of its gates. -/
theorem minor_eq (T : Stack.Window B t (Branch.compile u) (Branch.compile v)) :
    T.minor = frameOver u v (Rat.castHom ℂ) T.V := by
  unfold Stack.Window.minor Stack.embedded frameOver
  congr 1
  funext l
  cases l <;> rfl

/-- The same for a window over the second operand with shifted scores (a struck window,
`compile_bump`): the frame reads only the atoms of the labels. -/
theorem minor_scores_eq (R q : ℝ)
    (T : Stack.Window B t (Branch.compile u) (SignalTerms.scores R q (Branch.compile v))) :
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

/-- The same for a window over the second operand with shifted scores. -/
theorem stackFills_scores_eq (R q : ℝ)
    (T : Stack.Window B t (Branch.compile u) (SignalTerms.scores R q (Branch.compile v))) :
    Stack.fills (Stack.index (Branch.compile u) (SignalTerms.scores R q (Branch.compile v))) T.P =
      fillsOver u v (T.P false) (T.P true) := by
  ext r b : 2
  rcases r with (_ | _) | (_ | _) <;> cases b <;> rfl

variable {S : Type} [CommRing S] (Φ : Matrix B.Leg B.Leg S →+* Matrix X X ℂ) (φ : S →+* ℂ)
  (hΦ : ∀ k, Φ (Matrix.scalar B.Leg k) = Matrix.scalar X (φ k)) (ψ : ℚ →+* S)
  (gate : α → (Matrix B.Leg B.Leg S)ˣ) (f₁ f₂ : Matrix B.Leg B.Leg S)

variable (u v) in
/-- The negative program, with column scalars `s`, of the full row of the images under `Φ` of
gates and fills over `S`. -/
abbrev evalProgram (s : Cols u v ⊕ Fills → ℂ) (hs : ∀ j, s j ≠ 0) :
    Scored.Program B (Rows u v) (Cols u v ⊕ Fills) :=
  Stack.program B (frameOver u v (Rat.castHom ℂ) fun a => Units.map Φ.toMonoidHom (gate a)) 1 1
    (fillsOver u v (Φ f₁) (Φ f₂)) s hs

include hΦ in
/-- **The negative program of the evaluated gates.** It is the image under `Φ` of the internal
row of the frame over `S`, scaled by `s`. -/
theorem program_A (s : Cols u v ⊕ Fills → ℂ) (hs : ∀ j, s j ≠ 0) :
    (evalProgram u v Φ gate f₁ f₂ s hs).A =
      Stack.block B s (((frameOver u v ψ gate).internal (fillsOver u v f₁ f₂)).map Φ) := by
  unfold evalProgram
  rw [Stack.negative, ← fillsOver_map, ← frameOver_map φ Φ hΦ ψ, Frame.map_internal]

variable [PadicSchanuel.LocalWeights.HasFullValueGroup]

include hΦ in
/-- **The block identity.** With a plain wire (`Scored.Wire.Plain B.W r`) and `Φ` the
evaluation `φ` followed by the relabelling of the ports by `r`, every entry of the negative
program of the evaluated gates with column scalars `s` is the scalar of its column times the
entry of the evaluated block of the negative row of the images under `ι` of the same gates and
fills, at the relabelled row. -/
theorem program_A_apply {L K : Type} [Field K] [CharZero K] [Fintype L] (ψ : ℚ →+* S)
    (ι : S →+* Puiseux L K) {box : DenseValueField} {Y : Finset ℝ} (hY : Y.Nonempty)
    (p : Port L K (.frost box)) (hφ : ∀ N : Matrix B.Leg B.Leg S, p.evalM (N.map ι) = N.map φ)
    (r : X ≃ B.Leg) (hW : B.W.Plain r) (hΦr : ∀ N x y, Φ N x y = φ (N (r x) (r y)))
    (s : Cols u v ⊕ Fills → ℂ) (hs : ∀ j, s j ≠ 0) (L₁ L₂ : (Block B.W.gen.portLayout L K)ˣ)
    (qProj : Block B.W.gen.portLayout L K) (score : Cols u v ⊕ Fills → ℝ)
    (i : Rows u v) (c : Cols u v ⊕ Fills) (x : X) (q : B.Leg) :
    (evalProgram u v Φ gate f₁ f₂ s hs).A i c x q =
      s c * p.evalM ((row u v (M := B.W.gen.portLayout)
        (fun a => Units.map ι.mapMatrix.toMonoidHom (gate a)) L₁ L₂ qProj (f₁.map ι)
        (f₂.map ι) false hY score).block i c) (r x) q := by
  rw [program_A Φ φ hΦ ψ gate f₁ f₂ s hs, row_false_block_map ι ψ, hφ]
  simp only [Stack.block, Matrix.map_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  rw [hW.mul_mat, hΦr, Equiv.apply_symm_apply]

/-- **The scores of a window are exact.** At the window's own `t ≠ 0`, the valued scores of the
window realize exactly the scores of any test whose scores are the labels and floors of the
window. -/
theorem scored_scoresₚ {A C : Branch α} (T : Stack.Window B t A C) (ht : t ≠ 0)
    (box : DenseValueField) {M : PortLayout} {Y : Finset ℝ} {Q J K : Type} [Field K]
    (T' : VolumeComparison.Test M Y Q (Stack.Window.Cols A C) J K)
    (hs : ∀ c, T'.score c = Sum.elim (fun k => (Stack.Window.labels A C k).2) T.floor c) :
    T'.Scored (.frost box) t 0 T.scoresₚ where
  nonzero := T.scores_neₚ
  bound c := by
    change |t * Real.log (PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν
      (T.scoresₚ c)) - T'.score c| ≤ 0
    rw [Stack.Window.scoresₚ, PadicSchanuel.LocalWeights.HasFullValueGroup.ν_exp, Real.log_exp,
      mul_div_cancel₀ _ ht, hs, sub_self, abs_zero]

/-- **The internal program of a window of evaluated gates** is the negative program of the
evaluated gates and fills, with the scores of the window. -/
theorem internalₚ_eq (T : Stack.Window B t (Branch.compile u) (Branch.compile v))
    (hV : ∀ a, T.V a = Units.map Φ.toMonoidHom (gate a)) (hP₁ : T.P false = Φ f₁)
    (hP₂ : T.P true = Φ f₂) :
    T.internalₚ = evalProgram u v Φ gate f₁ f₂ T.scoresₚ T.scores_neₚ := by
  unfold Stack.Window.internalₚ evalProgram
  rw [minor_eq, stackFills_eq, hP₁, hP₂,
    show T.V = fun a => Units.map Φ.toMonoidHom (gate a) from funext hV]

/-- The same for a window over the second operand with shifted scores (a struck window). Its
frame and fills are those of the unstruck full row; only its scores move. -/
theorem internalₚ_scores_eq (R q : ℝ)
    (T : Stack.Window B t (Branch.compile u) (SignalTerms.scores R q (Branch.compile v)))
    (hV : ∀ a, T.V a = Units.map Φ.toMonoidHom (gate a)) (hP₁ : T.P false = Φ f₁)
    (hP₂ : T.P true = Φ f₂) :
    T.internalₚ = evalProgram u v Φ gate f₁ f₂ T.scoresₚ T.scores_neₚ := by
  unfold Stack.Window.internalₚ evalProgram
  rw [minor_scores_eq, stackFills_scores_eq, hP₁, hP₂,
    show T.V = fun a => Units.map Φ.toMonoidHom (gate a) from funext hV]
  rfl

end Window

section Frozen

open PadicSchanuel.LocalWeights

variable {X : Type} [Fintype X] [DecidableEq X] {P : Type} [Fintype P] [DecidableEq P]
  {S : Type} [CommRing S]

/-- Evaluation by `φ`, followed by the relabelling of the ports by `r`. -/
def relabel (φ : S →+* ℂ) (r : X ≃ P) : Matrix P P S →+* Matrix X X ℂ :=
  (Matrix.reindexRingEquiv ℂ r.symm).toRingHom.comp φ.mapMatrix

theorem relabel_apply (φ : S →+* ℂ) (r : X ≃ P) (N : Matrix P P S) (x y : X) :
    relabel φ r N x y = φ (N (r x) (r y)) :=
  rfl

theorem relabel_scalar (φ : S →+* ℂ) (r : X ≃ P) (k : S) :
    relabel φ r (Matrix.scalar P k) = Matrix.scalar X (φ k) := by
  ext x y
  rw [relabel_apply]
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply, r.apply_eq_iff_eq]
  split_ifs <;> simp

variable [HasFullValueGroup] {p : ℕ} [Fact p.Prime] {J K : Type} [Field K] [Fintype J]

/-- The rationals, as series converging absolutely at `y`. -/
def ratAt (σ : K →+* ℂ_[p]) (y : J → ℂ_[p]) [CharZero K] : ℚ →+* absoluteRing σ y :=
  (HahnSeries.C.codRestrict (absoluteRing σ y) fun c => absolute_C c).comp (algebraMap ℚ K)

/-- **The frozen port evaluates through `ℂ_[p]`.** At the embedded tuple, a matrix of series
converging absolutely in `ℂ_[p]` evaluates to its image under the evaluation in `ℂ_[p]`
followed by the embedding into `ℂ` (`ReceiverRows.eval_glaze`). -/
theorem frozen_evalM (box : DenseValueField) (E : LocalPriceExtension p) (σ : K →+* ℂ_[p])
    (y : J → ℂ_[p]) {X' Y' : Type} (N : Matrix X' Y' (absoluteRing σ y)) :
    (Port.frozen box E σ fun j => glaze E (y j)).evalM (N.map (absoluteRing σ y).subtype) =
      N.map (E.ι.comp (evalRingHom σ y)) := by
  ext a b
  rw [Port.evalM_apply]
  change (WithAbs.equiv _) (eval ((glaze E).comp σ) (glaze E ∘ y) (N a b).val) =
    E.ι (eval σ y (N a b).val)
  rw [ReceiverRows.eval_glaze]
  rfl

omit [HasFullValueGroup] in
/-- A matrix of series converging absolutely at `y`, as a matrix over `absoluteRing σ y`. -/
def liftM {σ : K →+* ℂ_[p]} {y : J → ℂ_[p]} {X' Y' : Type} (N : Matrix X' Y' (Puiseux J K))
    (h : AbsoluteM σ y N) : Matrix X' Y' (absoluteRing σ y) :=
  Matrix.of fun i j => ⟨N i j, h i j⟩

omit [HasFullValueGroup] in
theorem liftM_map {σ : K →+* ℂ_[p]} {y : J → ℂ_[p]} {X' Y' : Type}
    (N : Matrix X' Y' (Puiseux J K)) (h : AbsoluteM σ y N) :
    (liftM N h).map (absoluteRing σ y).subtype = N :=
  rfl

omit [HasFullValueGroup] in
/-- A unit matrix of series converging absolutely at `y`, with its inverse, as a unit over
`absoluteRing σ y`. -/
def liftUnit {σ : K →+* ℂ_[p]} {y : J → ℂ_[p]} {X' : Type} [Fintype X'] [DecidableEq X']
    (G : (Matrix X' X' (Puiseux J K))ˣ) (h : AbsoluteM σ y G.val) (h' : AbsoluteM σ y G.inv) :
    (Matrix X' X' (absoluteRing σ y))ˣ where
  val := liftM G.val h
  inv := liftM G.inv h'
  val_inv := Matrix.map_injective (f := (absoluteRing σ y).subtype) Subtype.val_injective (by
    change (liftM G.val h * liftM G.inv h').map (absoluteRing σ y).subtype =
      (1 : Matrix X' X' (absoluteRing σ y)).map (absoluteRing σ y).subtype
    rw [Matrix.map_mul, liftM_map, liftM_map, G.val_inv,
      Matrix.map_one _ (map_zero _) (map_one _)])
  inv_val := Matrix.map_injective (f := (absoluteRing σ y).subtype) Subtype.val_injective (by
    change (liftM G.inv h' * liftM G.val h).map (absoluteRing σ y).subtype =
      (1 : Matrix X' X' (absoluteRing σ y)).map (absoluteRing σ y).subtype
    rw [Matrix.map_mul, liftM_map, liftM_map, G.inv_val,
      Matrix.map_one _ (map_zero _) (map_one _)])

/-- At the embedded tuple, the frozen evaluation of a matrix of series converging absolutely
there, relabelled along `r`, is `relabel` of its lift. -/
theorem frozen_submatrix (box : DenseValueField) (E : LocalPriceExtension p) (σ : K →+* ℂ_[p])
    (y : J → ℂ_[p]) {X' P' : Type} [Fintype X'] [DecidableEq X'] [Fintype P'] [DecidableEq P']
    (r : X' ≃ P') (N : Matrix P' P' (Puiseux J K)) (h : AbsoluteM σ y N) :
    ((Port.frozen box E σ fun j => glaze E (y j)).evalM N).submatrix r r =
      relabel (E.ι.comp (evalRingHom σ y)) r (liftM N h) := by
  ext x x'
  exact congrFun (congrFun (frozen_evalM box E σ y (liftM N h)) (r x)) (r x')

variable [CharZero K] {B : Scored.Bank X} {t θ : ℝ} {N' : ℕ} [Nonempty (Rows u v)]
  {box : DenseValueField}

/-- **One negative full row at a point of the common torus.** Take gates and fills over the
series converging absolutely at the embedded tuple `y = x · z_{slot}^{wind}`, evaluated and
relabelled along a plain wire. If the column scalars `s` and the port scalars `w` both realize
the scores of the negative full row of the same gates and fills exactly, then the negative
program of the evaluated gates with the scalars `s` has, at the lifted price and the east hub,
the hub volume at `z` of the receiver row of that full row. -/
theorem program_volₚ_eq_limit (hY : B.sites.Nonempty) (σ : K →+* ℂ_[p]) (x : J → ℂ_[p])
    (wind : J → ℕ) (slot : J → Fin N') (z : UnitGrid.Torus p N')
    (gate : α → (Matrix B.Leg B.Leg
      (absoluteRing σ fun j => x j * ReceiverRows.restrict slot z j ^ wind j))ˣ)
    (f₁ f₂ : Matrix B.Leg B.Leg
      (absoluteRing σ fun j => x j * ReceiverRows.restrict slot z j ^ wind j))
    (E : LocalPriceExtension p) (r : X ≃ B.Leg) (hW : B.W.Plain r)
    (s : Cols u v ⊕ Fills → ℂ) (hs : ∀ j, s j ≠ 0)
    (L₁ L₂ : (Block B.W.gen.portLayout J K)ˣ) (qProj : Block B.W.gen.portLayout J K)
    (score : Cols u v ⊕ Fills → ℝ) (y : B.sites) (w : Cols u v ⊕ Fills → ℂ_[p])
    (hw : ∀ c, w c ≠ 0) (P : NonarchimedeanPrice ℂ_[p] θ)
    (hsw : (row u v (M := B.W.gen.portLayout)
      (fun a => Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom (gate a)) L₁ L₂
      qProj (f₁.map (absoluteRing σ _).subtype) (f₂.map (absoluteRing σ _).subtype) false hY
      score).Scored (.frost box) θ 0 (E.ι ∘ w))
    (hss : (row u v (M := B.W.gen.portLayout)
      (fun a => Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom (gate a)) L₁ L₂
      qProj (f₁.map (absoluteRing σ _).subtype) (f₂.map (absoluteRing σ _).subtype) false hY
      score).Scored (.frost box) θ 0 s) :
    (evalProgram u v (relabel (E.ι.comp (evalRingHom σ _)) r) gate f₁ f₂ s hs).gen.volₚ
        ⟨θ, E.up P, .east⟩ =
      (ReceiverRows.row (row u v (M := B.W.gen.portLayout)
        (fun a => Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom (gate a)) L₁ L₂
        qProj (f₁.map (absoluteRing σ _).subtype) (f₂.map (absoluteRing σ _).subtype) false hY
        score) y σ w x wind slot hw P).limit z :=
  ValuedOutput.program_volₚ_eq_limit_of_scored B _ y σ w x wind slot hw P E z r _ s hsw hss
    fun i c x' q =>
      program_A_apply _ _ (relabel_scalar _ r) gate f₁ f₂ (ratAt σ _) _ hY _
        (frozen_evalM box E σ _) r hW (relabel_apply _ r) s hs L₁ L₂ qProj score i c x' q

/-- **One negative full row of the readings.** `program_volₚ_eq_limit` for the internal
program of a window whose gates and projections are the evaluated gates and fills, with its own
scores. -/
theorem internalₚ_volₚ_eq_limit (T : Stack.Window B t (Branch.compile u) (Branch.compile v))
    (hY : B.sites.Nonempty) (σ : K →+* ℂ_[p]) (x : J → ℂ_[p]) (wind : J → ℕ)
    (slot : J → Fin N') (z : UnitGrid.Torus p N')
    (gate : α → (Matrix B.Leg B.Leg
      (absoluteRing σ fun j => x j * ReceiverRows.restrict slot z j ^ wind j))ˣ)
    (f₁ f₂ : Matrix B.Leg B.Leg
      (absoluteRing σ fun j => x j * ReceiverRows.restrict slot z j ^ wind j))
    (E : LocalPriceExtension p) (r : X ≃ B.Leg) (hW : B.W.Plain r)
    (hV : ∀ a, T.V a = Units.map
      (relabel (E.ι.comp (evalRingHom σ _)) r).toMonoidHom (gate a))
    (hP₁ : T.P false = relabel (E.ι.comp (evalRingHom σ _)) r f₁)
    (hP₂ : T.P true = relabel (E.ι.comp (evalRingHom σ _)) r f₂)
    (L₁ L₂ : (Block B.W.gen.portLayout J K)ˣ) (qProj : Block B.W.gen.portLayout J K)
    (score : Cols u v ⊕ Fills → ℝ) (y : B.sites) (w : Cols u v ⊕ Fills → ℂ_[p])
    (hw : ∀ c, w c ≠ 0) (P : NonarchimedeanPrice ℂ_[p] θ)
    (hsw : (row u v (M := B.W.gen.portLayout)
      (fun a => Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom (gate a)) L₁ L₂
      qProj (f₁.map (absoluteRing σ _).subtype) (f₂.map (absoluteRing σ _).subtype) false hY
      score).Scored (.frost box) θ 0 (E.ι ∘ w))
    (hsw' : (row u v (M := B.W.gen.portLayout)
      (fun a => Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom (gate a)) L₁ L₂
      qProj (f₁.map (absoluteRing σ _).subtype) (f₂.map (absoluteRing σ _).subtype) false hY
      score).Scored (.frost box) θ 0 T.scoresₚ) :
    T.internalₚ.gen.volₚ ⟨θ, E.up P, .east⟩ =
      (ReceiverRows.row (row u v (M := B.W.gen.portLayout)
        (fun a => Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom (gate a)) L₁ L₂
        qProj (f₁.map (absoluteRing σ _).subtype) (f₂.map (absoluteRing σ _).subtype) false hY
        score) y σ w x wind slot hw P).limit z := by
  rw [internalₚ_eq _ gate f₁ f₂ T hV hP₁ hP₂]
  exact program_volₚ_eq_limit hY σ x wind slot z gate f₁ f₂ E r hW _ _ L₁ L₂ qProj score y w hw
    P hsw hsw'

/-- **One negative full row of the struck readings.** A window over the struck second operand
(its compiled branch is `compile v` with the scores shifted by `-q`, `compile_bump`) whose floors
are `C₁` and `C₂ - q` has the frame and fills of the unstruck full row, and its own scores
realize the canonical scores `canonicalScore u v q C₁ C₂` of the unstruck full row exactly. So
its internal program has, at the lifted price and the east hub, the hub volume at `z` of the
receiver row of the unstruck full row with the canonical scores. -/
theorem struck_volₚ_eq_limit (q C₁ C₂ : ℝ) {D : Branch α}
    (hD : D = SignalTerms.scores 1 (-q) (Branch.compile v))
    (T : Stack.Window B θ (Branch.compile u) D) (hθ : θ ≠ 0) (hC₁ : T.floor false = C₁)
    (hC₂ : T.floor true = C₂ - q) (hY : B.sites.Nonempty) (σ : K →+* ℂ_[p]) (x : J → ℂ_[p])
    (wind : J → ℕ) (slot : J → Fin N') (z : UnitGrid.Torus p N')
    (gate : α → (Matrix B.Leg B.Leg
      (absoluteRing σ fun j => x j * ReceiverRows.restrict slot z j ^ wind j))ˣ)
    (f₁ f₂ : Matrix B.Leg B.Leg
      (absoluteRing σ fun j => x j * ReceiverRows.restrict slot z j ^ wind j))
    (E : LocalPriceExtension p) (r : X ≃ B.Leg) (hW : B.W.Plain r)
    (hV : ∀ a, T.V a = Units.map
      (relabel (E.ι.comp (evalRingHom σ _)) r).toMonoidHom (gate a))
    (hP₁ : T.P false = relabel (E.ι.comp (evalRingHom σ _)) r f₁)
    (hP₂ : T.P true = relabel (E.ι.comp (evalRingHom σ _)) r f₂)
    (L₁ L₂ : (Block B.W.gen.portLayout J K)ˣ) (qProj : Block B.W.gen.portLayout J K)
    (y : B.sites) (w : Cols u v ⊕ Fills → ℂ_[p])
    (hw : ∀ c, w c ≠ 0) (P : NonarchimedeanPrice ℂ_[p] θ)
    (hsw : (row u v (M := B.W.gen.portLayout)
      (fun a => Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom (gate a)) L₁ L₂
      qProj (f₁.map (absoluteRing σ _).subtype) (f₂.map (absoluteRing σ _).subtype) false hY
      (canonicalScore u v q C₁ C₂)).Scored (.frost box) θ 0 (E.ι ∘ w)) :
    T.internalₚ.gen.volₚ ⟨θ, E.up P, .east⟩ =
      (ReceiverRows.row (row u v (M := B.W.gen.portLayout)
        (fun a => Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom (gate a)) L₁ L₂
        qProj (f₁.map (absoluteRing σ _).subtype) (f₂.map (absoluteRing σ _).subtype) false hY
        (canonicalScore u v q C₁ C₂)) y σ w x wind slot hw P).limit z := by
  subst hD
  have hss := scored_scoresₚ T hθ box (row u v (M := B.W.gen.portLayout)
      (fun a => Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom (gate a)) L₁ L₂
      qProj (f₁.map (absoluteRing σ _).subtype) (f₂.map (absoluteRing σ _).subtype) false hY
      (canonicalScore u v q C₁ C₂)) fun c => by
    rcases c with (l | l) | (_ | _)
    · rfl
    · change ((Branch.compile v).label l).2 - q = 1 * (((Branch.compile v).label l).2 + -q)
      ring
    · exact hC₁.symm
    · exact hC₂.symm
  rw [internalₚ_scores_eq _ gate f₁ f₂ 1 (-q) T hV hP₁ hP₂]
  exact program_volₚ_eq_limit hY σ x wind slot z gate f₁ f₂ E r hW _ _ L₁ L₂ qProj _ y w hw P
    hsw hss

/-- **The negative reading at one window is the receiver row of the unstruck full row.** The
negative price of a valued reading at the strike `q` and the window `k` (`Reading.minus`) is the
internal volume of the struck window. If that window's gates and projections are the evaluated
gates and fills and its floors are `C₁` and `C₂`, and if its price data are those of the lifted
price on the east side, then the reading is the hub volume at `z` of the receiver row of the
unstruck full row with the canonical scores `canonicalScore u v q C₁ C₂`. -/
theorem minus_eq_limit [ValuedLatticeLaws] {pr : ℝ} (a : ValuedWindow.Reading u v pr)
    (q C₁ C₂ : ℝ) (k : a.ι) (hθ : a.W.t k ≠ 0) (hC₁ : (a.S.T k).floor false = C₁)
    (hC₂ : (a.S.T k).floor true = C₂) (hY : (a.S.bank k).sites.Nonempty) (σ : K →+* ℂ_[p])
    (x : J → ℂ_[p]) (wind : J → ℕ) (slot : J → Fin N') (z : UnitGrid.Torus p N')
    (gate : α → (Matrix (a.S.bank k).Leg (a.S.bank k).Leg
      (absoluteRing σ fun j => x j * ReceiverRows.restrict slot z j ^ wind j))ˣ)
    (f₁ f₂ : Matrix (a.S.bank k).Leg (a.S.bank k).Leg
      (absoluteRing σ fun j => x j * ReceiverRows.restrict slot z j ^ wind j))
    (E : LocalPriceExtension p) (r : a.R k ≃ (a.S.bank k).Leg) (hW : (a.S.bank k).W.Plain r)
    (hV : ∀ b, (a.S.T k).V b = Units.map
      (relabel (E.ι.comp (evalRingHom σ _)) r).toMonoidHom (gate b))
    (hP₁ : (a.S.T k).P false = relabel (E.ι.comp (evalRingHom σ _)) r f₁)
    (hP₂ : (a.S.T k).P true = relabel (E.ι.comp (evalRingHom σ _)) r f₂)
    (L₁ L₂ : (Block (a.S.bank k).W.gen.portLayout J K)ˣ)
    (qProj : Block (a.S.bank k).W.gen.portLayout J K) (y : (a.S.bank k).sites)
    (w : Cols u v ⊕ Fills → ℂ_[p]) (hw : ∀ c, w c ≠ 0)
    (P : NonarchimedeanPrice ℂ_[p] (a.W.t k)) (hbell : a.W.bell k = ⟨a.W.t k, E.up P, .east⟩)
    (hsw : (row u v (M := (a.S.bank k).W.gen.portLayout)
      (fun b => Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom (gate b)) L₁ L₂
      qProj (f₁.map (absoluteRing σ _).subtype) (f₂.map (absoluteRing σ _).subtype) false hY
      (canonicalScore u v q C₁ C₂)).Scored (.frost box) (a.W.t k) 0 (E.ι ∘ w)) :
    a.minus q k =
      (ReceiverRows.row (row u v (M := (a.S.bank k).W.gen.portLayout)
        (fun b => Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom (gate b)) L₁ L₂
        qProj (f₁.map (absoluteRing σ _).subtype) (f₂.map (absoluteRing σ _).subtype) false hY
        (canonicalScore u v q C₁ C₂)) y σ w x wind slot hw P).limit z := by
  change ((ValuedWindow.strike a.S q).T k).internalₚ.gen.volₚ (a.W.bell k) = _
  rw [hbell]
  refine struck_volₚ_eq_limit q C₁ C₂ (compile_bump v (-q)) ((ValuedWindow.strike a.S q).T k) hθ
    hC₁ ?_ hY σ x wind slot z gate f₁ f₂ E r hW hV hP₁ hP₂ L₁ L₂ qProj y w hw P hsw
  change (a.S.T k).floor true + -q = C₂ - q
  rw [hC₂, sub_eq_add_neg]

/-- **The negative reading at one window is the receiver row of the negative marked row.**
`minus_eq_limit` for gates and fills over the Puiseux series themselves: if the leaf gates (with
their inverses) and the fills of a full row converge absolutely at the embedded tuple, and the
gates and projections of the window are their frozen evaluations relabelled along a plain wire,
then the negative reading at the window is the hub volume at `z` of the receiver row of that
negative full row with the canonical scores. -/
theorem minus_eq_limit_of_absolute [ValuedLatticeLaws] {pr : ℝ}
    (a : ValuedWindow.Reading u v pr) (q C₁ C₂ : ℝ) (k : a.ι) (hθ : a.W.t k ≠ 0)
    (hC₁ : (a.S.T k).floor false = C₁) (hC₂ : (a.S.T k).floor true = C₂)
    (hY : (a.S.bank k).sites.Nonempty) (σ : K →+* ℂ_[p]) (x : J → ℂ_[p]) (wind : J → ℕ)
    (slot : J → Fin N') (z : UnitGrid.Torus p N')
    (G : α → (Block (a.S.bank k).W.gen.portLayout J K)ˣ)
    (F₁ F₂ : Block (a.S.bank k).W.gen.portLayout J K)
    (hG : ∀ b, AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) (G b).val)
    (hG' : ∀ b, AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) (G b).inv)
    (hF₁ : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) F₁)
    (hF₂ : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) F₂)
    (E : LocalPriceExtension p) (r : a.R k ≃ (a.S.bank k).Leg) (hW : (a.S.bank k).W.Plain r)
    (hV : ∀ b, ((a.S.T k).V b).val = ((Port.frozen box E σ fun j =>
      glaze E (x j * ReceiverRows.restrict slot z j ^ wind j)).evalM (G b).val).submatrix r r)
    (hP₁ : (a.S.T k).P false = ((Port.frozen box E σ fun j =>
      glaze E (x j * ReceiverRows.restrict slot z j ^ wind j)).evalM F₁).submatrix r r)
    (hP₂ : (a.S.T k).P true = ((Port.frozen box E σ fun j =>
      glaze E (x j * ReceiverRows.restrict slot z j ^ wind j)).evalM F₂).submatrix r r)
    (L₁ L₂ : (Block (a.S.bank k).W.gen.portLayout J K)ˣ)
    (qProj : Block (a.S.bank k).W.gen.portLayout J K) (y : (a.S.bank k).sites)
    (w : Cols u v ⊕ Fills → ℂ_[p]) (hw : ∀ c, w c ≠ 0)
    (P : NonarchimedeanPrice ℂ_[p] (a.W.t k)) (hbell : a.W.bell k = ⟨a.W.t k, E.up P, .east⟩)
    (hsw : (row u v G L₁ L₂ qProj F₁ F₂ false hY (canonicalScore u v q C₁ C₂)).Scored
      (.frost box) (a.W.t k) 0 (E.ι ∘ w)) :
    a.minus q k = (ReceiverRows.row (row u v G L₁ L₂ qProj F₁ F₂ false hY
      (canonicalScore u v q C₁ C₂)) y σ w x wind slot hw P).limit z :=
  minus_eq_limit a q C₁ C₂ k hθ hC₁ hC₂ hY σ x wind slot z
    (fun b => liftUnit (G b) (hG b) (hG' b)) (liftM F₁ hF₁) (liftM F₂ hF₂) E r hW
    (fun b => Units.ext ((hV b).trans (frozen_submatrix box E σ _ r _ (hG b))))
    (hP₁.trans (frozen_submatrix box E σ _ r F₁ hF₁))
    (hP₂.trans (frozen_submatrix box E σ _ r F₂ hF₂)) L₁ L₂ qProj y w hw P hbell hsw

end Frozen

end

end SectionConjecture.LogBound.FullRows
