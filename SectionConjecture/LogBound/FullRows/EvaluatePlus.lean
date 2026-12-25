import SectionConjecture.LogBound.FullRows.Evaluate

/-!
# The positive full row at a point is the positive program of a window

Lemma 22.2 (`lem:pivot`), equation (22.3) (`eq:actionmatrix`) for the positive sign, at a
receiver. The positive program of a window (`Stack.Window.tensorₚ`) uses the last gates `L` on
the two outputs (`Stack.last`) and the shear by `Z` of the first output by the second
(`Stack.mix`). The positive full row (`FullRows.row … true`) uses the last gates `L₁`, `L₂`
(`FullRows.lastGates`) and the shear by `Q Π₂` (`FullRows.shearOf`). When the gates, last gates,
shear and fills of the window are the evaluated ones of the full row, relabelled along a plain
wire, the positive program is the evaluated positive full row, block by block, as for the negative
sign (`FullRows.Evaluate`).

* `Pivot.Frame.map_reduced`: the reduced row of the image is the image of the reduced row.
* `lastOver`, `shearOver` (with `lastOver_map`, `shearOver_map`): the last gates and the shear of
  the full row over any ring of blocks.
* `row_true_block_map`: the positive row of the images of gates over `S` is the image of the
  reduced row over `S`.
* `stackLast_eq`, `stackMix_eq`: the last gates and the shear of a window are those of the full
  row.
* `evalPlus`, `program_plus_A`, `program_plus_A_apply` (**block identity**), `tensorₚ_eq`,
  `tensorₚ_scores_eq`.
* `plus_program_volₚ_eq_limit`, `struck_plus_volₚ_eq_limit`: at the lifted price and the east
  hub, the positive program of the evaluated gates has the hub volume at `z` of the receiver row
  of the positive full row; for a struck window, of the unstruck full row with
  `canonicalScore u v q C₁ C₂`.
* `plus_eq_limit`, `plus_eq_limit_of_absolute`: the positive reading at one window
  (`Reading.plus q k`) is that hub limit; for the full row's own Puiseux data when they converge
  absolutely at the embedded tuple and the window carries their frozen evaluations.
-/

set_option autoImplicit false

open Matrix

namespace SectionConjecture.LogBound.Pivot.Frame

variable {I J Y : Type} [Fintype I] [DecidableEq I] {R R' : Type} [Ring R] [Ring R']

/-- **The reduced row of the image is the image of the reduced row**, for last gates and shears
mapped along with the frame. -/
theorem map_reduced (F : Frame R I J) (f : R →+* R') (H G : (Matrix I I R)ˣ)
    (D : Matrix I Y R) :
    (F.map f).reduced (Units.map f.mapMatrix.toMonoidHom H) (Units.map f.mapMatrix.toMonoidHom G)
      (D.map f) = (F.reduced H G D).map f := by
  rw [reduced, reduced, fromCols_map, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,
    Matrix.map_mul, Matrix.map_mul, map_inverse]
  rfl

end SectionConjecture.LogBound.Pivot.Frame

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation Schanuel.Pairing Pivot
open scoped Classical

variable {α : Type} {u v : Term α}

section Over

variable {P P' S S' : Type} [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
  [CommRing S] [CommRing S']

variable (u v) in
/-- The last gates of the full row over any ring of blocks: `L₁` and `L₂` on the two outputs,
the identity on the internal equations. -/
def lastOver (L₁ L₂ : (Matrix P P S)ˣ) : (Matrix (Rows u v) (Rows u v) (Matrix P P S))ˣ :=
  gates (Sum.elim (Option.elim · L₁ fun _ => 1) (Option.elim · L₂ fun _ => 1))

variable (u v) in
/-- The positive shear of the full row over any ring of blocks: add `Z` times the second output
to the first. -/
def shearOver (Z : Matrix P P S) : (Matrix (Rows u v) (Rows u v) (Matrix P P S))ˣ :=
  shear out₁ out₂ out₁_ne_out₂ Z

/-- Changes of scalars of the last gates. -/
theorem lastOver_map (Ψ : Matrix P P S →+* Matrix P' P' S') (L₁ L₂ : (Matrix P P S)ˣ) :
    Units.map Ψ.mapMatrix.toMonoidHom (lastOver u v L₁ L₂) =
      lastOver u v (Units.map Ψ.toMonoidHom L₁) (Units.map Ψ.toMonoidHom L₂) := by
  refine Units.ext ?_
  change (diagonal _).map Ψ = diagonal _
  rw [diagonal_map (map_zero Ψ)]
  congr 1
  funext r
  rcases r with (_ | _) | (_ | _)
  · rfl
  · exact map_one Ψ
  · rfl
  · exact map_one Ψ

/-- Changes of scalars of the shear. -/
theorem shearOver_map (Ψ : Matrix P P S →+* Matrix P' P' S') (Z : Matrix P P S) :
    Units.map Ψ.mapMatrix.toMonoidHom (shearOver u v Z) = shearOver u v (Ψ Z) := by
  refine Units.ext ?_
  change (1 + single out₁ out₂ Z).map Ψ = 1 + single out₁ out₂ (Ψ Z)
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

end Over

section Puiseux

variable {M : PortLayout} {L K : Type} [Field K] [CharZero K]

omit [CharZero K] in
/-- Over the Puiseux series, `lastOver` are the last gates of the full row. -/
theorem lastGates_eq (L₁ L₂ : (Block M L K)ˣ) : lastGates u v L₁ L₂ = lastOver u v L₁ L₂ := rfl

omit [CharZero K] in
/-- Over the Puiseux series, `shearOver` is the positive shear of the full row. -/
theorem shearOf_true (qProj : Block M L K) : shearOf u v true qProj = shearOver u v qProj := rfl

variable {S : Type} [CommRing S] (ι : S →+* Puiseux L K)

/-- **The positive row of the images of gates over `S`** is the image of the reduced row of the
frame over `S`. -/
theorem row_true_block_map (ψ : ℚ →+* S) (gate : α → (Matrix M.port M.port S)ˣ)
    (f₁ f₂ : Matrix M.port M.port S) (L₁ L₂ : (Matrix M.port M.port S)ˣ)
    (Zq : Matrix M.port M.port S) {Y : Finset ℝ} (hY : Y.Nonempty)
    (score : Cols u v ⊕ Fills → ℝ) (i : Rows u v) (c : Cols u v ⊕ Fills) :
    (row u v (fun a => Units.map ι.mapMatrix.toMonoidHom (gate a))
        (Units.map ι.mapMatrix.toMonoidHom L₁) (Units.map ι.mapMatrix.toMonoidHom L₂)
        (Zq.map ι) (f₁.map ι) (f₂.map ι) true hY score).block i c =
      ((frameOver u v ψ gate).reduced (lastOver u v L₁ L₂) (shearOver u v Zq)
        (fillsOver u v f₁ f₂) i c).map ι := by
  simp only [row, test_block]
  rw [shearOf_true, lastGates_eq, frame_eq, fills_eq,
    ← frameOver_map ι ι.mapMatrix (mapMatrix_scalar ι) ψ,
    show f₁.map ι = ι.mapMatrix f₁ from rfl, show f₂.map ι = ι.mapMatrix f₂ from rfl,
    show Zq.map ι = ι.mapMatrix Zq from rfl, ← fillsOver_map, ← lastOver_map, ← shearOver_map,
    Frame.map_reduced]
  rfl

end Puiseux

section Window

variable {X : Type} [Fintype X] [DecidableEq X] {B : Scored.Bank X} {t : ℝ}

/-- The last gates of a window are the last gates of the full row. -/
theorem stackLast_eq (L : Bool → (Matrix X X ℂ)ˣ) :
    Stack.last (Stack.index (Branch.compile u) (Branch.compile v)) L =
      lastOver u v (L false) (L true) := by
  refine Units.ext ?_
  change diagonal _ = diagonal _
  congr 1
  funext r
  rcases r with (_ | _) | (_ | _) <;> rfl

/-- The same for a window over the second operand with shifted scores. -/
theorem stackLast_scores_eq (R q : ℝ) (L : Bool → (Matrix X X ℂ)ˣ) :
    Stack.last (Stack.index (Branch.compile u) (SignalTerms.scores R q (Branch.compile v))) L =
      lastOver u v (L false) (L true) := by
  refine Units.ext ?_
  change diagonal _ = diagonal _
  congr 1
  funext r
  rcases r with (_ | _) | (_ | _) <;> rfl

/-- The shear of a window is the positive shear of the full row. -/
theorem stackMix_eq (Z : Matrix X X ℂ) :
    Stack.mix (Stack.index (Branch.compile u) (Branch.compile v)) Z = shearOver u v Z :=
  Units.ext rfl

/-- The same for a window over the second operand with shifted scores. -/
theorem stackMix_scores_eq (R q : ℝ) (Z : Matrix X X ℂ) :
    Stack.mix (Stack.index (Branch.compile u) (SignalTerms.scores R q (Branch.compile v))) Z =
      shearOver u v Z :=
  Units.ext rfl

variable {S : Type} [CommRing S] (Φ : Matrix B.Leg B.Leg S →+* Matrix X X ℂ) (φ : S →+* ℂ)
  (hΦ : ∀ k, Φ (Matrix.scalar B.Leg k) = Matrix.scalar X (φ k)) (ψ : ℚ →+* S)
  (gate : α → (Matrix B.Leg B.Leg S)ˣ) (f₁ f₂ : Matrix B.Leg B.Leg S)
  (L₁ L₂ : (Matrix B.Leg B.Leg S)ˣ) (Zq : Matrix B.Leg B.Leg S)

variable (u v) in
/-- The positive program, with column scalars `s`, of the full row of the images under `Φ` of
gates, last gates, shear and fills over `S`. -/
abbrev evalPlus (s : Cols u v ⊕ Fills → ℂ) (hs : ∀ j, s j ≠ 0) :
    Scored.Program B (Rows u v) (Cols u v ⊕ Fills) :=
  Stack.program B (frameOver u v (Rat.castHom ℂ) fun a => Units.map Φ.toMonoidHom (gate a))
    (lastOver u v (Units.map Φ.toMonoidHom L₁) (Units.map Φ.toMonoidHom L₂))
    (shearOver u v (Φ Zq)) (fillsOver u v (Φ f₁) (Φ f₂)) s hs

include hΦ in
/-- **The positive program of the evaluated gates.** It is the image under `Φ` of the reduced
row of the frame over `S`, scaled by `s`. -/
theorem program_plus_A (s : Cols u v ⊕ Fills → ℂ) (hs : ∀ j, s j ≠ 0) :
    (evalPlus u v Φ gate f₁ f₂ L₁ L₂ Zq s hs).A =
      Stack.block B s (((frameOver u v ψ gate).reduced (lastOver u v L₁ L₂) (shearOver u v Zq)
        (fillsOver u v f₁ f₂)).map Φ) := by
  change Stack.block B s ((frameOver u v (Rat.castHom ℂ)
      fun a => Units.map Φ.toMonoidHom (gate a)).reduced
    (lastOver u v (Units.map Φ.toMonoidHom L₁) (Units.map Φ.toMonoidHom L₂))
    (shearOver u v (Φ Zq)) (fillsOver u v (Φ f₁) (Φ f₂))) = _
  rw [← fillsOver_map, ← frameOver_map φ Φ hΦ ψ, ← lastOver_map, ← shearOver_map,
    Frame.map_reduced]

variable [PadicSchanuel.LocalWeights.HasFullValueGroup]

include hΦ in
/-- **The block identity for the positive sign.** With a plain wire and `Φ` the evaluation `φ`
followed by the relabelling of the ports by `r`, every entry of the positive program of the
evaluated gates with column scalars `s` is the scalar of its column times the entry of the
evaluated block of the positive row of the images under `ι`, at the relabelled row. -/
theorem program_plus_A_apply {L K : Type} [Field K] [CharZero K] [Fintype L] (ψ : ℚ →+* S)
    (ι : S →+* Puiseux L K) {box : DenseValueField} {Y : Finset ℝ} (hY : Y.Nonempty)
    (p : Port L K (.frost box)) (hφ : ∀ N : Matrix B.Leg B.Leg S, p.evalM (N.map ι) = N.map φ)
    (r : X ≃ B.Leg) (hW : B.W.Plain r) (hΦr : ∀ N x y, Φ N x y = φ (N (r x) (r y)))
    (s : Cols u v ⊕ Fills → ℂ) (hs : ∀ j, s j ≠ 0) (score : Cols u v ⊕ Fills → ℝ)
    (i : Rows u v) (c : Cols u v ⊕ Fills) (x : X) (q : B.Leg) :
    (evalPlus u v Φ gate f₁ f₂ L₁ L₂ Zq s hs).A i c x q =
      s c * p.evalM ((row u v (M := B.W.gen.portLayout)
        (fun a => Units.map ι.mapMatrix.toMonoidHom (gate a))
        (Units.map ι.mapMatrix.toMonoidHom L₁) (Units.map ι.mapMatrix.toMonoidHom L₂)
        (Zq.map ι) (f₁.map ι) (f₂.map ι) true hY score).block i c) (r x) q := by
  rw [program_plus_A Φ φ hΦ ψ gate f₁ f₂ L₁ L₂ Zq s hs, row_true_block_map ι ψ, hφ]
  simp only [Stack.block, Matrix.map_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  rw [hW.mul_mat, hΦr, Equiv.apply_symm_apply]

/-- **The positive program of a window of evaluated gates** is the positive program of the
evaluated gates, last gates, shear and fills, with the scores of the window. -/
theorem tensorₚ_eq (T : Stack.Window B t (Branch.compile u) (Branch.compile v))
    (hV : ∀ a, T.V a = Units.map Φ.toMonoidHom (gate a)) (hP₁ : T.P false = Φ f₁)
    (hP₂ : T.P true = Φ f₂) (Lw : Bool → (Matrix X X ℂ)ˣ)
    (hL₁ : Lw false = Units.map Φ.toMonoidHom L₁) (hL₂ : Lw true = Units.map Φ.toMonoidHom L₂)
    (Z : Matrix X X ℂ) (hZ : Z = Φ Zq) :
    T.tensorₚ Lw Z = evalPlus u v Φ gate f₁ f₂ L₁ L₂ Zq T.scoresₚ T.scores_neₚ := by
  unfold Stack.Window.tensorₚ evalPlus
  dsimp only
  rw [minor_eq, stackFills_eq, hP₁, hP₂, stackLast_eq, stackMix_eq, hL₁, hL₂, hZ,
    show T.V = fun a => Units.map Φ.toMonoidHom (gate a) from funext hV]

/-- The same for a window over the second operand with shifted scores (a struck window). -/
theorem tensorₚ_scores_eq (R q : ℝ)
    (T : Stack.Window B t (Branch.compile u) (SignalTerms.scores R q (Branch.compile v)))
    (hV : ∀ a, T.V a = Units.map Φ.toMonoidHom (gate a)) (hP₁ : T.P false = Φ f₁)
    (hP₂ : T.P true = Φ f₂) (Lw : Bool → (Matrix X X ℂ)ˣ)
    (hL₁ : Lw false = Units.map Φ.toMonoidHom L₁) (hL₂ : Lw true = Units.map Φ.toMonoidHom L₂)
    (Z : Matrix X X ℂ) (hZ : Z = Φ Zq) :
    T.tensorₚ Lw Z = evalPlus u v Φ gate f₁ f₂ L₁ L₂ Zq T.scoresₚ T.scores_neₚ := by
  unfold Stack.Window.tensorₚ evalPlus
  dsimp only
  rw [minor_scores_eq, stackFills_scores_eq, hP₁, hP₂, stackLast_scores_eq, stackMix_scores_eq,
    hL₁, hL₂, hZ, show T.V = fun a => Units.map Φ.toMonoidHom (gate a) from funext hV]
  rfl

end Window

section Frozen

open PadicSchanuel.LocalWeights

variable {X : Type} [Fintype X] [DecidableEq X] [HasFullValueGroup] {p : ℕ} [Fact p.Prime]
  {J K : Type} [Field K] [Fintype J] [CharZero K] {B : Scored.Bank X} {t θ : ℝ} {N' : ℕ}
  [Nonempty (Rows u v)] {box : DenseValueField}

/-- **One positive full row at a point of the common torus.** Take gates, last gates, shear and
fills over the series converging absolutely at the embedded tuple `y = x · z_{slot}^{wind}`,
evaluated and relabelled along a plain wire. If the column scalars `s` and the port scalars `w`
both realize the scores of the positive full row exactly, then the positive program of the
evaluated data with the scalars `s` has, at the lifted price and the east hub, the hub volume at
`z` of the receiver row of that positive full row. -/
theorem plus_program_volₚ_eq_limit (hY : B.sites.Nonempty) (σ : K →+* ℂ_[p]) (x : J → ℂ_[p])
    (wind : J → ℕ) (slot : J → Fin N') (z : UnitGrid.Torus p N')
    (gate : α → (Matrix B.Leg B.Leg
      (absoluteRing σ fun j => x j * ReceiverRows.restrict slot z j ^ wind j))ˣ)
    (f₁ f₂ : Matrix B.Leg B.Leg
      (absoluteRing σ fun j => x j * ReceiverRows.restrict slot z j ^ wind j))
    (L₁ L₂ : (Matrix B.Leg B.Leg
      (absoluteRing σ fun j => x j * ReceiverRows.restrict slot z j ^ wind j))ˣ)
    (Zq : Matrix B.Leg B.Leg
      (absoluteRing σ fun j => x j * ReceiverRows.restrict slot z j ^ wind j))
    (E : LocalPriceExtension p) (r : X ≃ B.Leg) (hW : B.W.Plain r)
    (s : Cols u v ⊕ Fills → ℂ) (hs : ∀ j, s j ≠ 0)
    (score : Cols u v ⊕ Fills → ℝ) (y : B.sites) (w : Cols u v ⊕ Fills → ℂ_[p])
    (hw : ∀ c, w c ≠ 0) (P : NonarchimedeanPrice ℂ_[p] θ)
    (hsw : (row u v (M := B.W.gen.portLayout)
      (fun a => Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom (gate a))
      (Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom L₁)
      (Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom L₂)
      (Zq.map (absoluteRing σ _).subtype) (f₁.map (absoluteRing σ _).subtype)
      (f₂.map (absoluteRing σ _).subtype) true hY score).Scored (.frost box) θ 0 (E.ι ∘ w))
    (hss : (row u v (M := B.W.gen.portLayout)
      (fun a => Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom (gate a))
      (Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom L₁)
      (Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom L₂)
      (Zq.map (absoluteRing σ _).subtype) (f₁.map (absoluteRing σ _).subtype)
      (f₂.map (absoluteRing σ _).subtype) true hY score).Scored (.frost box) θ 0 s) :
    (evalPlus u v (relabel (E.ι.comp (evalRingHom σ _)) r) gate f₁ f₂ L₁ L₂ Zq s hs).gen.volₚ
        ⟨θ, E.up P, .east⟩ =
      (ReceiverRows.row (row u v (M := B.W.gen.portLayout)
        (fun a => Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom (gate a))
        (Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom L₁)
        (Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom L₂)
        (Zq.map (absoluteRing σ _).subtype) (f₁.map (absoluteRing σ _).subtype)
        (f₂.map (absoluteRing σ _).subtype) true hY score) y σ w x wind slot hw P).limit z :=
  ValuedOutput.program_volₚ_eq_limit_of_scored B _ y σ w x wind slot hw P E z r _ s hsw hss
    fun i c x' q =>
      program_plus_A_apply _ _ (relabel_scalar _ r) gate f₁ f₂ L₁ L₂ Zq (ratAt σ _) _ hY _
        (frozen_evalM box E σ _) r hW (relabel_apply _ r) s hs score i c x' q

/-- **One positive full row of the struck readings.** A window over the struck second operand
whose floors are `C₁` and `C₂ - q`, with evaluated gates, last gates, shear and fills, has, at the
lifted price and the east hub, the positive hub volume at `z` of the receiver row of the
unstruck positive full row with the canonical scores. -/
theorem struck_plus_volₚ_eq_limit (q C₁ C₂ : ℝ) {D : Branch α}
    (hD : D = SignalTerms.scores 1 (-q) (Branch.compile v))
    (T : Stack.Window B θ (Branch.compile u) D) (hθ : θ ≠ 0) (hC₁ : T.floor false = C₁)
    (hC₂ : T.floor true = C₂ - q) (hY : B.sites.Nonempty) (σ : K →+* ℂ_[p]) (x : J → ℂ_[p])
    (wind : J → ℕ) (slot : J → Fin N') (z : UnitGrid.Torus p N')
    (gate : α → (Matrix B.Leg B.Leg
      (absoluteRing σ fun j => x j * ReceiverRows.restrict slot z j ^ wind j))ˣ)
    (f₁ f₂ : Matrix B.Leg B.Leg
      (absoluteRing σ fun j => x j * ReceiverRows.restrict slot z j ^ wind j))
    (L₁ L₂ : (Matrix B.Leg B.Leg
      (absoluteRing σ fun j => x j * ReceiverRows.restrict slot z j ^ wind j))ˣ)
    (Zq : Matrix B.Leg B.Leg
      (absoluteRing σ fun j => x j * ReceiverRows.restrict slot z j ^ wind j))
    (E : LocalPriceExtension p) (r : X ≃ B.Leg) (hW : B.W.Plain r)
    (hV : ∀ a, T.V a = Units.map
      (relabel (E.ι.comp (evalRingHom σ _)) r).toMonoidHom (gate a))
    (hP₁ : T.P false = relabel (E.ι.comp (evalRingHom σ _)) r f₁)
    (hP₂ : T.P true = relabel (E.ι.comp (evalRingHom σ _)) r f₂)
    (Lw : Bool → (Matrix X X ℂ)ˣ)
    (hL₁ : Lw false = Units.map (relabel (E.ι.comp (evalRingHom σ _)) r).toMonoidHom L₁)
    (hL₂ : Lw true = Units.map (relabel (E.ι.comp (evalRingHom σ _)) r).toMonoidHom L₂)
    (Z : Matrix X X ℂ) (hZ : Z = relabel (E.ι.comp (evalRingHom σ _)) r Zq)
    (y : B.sites) (w : Cols u v ⊕ Fills → ℂ_[p]) (hw : ∀ c, w c ≠ 0)
    (P : NonarchimedeanPrice ℂ_[p] θ)
    (hsw : (row u v (M := B.W.gen.portLayout)
      (fun a => Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom (gate a))
      (Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom L₁)
      (Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom L₂)
      (Zq.map (absoluteRing σ _).subtype) (f₁.map (absoluteRing σ _).subtype)
      (f₂.map (absoluteRing σ _).subtype) true hY (canonicalScore u v q C₁ C₂)).Scored
        (.frost box) θ 0 (E.ι ∘ w)) :
    (T.tensorₚ Lw Z).gen.volₚ ⟨θ, E.up P, .east⟩ =
      (ReceiverRows.row (row u v (M := B.W.gen.portLayout)
        (fun a => Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom (gate a))
        (Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom L₁)
        (Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom L₂)
        (Zq.map (absoluteRing σ _).subtype) (f₁.map (absoluteRing σ _).subtype)
        (f₂.map (absoluteRing σ _).subtype) true hY (canonicalScore u v q C₁ C₂))
        y σ w x wind slot hw P).limit z := by
  subst hD
  have hss := scored_scoresₚ T hθ box (row u v (M := B.W.gen.portLayout)
      (fun a => Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom (gate a))
      (Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom L₁)
      (Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom L₂)
      (Zq.map (absoluteRing σ _).subtype) (f₁.map (absoluteRing σ _).subtype)
      (f₂.map (absoluteRing σ _).subtype) true hY (canonicalScore u v q C₁ C₂)) fun c => by
    rcases c with (l | l) | (_ | _)
    · rfl
    · change ((Branch.compile v).label l).2 - q = 1 * (((Branch.compile v).label l).2 + -q)
      ring
    · exact hC₁.symm
    · exact hC₂.symm
  rw [tensorₚ_scores_eq _ gate f₁ f₂ L₁ L₂ Zq 1 (-q) T hV hP₁ hP₂ Lw hL₁ hL₂ Z hZ]
  exact plus_program_volₚ_eq_limit hY σ x wind slot z gate f₁ f₂ L₁ L₂ Zq E r hW _ _ _ y w hw P
    hsw hss

/-- **The positive reading at one window is the receiver row of the unstruck positive full
row.** The positive price of a valued reading at the strike `q` and the window `k`
(`Reading.plus`) is the positive volume of the struck window with the last gates and the block
of the reading. If the window's gates, projections, last gates and block are the evaluated
gates, fills, last gates and shear, its floors are `C₁` and `C₂`, and its price data are those of
the lifted price on the east side, then the reading is the hub volume at `z` of the receiver row
of the unstruck positive full row with the canonical scores. -/
theorem plus_eq_limit [ValuedLatticeLaws] {pr : ℝ} (a : ValuedWindow.Reading u v pr)
    (q C₁ C₂ : ℝ) (k : a.ι) (hθ : a.W.t k ≠ 0) (hC₁ : (a.S.T k).floor false = C₁)
    (hC₂ : (a.S.T k).floor true = C₂) (hY : (a.S.bank k).sites.Nonempty) (σ : K →+* ℂ_[p])
    (x : J → ℂ_[p]) (wind : J → ℕ) (slot : J → Fin N') (z : UnitGrid.Torus p N')
    (gate : α → (Matrix (a.S.bank k).Leg (a.S.bank k).Leg
      (absoluteRing σ fun j => x j * ReceiverRows.restrict slot z j ^ wind j))ˣ)
    (f₁ f₂ : Matrix (a.S.bank k).Leg (a.S.bank k).Leg
      (absoluteRing σ fun j => x j * ReceiverRows.restrict slot z j ^ wind j))
    (L₁ L₂ : (Matrix (a.S.bank k).Leg (a.S.bank k).Leg
      (absoluteRing σ fun j => x j * ReceiverRows.restrict slot z j ^ wind j))ˣ)
    (Zq : Matrix (a.S.bank k).Leg (a.S.bank k).Leg
      (absoluteRing σ fun j => x j * ReceiverRows.restrict slot z j ^ wind j))
    (E : LocalPriceExtension p) (r : a.R k ≃ (a.S.bank k).Leg) (hW : (a.S.bank k).W.Plain r)
    (hV : ∀ b, (a.S.T k).V b = Units.map
      (relabel (E.ι.comp (evalRingHom σ _)) r).toMonoidHom (gate b))
    (hP₁ : (a.S.T k).P false = relabel (E.ι.comp (evalRingHom σ _)) r f₁)
    (hP₂ : (a.S.T k).P true = relabel (E.ι.comp (evalRingHom σ _)) r f₂)
    (hL₁ : a.L k false = Units.map (relabel (E.ι.comp (evalRingHom σ _)) r).toMonoidHom L₁)
    (hL₂ : a.L k true = Units.map (relabel (E.ι.comp (evalRingHom σ _)) r).toMonoidHom L₂)
    (hZ : a.block k = relabel (E.ι.comp (evalRingHom σ _)) r Zq)
    (y : (a.S.bank k).sites) (w : Cols u v ⊕ Fills → ℂ_[p]) (hw : ∀ c, w c ≠ 0)
    (P : NonarchimedeanPrice ℂ_[p] (a.W.t k)) (hbell : a.W.bell k = ⟨a.W.t k, E.up P, .east⟩)
    (hsw : (row u v (M := (a.S.bank k).W.gen.portLayout)
      (fun b => Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom (gate b))
      (Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom L₁)
      (Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom L₂)
      (Zq.map (absoluteRing σ _).subtype) (f₁.map (absoluteRing σ _).subtype)
      (f₂.map (absoluteRing σ _).subtype) true hY (canonicalScore u v q C₁ C₂)).Scored
        (.frost box) (a.W.t k) 0 (E.ι ∘ w)) :
    a.plus q k =
      (ReceiverRows.row (row u v (M := (a.S.bank k).W.gen.portLayout)
        (fun b => Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom (gate b))
        (Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom L₁)
        (Units.map (absoluteRing σ _).subtype.mapMatrix.toMonoidHom L₂)
        (Zq.map (absoluteRing σ _).subtype) (f₁.map (absoluteRing σ _).subtype)
        (f₂.map (absoluteRing σ _).subtype) true hY (canonicalScore u v q C₁ C₂))
        y σ w x wind slot hw P).limit z := by
  change (((ValuedWindow.strike a.S q).T k).tensorₚ (a.L k) (a.block k)).gen.volₚ
    (a.W.bell k) = _
  rw [hbell]
  refine struck_plus_volₚ_eq_limit q C₁ C₂ (compile_bump v (-q))
    ((ValuedWindow.strike a.S q).T k) hθ hC₁ ?_ hY σ x wind slot z gate f₁ f₂ L₁ L₂ Zq E r hW hV
    hP₁ hP₂ (a.L k) hL₁ hL₂ (a.block k) hZ y w hw P hsw
  change (a.S.T k).floor true + -q = C₂ - q
  rw [hC₂, sub_eq_add_neg]

/-- **The positive reading at one window is the receiver row of the positive marked row.**
`plus_eq_limit` for gates, last gates, shear and fills over the Puiseux series themselves: if
they converge absolutely at the embedded tuple (the units with their inverses), and the gates,
projections, last gates and block of the window are their frozen evaluations relabelled along a
plain wire, then the positive reading at the window is the hub volume at `z` of the receiver row
of that positive full row with the canonical scores. -/
theorem plus_eq_limit_of_absolute [ValuedLatticeLaws] {pr : ℝ}
    (a : ValuedWindow.Reading u v pr) (q C₁ C₂ : ℝ) (k : a.ι) (hθ : a.W.t k ≠ 0)
    (hC₁ : (a.S.T k).floor false = C₁) (hC₂ : (a.S.T k).floor true = C₂)
    (hY : (a.S.bank k).sites.Nonempty) (σ : K →+* ℂ_[p]) (x : J → ℂ_[p]) (wind : J → ℕ)
    (slot : J → Fin N') (z : UnitGrid.Torus p N')
    (G : α → (Block (a.S.bank k).W.gen.portLayout J K)ˣ)
    (L₁ L₂ : (Block (a.S.bank k).W.gen.portLayout J K)ˣ)
    (Zq F₁ F₂ : Block (a.S.bank k).W.gen.portLayout J K)
    (hG : ∀ b, AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) (G b).val)
    (hG' : ∀ b, AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) (G b).inv)
    (hA₁ : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) L₁.val)
    (hA₁' : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) L₁.inv)
    (hA₂ : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) L₂.val)
    (hA₂' : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) L₂.inv)
    (hAZ : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) Zq)
    (hF₁ : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) F₁)
    (hF₂ : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) F₂)
    (E : LocalPriceExtension p) (r : a.R k ≃ (a.S.bank k).Leg) (hW : (a.S.bank k).W.Plain r)
    (hV : ∀ b, ((a.S.T k).V b).val = ((Port.frozen box E σ fun j =>
      glaze E (x j * ReceiverRows.restrict slot z j ^ wind j)).evalM (G b).val).submatrix r r)
    (hP₁ : (a.S.T k).P false = ((Port.frozen box E σ fun j =>
      glaze E (x j * ReceiverRows.restrict slot z j ^ wind j)).evalM F₁).submatrix r r)
    (hP₂ : (a.S.T k).P true = ((Port.frozen box E σ fun j =>
      glaze E (x j * ReceiverRows.restrict slot z j ^ wind j)).evalM F₂).submatrix r r)
    (hL₁ : (a.L k false).val = ((Port.frozen box E σ fun j =>
      glaze E (x j * ReceiverRows.restrict slot z j ^ wind j)).evalM L₁.val).submatrix r r)
    (hL₂ : (a.L k true).val = ((Port.frozen box E σ fun j =>
      glaze E (x j * ReceiverRows.restrict slot z j ^ wind j)).evalM L₂.val).submatrix r r)
    (hZ : a.block k = ((Port.frozen box E σ fun j =>
      glaze E (x j * ReceiverRows.restrict slot z j ^ wind j)).evalM Zq).submatrix r r)
    (y : (a.S.bank k).sites) (w : Cols u v ⊕ Fills → ℂ_[p]) (hw : ∀ c, w c ≠ 0)
    (P : NonarchimedeanPrice ℂ_[p] (a.W.t k)) (hbell : a.W.bell k = ⟨a.W.t k, E.up P, .east⟩)
    (hsw : (row u v G L₁ L₂ Zq F₁ F₂ true hY (canonicalScore u v q C₁ C₂)).Scored
      (.frost box) (a.W.t k) 0 (E.ι ∘ w)) :
    a.plus q k = (ReceiverRows.row (row u v G L₁ L₂ Zq F₁ F₂ true hY
      (canonicalScore u v q C₁ C₂)) y σ w x wind slot hw P).limit z :=
  plus_eq_limit a q C₁ C₂ k hθ hC₁ hC₂ hY σ x wind slot z
    (fun b => liftUnit (G b) (hG b) (hG' b)) (liftM F₁ hF₁) (liftM F₂ hF₂)
    (liftUnit L₁ hA₁ hA₁') (liftUnit L₂ hA₂ hA₂') (liftM Zq hAZ) E r hW
    (fun b => Units.ext ((hV b).trans (frozen_submatrix box E σ _ r _ (hG b))))
    (hP₁.trans (frozen_submatrix box E σ _ r F₁ hF₁))
    (hP₂.trans (frozen_submatrix box E σ _ r F₂ hF₂))
    (Units.ext (hL₁.trans (frozen_submatrix box E σ _ r _ hA₁)))
    (Units.ext (hL₂.trans (frozen_submatrix box E σ _ r _ hA₂)))
    (hZ.trans (frozen_submatrix box E σ _ r Zq hAZ)) y w hw P hbell hsw

end Frozen

end

end SectionConjecture.LogBound.FullRows
