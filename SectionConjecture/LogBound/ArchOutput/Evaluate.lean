import SectionConjecture.LogBound.FullRows.Evaluate

/-!
# The negative full row at a complex point is the internal row of the windows

Lemma 22.2 (`lem:pivot`), (22.3) and trchoice.tex 413–421, at the infinite place. This is the
complex analogue of the window part of `FullRows.Evaluate`. The internal program of a window of
the readings at a complex place (`Stack.Window.internal`, with the complex scores
`Stack.Window.scores`) is the negative program `FullRows.evalProgram` of its gates and fills, and
the frame and fill constructions `FullRows.frameOver`, `FullRows.fillsOver` are reused with the
evaluation at a complex tuple.

At the complex place, the ring of blocks is the ring of series converging absolutely at the tuple
`z` of an archimedean port `⟨σ, z⟩` (`absoluteRing σ z`), and the evaluation is
`evalRingHom σ z`. The archimedean port evaluates such matrices through it (`arch_evalM`); no
lift to another field is needed.

* `scored_scores`: the complex scores of a window realize exactly the scores of any test whose
  scores are the labels and floors of the window, at the archimedean place.
* `internal_eq`, `internal_scores_eq`: the internal program of a window of evaluated gates (also
  for a struck window) is `FullRows.evalProgram`.
* `program_A_apply`: the block identity, at a port of any place.
* `arch_evalM`, `liftAbs`, `liftUnitAbs`, `arch_submatrix`: the archimedean port on series
  converging absolutely at its tuple.
* `struck_scored`, `struck_A_apply`, `struck_A_apply_of_absolute`: a struck window whose gates
  and projections are the evaluated gates and fills of a full row has, entry by entry, the
  internal program of the scaled evaluated negative full row, and its scores realize the
  canonical scores `FullRows.canonicalScore` exactly. This is the hypothesis `hA` (with
  `hsw'`) of `ArchOutput.test_vol_eq_program_of_scored`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ArchOutput

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation Schanuel.Pairing Pivot Matrix
open FullRows (Block Rows Cols Fills row evalProgram relabel canonicalScore)
open scoped Classical

variable {α : Type} {u v : Term α}

section Window

variable {X : Type} [Fintype X] [DecidableEq X] {B : Scored.Bank X} {t : ℝ}

/-- **The scores of a window are exact at the archimedean place.** At the window's own `t ≠ 0`,
the complex scores of the window realize exactly the scores of any test whose scores are the
labels and floors of the window. -/
theorem scored_scores {A C : Branch α} (T : Stack.Window B t A C) (ht : t ≠ 0)
    {M : PortLayout} {Y : Finset ℝ} {Q J K : Type} [Field K]
    (T' : VolumeComparison.Test M Y Q (Stack.Window.Cols A C) J K)
    (hs : ∀ c, T'.score c = Sum.elim (fun k => (Stack.Window.labels A C k).2) T.floor c) :
    T'.Scored .arch t 0 T.scores where
  nonzero := T.scores_ne
  bound c := by
    change |t * Real.log ‖((Real.exp (Sum.elim (fun k => (Stack.Window.labels A C k).2) T.floor c
      / t) : ℝ) : ℂ)‖ - T'.score c| ≤ 0
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_exp,
      mul_div_cancel₀ _ ht, hs, sub_self, abs_zero]

variable {S : Type} [CommRing S] (Φ : Matrix B.Leg B.Leg S →+* Matrix X X ℂ) (φ : S →+* ℂ)
  (hΦ : ∀ k, Φ (Matrix.scalar B.Leg k) = Matrix.scalar X (φ k))
  (gate : α → (Matrix B.Leg B.Leg S)ˣ) (f₁ f₂ : Matrix B.Leg B.Leg S)

/-- **The internal program of a window of evaluated gates** is the negative program of the
evaluated gates and fills, with the complex scores of the window. -/
theorem internal_eq (T : Stack.Window B t (Branch.compile u) (Branch.compile v))
    (hV : ∀ a, T.V a = Units.map Φ.toMonoidHom (gate a)) (hP₁ : T.P false = Φ f₁)
    (hP₂ : T.P true = Φ f₂) :
    T.internal = evalProgram u v Φ gate f₁ f₂ T.scores T.scores_ne := by
  unfold Stack.Window.internal evalProgram
  rw [FullRows.minor_eq, FullRows.stackFills_eq, hP₁, hP₂,
    show T.V = fun a => Units.map Φ.toMonoidHom (gate a) from funext hV]

/-- The same for a window over the second operand with shifted scores (a struck window). Its
frame and fills are those of the unstruck full row; only its scores move. -/
theorem internal_scores_eq (R q : ℝ)
    (T : Stack.Window B t (Branch.compile u) (SignalTerms.scores R q (Branch.compile v)))
    (hV : ∀ a, T.V a = Units.map Φ.toMonoidHom (gate a)) (hP₁ : T.P false = Φ f₁)
    (hP₂ : T.P true = Φ f₂) :
    T.internal = evalProgram u v Φ gate f₁ f₂ T.scores T.scores_ne := by
  unfold Stack.Window.internal evalProgram
  rw [FullRows.minor_scores_eq, FullRows.stackFills_scores_eq, hP₁, hP₂,
    show T.V = fun a => Units.map Φ.toMonoidHom (gate a) from funext hV]
  rfl

include hΦ in
/-- **The block identity, at a port of any place.** As `FullRows.program_A_apply`: with a plain
wire and `Φ` the evaluation `φ` followed by the relabelling of the ports by `r`, every entry of
the negative program of the evaluated gates with column scalars `s` is the scalar of its column
times the entry of the evaluated block of the negative row of the images under `ι` of the same
gates and fills, at the relabelled row. Here the port may be archimedean. -/
theorem program_A_apply {f : ValuationType} {L K : Type} [Field K] [CharZero K] [Fintype L]
    (ψ : ℚ →+* S) (ι : S →+* Puiseux L K) {Y : Finset ℝ} (hY : Y.Nonempty) (p : Port L K f)
    (hφ : ∀ N : Matrix B.Leg B.Leg S, p.evalM (N.map ι) = N.map φ)
    (r : X ≃ B.Leg) (hW : B.W.Plain r) (hΦr : ∀ N x y, Φ N x y = φ (N (r x) (r y)))
    (s : Cols u v ⊕ Fills → ℂ) (hs : ∀ j, s j ≠ 0) (L₁ L₂ : (Block B.W.gen.portLayout L K)ˣ)
    (qProj : Block B.W.gen.portLayout L K) (score : Cols u v ⊕ Fills → ℝ)
    (i : Rows u v) (c : Cols u v ⊕ Fills) (x : X) (q : B.Leg) :
    (evalProgram u v Φ gate f₁ f₂ s hs).A i c x q =
      s c * p.evalM ((row u v (M := B.W.gen.portLayout)
        (fun a => Units.map ι.mapMatrix.toMonoidHom (gate a)) L₁ L₂ qProj (f₁.map ι)
        (f₂.map ι) false hY score).block i c) (r x) q := by
  rw [FullRows.program_A Φ φ hΦ ψ gate f₁ f₂ s hs, FullRows.row_false_block_map ι ψ, hφ]
  simp only [Stack.block, Matrix.map_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  rw [hW.mul_mat, hΦr, Equiv.apply_symm_apply]

end Window

section Absolute

variable {J K : Type} [Field K] [Fintype J]

/-- The rationals, as series converging absolutely at `z`. -/
def ratAt [CharZero K] (σ : K →+* ℂ) (z : J → ℂ) : ℚ →+* absoluteRing σ z :=
  (HahnSeries.C.codRestrict (absoluteRing σ z) fun c => absolute_C c).comp (algebraMap ℚ K)

/-- **The archimedean port evaluates through the evaluation at its tuple.** A matrix of series
converging absolutely at `z` evaluates at the port `⟨σ, z⟩` to its image under
`evalRingHom σ z`. -/
theorem arch_evalM (σ : K →+* ℂ) (z : J → ℂ) {X' Y' : Type}
    (N : Matrix X' Y' (absoluteRing σ z)) :
    (⟨σ, z⟩ : Port J K .arch).evalM (N.map (absoluteRing σ z).subtype) =
      N.map (evalRingHom σ z) := by
  ext a b
  rw [Port.evalM_apply]
  rfl

/-- A matrix of series converging absolutely at `z`, as a matrix over `absoluteRing σ z`. -/
def liftAbs {σ : K →+* ℂ} {z : J → ℂ} {X' Y' : Type} (N : Matrix X' Y' (Puiseux J K))
    (h : AbsoluteM σ z N) : Matrix X' Y' (absoluteRing σ z) :=
  Matrix.of fun i j => ⟨N i j, h i j⟩

theorem liftAbs_map {σ : K →+* ℂ} {z : J → ℂ} {X' Y' : Type} (N : Matrix X' Y' (Puiseux J K))
    (h : AbsoluteM σ z N) : (liftAbs N h).map (absoluteRing σ z).subtype = N :=
  rfl

/-- A unit matrix of series converging absolutely at `z`, with its inverse, as a unit over
`absoluteRing σ z`. -/
def liftUnitAbs {σ : K →+* ℂ} {z : J → ℂ} {X' : Type} [Fintype X'] [DecidableEq X']
    (G : (Matrix X' X' (Puiseux J K))ˣ) (h : AbsoluteM σ z G.val) (h' : AbsoluteM σ z G.inv) :
    (Matrix X' X' (absoluteRing σ z))ˣ where
  val := liftAbs G.val h
  inv := liftAbs G.inv h'
  val_inv := Matrix.map_injective (f := (absoluteRing σ z).subtype) Subtype.val_injective (by
    change (liftAbs G.val h * liftAbs G.inv h').map (absoluteRing σ z).subtype =
      (1 : Matrix X' X' (absoluteRing σ z)).map (absoluteRing σ z).subtype
    rw [Matrix.map_mul, liftAbs_map, liftAbs_map, G.val_inv,
      Matrix.map_one _ (map_zero _) (map_one _)])
  inv_val := Matrix.map_injective (f := (absoluteRing σ z).subtype) Subtype.val_injective (by
    change (liftAbs G.inv h' * liftAbs G.val h).map (absoluteRing σ z).subtype =
      (1 : Matrix X' X' (absoluteRing σ z)).map (absoluteRing σ z).subtype
    rw [Matrix.map_mul, liftAbs_map, liftAbs_map, G.inv_val,
      Matrix.map_one _ (map_zero _) (map_one _)])

/-- At an archimedean port, the evaluation of a matrix of series converging absolutely at its
tuple, relabelled along `r`, is `FullRows.relabel` of its lift. -/
theorem arch_submatrix (σ : K →+* ℂ) (z : J → ℂ) {X' P' : Type} [Fintype X'] [DecidableEq X']
    [Fintype P'] [DecidableEq P'] (r : X' ≃ P') (N : Matrix P' P' (Puiseux J K))
    (h : AbsoluteM σ z N) :
    ((⟨σ, z⟩ : Port J K .arch).evalM N).submatrix r r =
      relabel (evalRingHom σ z) r (liftAbs N h) := by
  ext x x'
  exact congrFun (congrFun (arch_evalM σ z (liftAbs N h)) (r x)) (r x')

variable [CharZero K] {X : Type} [Fintype X] [DecidableEq X] {B : Scored.Bank X} {θ : ℝ}

/-- **The scores of a struck window realize the canonical scores.** A window over the struck
second operand (its compiled branch is `compile v` with the scores shifted by `-q`,
`FullRows.compile_bump`) with floors `C₁` and `C₂ - q` has complex scores that realize the
canonical scores `canonicalScore u v q C₁ C₂` of the unstruck full row exactly, at the window's
own `θ ≠ 0`. -/
theorem struck_scored (q C₁ C₂ : ℝ)
    (T : Stack.Window B θ (Branch.compile u) (SignalTerms.scores 1 (-q) (Branch.compile v)))
    (hθ : θ ≠ 0) (hC₁ : T.floor false = C₁)
    (hC₂ : T.floor true = C₂ - q) {L : Type} [Fintype L] {Y : Finset ℝ} (hY : Y.Nonempty)
    (G : α → (Block B.W.gen.portLayout L K)ˣ) (L₁ L₂ : (Block B.W.gen.portLayout L K)ˣ)
    (qProj F₁ F₂ : Block B.W.gen.portLayout L K) :
    (row u v G L₁ L₂ qProj F₁ F₂ false hY (canonicalScore u v q C₁ C₂)).Scored .arch θ 0
      T.scores := by
  refine scored_scores T hθ (row u v G L₁ L₂ qProj F₁ F₂ false hY
    (canonicalScore u v q C₁ C₂)) fun c => ?_
  rcases c with (l | l) | (_ | _)
  · rfl
  · change ((Branch.compile v).label l).2 - q = 1 * (((Branch.compile v).label l).2 + -q)
    ring
  · exact hC₁.symm
  · exact hC₂.symm

/-- **The block identity for a struck window of evaluated gates.** If the gates and projections
of a struck window are the evaluations at `z`, relabelled along a plain wire, of gates and fills
over `absoluteRing σ z`, then every entry of its internal program is its complex score times the
entry of the evaluated block of the negative full row, at the archimedean port `⟨σ, z⟩`. -/
theorem struck_A_apply (R q : ℝ)
    (T : Stack.Window B θ (Branch.compile u) (SignalTerms.scores R q (Branch.compile v)))
    {Y : Finset ℝ} (hY : Y.Nonempty) (σ : K →+* ℂ) (z : J → ℂ)
    (gate : α → (Matrix B.Leg B.Leg (absoluteRing σ z))ˣ)
    (f₁ f₂ : Matrix B.Leg B.Leg (absoluteRing σ z)) (r : X ≃ B.Leg) (hW : B.W.Plain r)
    (hV : ∀ a, T.V a = Units.map (relabel (evalRingHom σ z) r).toMonoidHom (gate a))
    (hP₁ : T.P false = relabel (evalRingHom σ z) r f₁)
    (hP₂ : T.P true = relabel (evalRingHom σ z) r f₂)
    (L₁ L₂ : (Block B.W.gen.portLayout J K)ˣ) (qProj : Block B.W.gen.portLayout J K)
    (score : Cols u v ⊕ Fills → ℝ) (i : Rows u v) (c : Cols u v ⊕ Fills) (x : X)
    (y : B.Leg) :
    T.internal.A i c x y =
      T.scores c * (⟨σ, z⟩ : Port J K .arch).evalM ((row u v (M := B.W.gen.portLayout)
        (fun a => Units.map (absoluteRing σ z).subtype.mapMatrix.toMonoidHom (gate a)) L₁ L₂
        qProj (f₁.map (absoluteRing σ z).subtype) (f₂.map (absoluteRing σ z).subtype) false hY
        score).block i c) (r x) y := by
  rw [internal_scores_eq _ gate f₁ f₂ R q T hV hP₁ hP₂]
  exact program_A_apply _ _ (FullRows.relabel_scalar _ r) gate f₁ f₂ (ratAt σ z) _ hY _
    (arch_evalM σ z) r hW (FullRows.relabel_apply _ r) _ _ L₁ L₂ qProj score i c x y

/-- **The block identity for a struck window, for gates over the Puiseux series.**
`struck_A_apply` for leaf gates (with their inverses) and fills of a full row that converge
absolutely at `z`, when the gates and projections of the window are their evaluations at the
archimedean port `⟨σ, z⟩`, relabelled along a plain wire. -/
theorem struck_A_apply_of_absolute (R q : ℝ)
    (T : Stack.Window B θ (Branch.compile u) (SignalTerms.scores R q (Branch.compile v)))
    {Y : Finset ℝ} (hY : Y.Nonempty) (σ : K →+* ℂ) (z : J → ℂ)
    (G : α → (Block B.W.gen.portLayout J K)ˣ) (F₁ F₂ : Block B.W.gen.portLayout J K)
    (hG : ∀ a, AbsoluteM σ z (G a).val) (hG' : ∀ a, AbsoluteM σ z (G a).inv)
    (hF₁ : AbsoluteM σ z F₁) (hF₂ : AbsoluteM σ z F₂) (r : X ≃ B.Leg) (hW : B.W.Plain r)
    (hV : ∀ a, (T.V a).val = ((⟨σ, z⟩ : Port J K .arch).evalM (G a).val).submatrix r r)
    (hP₁ : T.P false = ((⟨σ, z⟩ : Port J K .arch).evalM F₁).submatrix r r)
    (hP₂ : T.P true = ((⟨σ, z⟩ : Port J K .arch).evalM F₂).submatrix r r)
    (L₁ L₂ : (Block B.W.gen.portLayout J K)ˣ) (qProj : Block B.W.gen.portLayout J K)
    (score : Cols u v ⊕ Fills → ℝ) (i : Rows u v) (c : Cols u v ⊕ Fills) (x : X)
    (y : B.Leg) :
    T.internal.A i c x y = T.scores c * (⟨σ, z⟩ : Port J K .arch).evalM
      ((row u v G L₁ L₂ qProj F₁ F₂ false hY score).block i c) (r x) y :=
  struck_A_apply R q T hY σ z (fun a => liftUnitAbs (G a) (hG a) (hG' a)) (liftAbs F₁ hF₁)
    (liftAbs F₂ hF₂) r hW
    (fun a => Units.ext ((hV a).trans (arch_submatrix σ z r _ (hG a))))
    (hP₁.trans (arch_submatrix σ z r F₁ hF₁)) (hP₂.trans (arch_submatrix σ z r F₂ hF₂))
    L₁ L₂ qProj score i c x y

end Absolute

end

end SectionConjecture.LogBound.ArchOutput
