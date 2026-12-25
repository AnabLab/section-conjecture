import SectionConjecture.LogBound.JointPlan.Centres.Pair

/-!
# Integral presentations of the frame's views from fixed diagrams

Section 19.1 and trmark 7–31. The central maps of both families are reductions of fixed
integral diagrams, read at every level through a polynomial frame: saturated intersections and
free quotients are taken before reduction, so that the integral sequences remain exact at all
levels (trmark 14–16, poread 23–37, `blueprint/Proof-Bands.md` §7). The arc frames are
untranslated, since the arc origin uses the torsion splitting through `T` (trmark 367, 384).
Then the views have integral presentations whose matrices are the fixed ones, with one bound
for all levels.

* `Centres.IntegralDiagram`: an integral matrix with a left inverse up to an odd scalar, whose
  duplicate rows read `D` literally; `Centres.IntegralDiagram.Presents`: a central map is the
  reduction of the diagram, read through a frame.
* `MarkedWires.Family.Integral`: one diagram presents the views of a family at all levels.
* `Frame.presentations`: the presentations of both views, with the markers, the energy and the
  shifts as parameters; `Frame.presentations_bounded`: one bound when the shifts are bounded;
  `Frame.exists_presentations`: the presentations with one bound, for zero shifts.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet
open MarkedWires

variable {S : Shape} {K : Region} {h d R : ℕ} {L : FI}

/-- **A fixed integral diagram** (trmark 7–31, poread 23–37, `blueprint/Proof-Bands.md` §7).
The columns of `matrix` are an integral basis of the kernel `K'` of the saturated restriction
`L' → P ⊕ D`, then lifts of the basis of `P` whose coordinates `Presentation.polynomial` reads,
and lifts of the coordinate basis of `D`. In the duplicate rows it reads `D` literally. The left
inverse up to an odd scalar is saturation at two: the matrix stays injective modulo every power
of two, which every level needs (trmark 14–16). -/
structure IntegralDiagram (S : Shape) (L : FI) (h d R : ℕ) where
  /-- The columns: the kernel, then `P`, then `D`. -/
  matrix : Matrix S.source.α (Source L h d R) ℤ
  /-- A left inverse of `matrix` up to `scale`. -/
  inverse : Matrix (Source L h d R) S.source.α ℤ
  /-- The scalar of the left inverse. -/
  scale : ℤ
  /-- The scalar is odd: saturation at two. -/
  odd : Odd scale
  inverse_mul : inverse * matrix = scale • 1
  /-- The duplicate rows, one for each coefficient of `D`. -/
  duplicate : Coeff h d R ↪ S.source.α
  /-- The duplicate rows read `D` literally. -/
  diagonal : ∀ z j, matrix (duplicate z) j = if j = .inr (.inr z) then 1 else 0

namespace IntegralDiagram

variable (D : IntegralDiagram S L h d R)

/-- **The reduction of a fixed diagram** (trmark 7–31, poread 23–37,
`blueprint/Proof-Bands.md` §7): the raw subgroup of `a` is the image of `D` on the band `K`, and
the polynomial projection reads the ordinary monomial `P` coordinates, converted to
falling-factorial coordinates by `ShortTranslations.fromMonomial`, through the frame `F`, in the
form of `Presentation.polynomial`. -/
structure Presents (a : Central S K h d) (F : ShortTranslations.Frame h K.len) : Prop where
  /-- The raw subgroup is the image of the diagram on the band. -/
  raw : ∀ x, x ∈ a.raw ↔ ∃ y : Columns (Source L h d R) K, mv D.matrix y = x
  /-- The polynomial projection reads the ordinary monomial `P` coordinates, converted by
  `ShortTranslations.fromMonomial`, through the frame. -/
  polynomial : ∀ (y : Columns (Source L h d R) K) (hy : mv D.matrix y ∈ a.raw),
    a.poly ⟨_, hy⟩ = F.act d (ShortTranslations.fromMonomial _ h d fun μ => y (.inr (.inl μ)))

/-- The left inverse up to the scalar, in any coefficients. -/
theorem inverse_mv {M : Type} [AddCommGroup M] (x : Source L h d R → M) :
    mv D.inverse (mv D.matrix x) = D.scale • x := by
  rw [← mul_mv, D.inverse_mul, smul_mv, one_mv]

/-- The odd scalar is a unit modulo every power of two. -/
theorem isUnit_scale (n : ℕ) : IsUnit (D.scale : ZMod (2 ^ n)) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime]
  push_cast
  exact D.odd.isCoprime_two.pow_right.symm

/-- **Saturation at two:** the matrix is injective on every band. -/
theorem mv_injective (K : Region) :
    Function.Injective (mv D.matrix : Columns (Source L h d R) K → Columns S.source.α K) := by
  intro x y hxy
  have hs := congrArg (mv D.inverse) hxy
  rw [D.inverse_mv, D.inverse_mv, ← Int.cast_smul_eq_zsmul (ZMod (2 ^ K.len)),
    ← Int.cast_smul_eq_zsmul (ZMod (2 ^ K.len))] at hs
  exact (D.isUnit_scale K.len).smul_left_cancel.1 hs

/-- The columns are independent over `ℂ`. -/
theorem independent : Function.Injective (D.matrix.map (Int.cast : ℤ → ℂ)).mulVec := by
  have e (v : Source L h d R → ℂ) :
      (D.matrix.map (Int.cast : ℤ → ℂ)).mulVec v = mv D.matrix v := by
    rw [← mv_eq_mulVec]
    exact mv_intCast (R := ℂ) D.matrix v
  have hD : D.scale ≠ 0 := by
    rintro h
    have := D.odd
    rw [h] at this
    exact Int.not_odd_zero this
  intro x y hxy
  rw [e, e] at hxy
  have hs := congrArg (mv D.inverse) hxy
  rw [D.inverse_mv, D.inverse_mv] at hs
  exact smul_right_injective _ hD hs

/-- The basis of the raw subgroup of a central map that the diagram presents: the reduction of
the diagram, onto by `Presents.raw` and one-to-one by saturation at two. -/
def basis {a : Central S K h d} {F : ShortTranslations.Frame h K.len} (hD : D.Presents a F) :
    Columns (Source L h d R) K ≃+ a.raw :=
  AddEquiv.ofBijective ((mvAdd D.matrix).codRestrict a.raw fun y => (hD.raw _).2 ⟨y, rfl⟩)
    ⟨fun _ _ hxy => D.mv_injective K (congrArg Subtype.val hxy), fun x => by
      obtain ⟨y, hy⟩ := (hD.raw x.val).1 x.property
      exact ⟨y, Subtype.ext hy⟩⟩

/-- **The presentation of a reduction of a fixed diagram** (trmark 7–31,
`blueprint/Proof-Bands.md` §7). Its matrix is the diagram's, the same at every level, and its
frame is the one through which the diagram presents the central map. -/
def presentation {a : Central S K h d} {F : ShortTranslations.Frame h K.len}
    (hD : D.Presents a F) : Presentation a L R where
  basis := D.basis hD
  matrix := D.matrix
  coordinates _ := rfl
  frame := F
  polynomial x := hD.polynomial x ((hD.raw _).2 ⟨x, rfl⟩)
  duplicate := D.duplicate
  diagonal := D.diagonal
  independent := D.independent

/-- The matrix of the presentation is the diagram's. -/
@[simp]
theorem presentation_matrix {a : Central S K h d} {F : ShortTranslations.Frame h K.len}
    (hD : D.Presents a F) : (D.presentation hD).matrix = D.matrix := rfl

/-- The frame of the presentation is the one through which the diagram presents. -/
@[simp]
theorem presentation_frame {a : Central S K h d} {F : ShortTranslations.Frame h K.len}
    (hD : D.Presents a F) : (D.presentation hD).frame = F := rfl

/-- The bound on the entries of the fixed matrix: a finite maximum. -/
theorem exists_bound : ∃ C : ℝ, ∀ j k, |(D.matrix j k : ℝ)| ≤ C := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun p : S.source.α × Source L h d R =>
    |(D.matrix p.1 p.2 : ℝ)|).bddAbove
  exact ⟨C, fun j k => hC ⟨(j, k), rfl⟩⟩

end IntegralDiagram

end

end SectionConjecture.LogBound.JointPlan.Centres

namespace SectionConjecture.LogBound.MarkedWires

open OAI.NumberTheory.Transcendence Groups

variable {S : Shape} {h d : ℕ}

/-- **The fixed finite diagram of a family** (trmark 7–31, poread 23–37,
`blueprint/Proof-Bands.md` §7): at every level `w i` the view of the family is the reduction of
one integral diagram, read through a polynomial frame of that level. -/
structure Family.Integral (a : Family S h d) (w : ℕ → ℕ) (L : FI) (R : ℕ) where
  /-- The fixed diagram. -/
  diagram : JointPlan.Centres.IntegralDiagram S L h d R
  /-- The polynomial frame of each level. -/
  frame : ∀ i, ShortTranslations.Frame h (a.band (w i)).len
  /-- At every level the view is the reduction of the diagram, read through the frame. -/
  presents : ∀ i, diagram.Presents (a.view (w i)) (frame i)

end SectionConjecture.LogBound.MarkedWires

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open MarkedWires
open Filter

variable {S : Shape} {h d : ℕ}

namespace Frame

/-- **The presentations of the frame's views** (trmark 7–31, §19.1): the reductions of the two
fixed diagrams, with the markers, the energy and the shifts as parameters, which the lifts fix
(`PairAt.commonLift`, `PairAt.arcLift`, `CentralFlags`). The matrices are the fixed ones at every
level, and the arc frames are untranslated, by the torsion splitting through `T`
(trmark 367, 384). -/
def presentations (f : Frame S h d) (w : ℕ → ℕ) {R : ℕ} {L L' : FI}
    (c : f.common.Integral w L R) (a : f.arc.Integral w L' R) (ha : ∀ i, (a.frame i).c = 0)
    (mainMarker : L.α → ℝ) (arcMarker : L'.α → ℝ) (energy : ℝ)
    (mainShift : ℕ → Request h d ⊕ Centres.Coeff h d R → L.α → ℤ)
    (arcShift : ℕ → Request h d ⊕ Centres.Coeff h d R → L'.α → ℤ) :
    Centres.Presentations f w R where
  left := L
  right := L'
  main i := c.diagram.presentation (c.presents i)
  arc i := a.diagram.presentation (a.presents i)
  mainMarker := mainMarker
  arcMarker := arcMarker
  energy := energy
  mainShift := mainShift
  arcShift := arcShift
  arcTorsion := ha

/-- The common presentation at every level is the one of the fixed common diagram. -/
@[simp]
theorem presentations_main (f : Frame S h d) (w : ℕ → ℕ) {R : ℕ} {L L' : FI}
    (c : f.common.Integral w L R) (a : f.arc.Integral w L' R) (ha : ∀ i, (a.frame i).c = 0)
    (mainMarker : L.α → ℝ) (arcMarker : L'.α → ℝ) (energy : ℝ)
    (mainShift : ℕ → Request h d ⊕ Centres.Coeff h d R → L.α → ℤ)
    (arcShift : ℕ → Request h d ⊕ Centres.Coeff h d R → L'.α → ℤ) (i : ℕ) :
    (f.presentations w c a ha mainMarker arcMarker energy mainShift arcShift).main i =
      c.diagram.presentation (c.presents i) := rfl

/-- The arc presentation at every level is the one of the fixed arc diagram. -/
@[simp]
theorem presentations_arc (f : Frame S h d) (w : ℕ → ℕ) {R : ℕ} {L L' : FI}
    (c : f.common.Integral w L R) (a : f.arc.Integral w L' R) (ha : ∀ i, (a.frame i).c = 0)
    (mainMarker : L.α → ℝ) (arcMarker : L'.α → ℝ) (energy : ℝ)
    (mainShift : ℕ → Request h d ⊕ Centres.Coeff h d R → L.α → ℤ)
    (arcShift : ℕ → Request h d ⊕ Centres.Coeff h d R → L'.α → ℤ) (i : ℕ) :
    (f.presentations w c a ha mainMarker arcMarker energy mainShift arcShift).arc i =
      a.diagram.presentation (a.presents i) := rfl

/-- **One bound for the presentations** (trmark 7–31, `Presentations.bounded`): the matrices
are the two fixed ones, bounded by a finite maximum, and the shifts are bounded by `hs`. -/
theorem presentations_bounded (f : Frame S h d) (w : ℕ → ℕ) {R : ℕ} {L L' : FI}
    (c : f.common.Integral w L R) (a : f.arc.Integral w L' R) (ha : ∀ i, (a.frame i).c = 0)
    (mainMarker : L.α → ℝ) (arcMarker : L'.α → ℝ) (energy : ℝ)
    (mainShift : ℕ → Request h d ⊕ Centres.Coeff h d R → L.α → ℤ)
    (arcShift : ℕ → Request h d ⊕ Centres.Coeff h d R → L'.α → ℤ) {l : Filter ℕ}
    (hs : ∃ C : ℝ, ∀ᶠ i in l, (∀ x y, |(mainShift i x y : ℝ)| ≤ C) ∧
      ∀ x z, |(arcShift i x z : ℝ)| ≤ C) :
    (f.presentations w c a ha mainMarker arcMarker energy mainShift arcShift).bounded l := by
  obtain ⟨C, hC⟩ := hs
  obtain ⟨M, hM⟩ := c.diagram.exists_bound
  obtain ⟨M', hM'⟩ := a.diagram.exists_bound
  refine ⟨max C (max M M'), hC.mono fun i hi => ⟨fun j k => ?_, fun j k => ?_,
    fun x y => (hi.1 x y).trans (le_max_left _ _), fun x z => (hi.2 x z).trans (le_max_left _ _)⟩⟩
  · exact (hM j k).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hM' j k).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- **(d) The presentations of the frame's views, with one bound** (trmark 7–31, §19.1): when
the common and arc families are reductions of fixed diagrams, and the arc frames are
untranslated (trmark 367, 384), the views have integral presentations with one bound for all
levels. The shifts are zero here; `Frame.presentations` takes them as parameters. -/
theorem exists_presentations (f : Frame S h d) (w : ℕ → ℕ) (R : ℕ) (l : Filter ℕ) {L L' : FI}
    (c : f.common.Integral w L R) (a : f.arc.Integral w L' R) (ha : ∀ i, (a.frame i).c = 0) :
    ∃ e : Centres.Presentations f w R, e.bounded l :=
  ⟨_, f.presentations_bounded w c a ha 0 0 0 0 0 ⟨0, Eventually.of_forall fun _ => by simp⟩⟩

end Frame

end

end SectionConjecture.LogBound.JointPlan
