import SectionConjecture.LogBound.SeedEstimates.CompositeBell
import SectionConjecture.LogBound.SeedEstimates.ReadVertical
import SectionConjecture.LogBound.SeedEstimates.ColumnLoops

/-!
# Spanning on one punctured line at the composite rank

Use the prescribed loops to exhibit the columns of a nonsingular
matrix at each landing, translated by its one integral change of
marking. No full endomorphism algebra on a diagonal is required.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Matrix
open SectionConjecture.LogBound.LegendreBlock

variable {O : VariationTuple} {I : Type} [Fintype I] [DecidableEq I]

theorem span_columns (M : Matrix I I ℤ) (det : M.det ≠ 0) (g : GL I ℤ) :
    Submodule.span ℚ (Set.range (fun i j => ((g.val *ᵥ M.col i) j : ℚ))) = ⊤ := by
  let A := (Int.castRingHom ℚ).mapMatrix (g.val * M)
  have h : IsUnit A := by
    have m : IsUnit ((Int.castRingHom ℚ).mapMatrix M) := by
      rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
      exact isUnit_iff_ne_zero.mpr (by change (M.det : ℚ) ≠ 0; exact_mod_cast det)
    unfold A
    rw [map_mul]
    exact (g.isUnit.map _).mul m
  have eq : (fun i j => ((g.val *ᵥ M.col i) j : ℚ)) = A.col := by
    funext i
    rw [← Matrix.col_mul_eq_mulVec_col]
    rfl
  rw [eq, ← Matrix.range_mulVecLin, LinearMap.range_eq_top]
  exact Matrix.mulVec_surjective_iff_isUnit.mpr h

variable (V : TensorPresentation O I) {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {H : Hall} (a : Marking P H) (f : ∀ j, Pass H (O.U j))
    (δ : ∀ x ∈ P.landing, O.Same O.cp (compositeMark O a f x))
    {d : ℕ} (p : ColumnLoops V d)

def Realizes (γ : I → TuplePaths O O.cp O.cp) : Prop :=
  ∀ x ∈ P.landing,
    ∃ ef : ∀ j, (f j).pt (H.loc (a.mark x)) = (O.U j).loc (O.cp j),
      ∀ i, ∃ q : Path (P.loc x) (P.loc x), Marking.Vertical x q ∧
        ∀ j, ((a.path q).map (f j).pt.continuous).Homotopic ((γ i j).cast (ef j) (ef j))

/-- At the chosen landing, the endpoint of each lifted reverse loop
reads the specified column in the same initial frame. -/
theorem tensor_column (h : Realizes a f p.path) (x : P.Y) (hx : x ∈ P.landing) (i : I) :
    ∃ z ∈ P.landing, JoinedIn (P.fiber (P.base x)) x z ∧
      (tensorBell V a f δ p.v).note i z = (V.shift (δ x hx)).val *ᵥ p.M.col i := by
  obtain ⟨ef, hit⟩ := h x hx
  obtain ⟨q, hq, matchQ⟩ := hit i
  obtain ⟨z, eq, path, e, mark⟩ := read_vertical V a f x q hq (δ x hx) ef (p.path i) matchQ
  have hz : z ∈ P.landing := by
    change (P.co z).2 = P.aux (P.co z).1
    rw [← eq]
    exact hx
  refine ⟨z, hz, path, ?_⟩
  have translated : V.shift (δ z hz) = V.shift (δ x hx) * tupleBetti V (p.path i) :=
    (shift_chain V (δ x hx) (projects f e) (δ z hz)).trans mark
  rw [tensor_note V a f δ p.v i z hz, translated, Units.val_mul]
  rw [p.col, Matrix.mulVec_mulVec]

/-- The named columns span over the rationals in any initial frame. -/
theorem tensor_spans (h : Realizes a f p.path) : (tensorBell V a f δ p.v).Spans := by
  intro x hx
  refine top_unique ((span_columns p.M p.det (V.shift (δ x hx))).ge.trans
    (Submodule.span_mono ?_))
  rintro _ ⟨i, rfl⟩
  obtain ⟨z, hz, path, note⟩ := tensor_column V a f δ p h x hx i
  exact ⟨z, hz, path, i, by rw [note]⟩

def tensorBlock (q : ColumnLoops V.dual d) (front : Realizes a f p.path)
    (back : Realizes a f q.path) : MarkedBlock P I where
  change x y h := V.shift (compositeMark_same a f x y h)
  change_same x := V.shift_same (compositeMark O a f x)
  change_trans x y z h k :=
    shift_chain V (compositeMark_same a f x y h) (compositeMark_same a f y z k) _
  change_local := local_change V a f
  gen := tensorBell V a f δ p.v
  dual := tensorBell V.dual a f δ q.v
  spans := tensor_spans V a f δ p front
  spans_dual := tensor_spans V.dual a f δ q back
  gen_move := tensor_move V a f δ p.v
  dual_move := tensor_move V.dual a f δ q.v

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
