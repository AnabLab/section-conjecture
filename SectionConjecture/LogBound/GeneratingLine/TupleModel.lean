import SectionConjecture.LogBound.GeneratingLine.TupleFormula
import SectionConjecture.LogBound.GeneratingLine.TupleWindow
import SectionConjecture.LogBound.GeneratingLine.TupleMotion
import SectionConjecture.LogBound.GeneratingLine.PairedModel

/-!
# A common ordered line for both flags of one tensor

Trmark 155–220. Take the compositum of the ground fields, retain
the marked centre, then prescribe all column loops in a single
formula. Repeated occurrences have distinct coordinates throughout.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open OAI.AlgebraicGeometry.ZilberPink Transport FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems
open RootedSweep MarkedCharts.HallFrames Polynomial
open SectionConjecture.LogBound.LegendreBlock

variable {O : VariationTuple} {I : Type} [Fintype I] [DecidableEq I]
    (V : TensorPresentation O I) {d : ℕ}

theorem centre_field (O : VariationTuple) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ F),
      (∀ j, (O.t j).E ≤ F) ∧ DenseRange (algebraMap F ℂ) ∧
      ∃ c : TupleIndex O → F, algebraMap F ℂ ∘ c = tupleCenter O := by
  let L := ⨆ j, (O.t j).E
  let : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_iSup_of_finite
  let : NumberField L := NumberField.of_module_finite ℚ _
  obtain ⟨F, hF, h, dense⟩ := exists_dense_nf L
  have field (j) : (O.t j).E ≤ F := (le_iSup (fun j => (O.t j).E) j).trans h
  refine ⟨F, hF.to_finiteDimensional, field, dense.denseRange_val,
    fun i => IntermediateField.inclusion (field i.1) ((O.G i.1).center i.2), ?_⟩
  funext i
  exact congrFun (O.G i.1).coord.symm i.2

variable {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] [CommRing E] [CommRing R] [IsDomain R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R}
    {q : R →+* E} {z : E →+* ℂ}
    (σ : k →+* ℂ) (hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x)
    (a m : ∀ j, (O.t j).ι → E)

def tupleBase (O : VariationTuple) (p : E[X] →+* R) (a m : ∀ j, (O.t j).ι → E) :
    TupleIndex O → R :=
  fun u => splice (fun i => p (C (a u.1 i) + X * C (m u.1 i))) 0 u.2

omit [IsDomain R] in
private theorem face_at {F : IntermediateField ℚ ℂ} (h : ∀ j, (O.t j).E ≤ F)
    (hq : q.comp p = evalRingHom 0) (face : ∀ j, z ∘ a j ∈ (O.B j).face.good) :
    MvPolynomial.aeval (z ∘ q ∘ tupleBase O p a m) (tupleProduct O h) ≠ 0 := by
  apply (tupleProduct_good O h _).mpr
  intro j
  have e : (z ∘ q ∘ tupleBase O p a m) ∘ (Sigma.mk j : _ → TupleIndex O) =
      splice (z ∘ a j) 0 := by
    funext i
    cases i with
    | none => simp [tupleBase, splice]
    | some i =>
      change z ((q.comp p) (C (a j i) + X * C (m j i))) = z (a j i)
      rw [hq]
      simp
  rw [e]
  exact ((O.B j).good_face _).mp (face j)

local notation "b₀" => tupleBase O p a m

set_option maxHeartbeats 400000 in
/-- The paths and formula are fixed before the finite list of
descent functions. At the anchor the two actions are realized on
every placement of this very line. -/
theorem tuple_model_early (front : V.CenteredVariation d) (back : V.dual.CenteredVariation d)
    (hf : f.Etale) (hp : p.Etale) (hq : q.comp p = evalRingHom 0)
    (face : ∀ j, z ∘ a j ∈ (O.B j).face.good) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ F)
      (c : TupleIndex O → F) (_hc : algebraMap F ℂ ∘ c = tupleCenter O)
      (l : ColumnLoops V d) (r : ColumnLoops V.dual d) (Q : Formula c (tupleJet O F))
      (o : TupleOrigin f p q z), ∀ (H : o.Lift) {J : Type} [Finite J] (w : J → E)
        (s : Set E), s.Finite → ∀ t : Set R, t.Finite → ∀ extra : Set H.B, extra.Finite →
        ∃ A : TupleAt O σ hz w (b₀) (tupleCoeffs O a m ∪ s) t Q o H extra,
        let D := A.tuple
        ∀ {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → D.hall.Pt}
          (u : Placement (H := D.hall) D.M.line P (fun t => (π t).toRingHom)),
          Realizes (placed u) D.legs.arm l.path ∧ Realizes (placed u) D.legs.arm r.path := by
  obtain ⟨F, hF, h, dense, c, hc⟩ := centre_field O
  obtain ⟨l⟩ := choose_columns V front
  obtain ⟨r⟩ := choose_columns V.dual back
  obtain ⟨δ, pos, clear⟩ := tuple_clearance (Sum.elim l.path r.path)
  let K : Set (TupleIndex O → ℂ) := {z ∘ q ∘ (b₀)}
  have zero (y) (hy : y ∈ K) (j) : y ⟨j, none⟩ = 0 := by
    obtain rfl : y = z ∘ q ∘ (b₀) := hy
    simp [tupleBase, splice]
  obtain ⟨Q, shadow, o, pick⟩ := tuple_formula_early O σ hz (b₀)
    (v := tupleJet O F) h dense hf hp hq (fun _ => rfl) (fun _ => rfl)
    (face_at a m h hq face) hc K isCompact_singleton zero
    (tupleLoops hc (Sum.elim l.path r.path)) δ pos
  refine ⟨F, hF, c, hc, l, r, Q, o, ?_⟩
  intro H J _ w s hs t ht extra hextra
  obtain ⟨A⟩ := pick H w _ ((tupleCoeffs_finite a m).union hs) t ht extra hextra
  let D := A.tuple
  refine ⟨A, fun u => ?_⟩
  exact (D.line hc).both_loops u l r clear shadow D.hall.a D.anchor (D.liftable D.hall.a)

set_option maxHeartbeats 400000 in
/-- Use the initial horizontal lift without further requests. -/
theorem tuple_model (front : V.CenteredVariation d) (back : V.dual.CenteredVariation d)
    (hf : f.Etale) (hp : p.Etale) (hq : q.comp p = evalRingHom 0)
    (face : ∀ j, z ∘ a j ∈ (O.B j).face.good) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ F)
      (c : TupleIndex O → F) (_hc : algebraMap F ℂ ∘ c = tupleCenter O)
      (l : ColumnLoops V d) (r : ColumnLoops V.dual d) (Q : Formula c (tupleJet O F)),
      ∀ {J : Type} [Finite J] (w : J → E) (s : Set E) (_ : s.Finite) (t : Set R) (_ : t.Finite),
      ∃ D : OrderedTuple (p := p) (q := q) O σ hz w (b₀) (tupleCoeffs O a m ∪ s) t Q,
        ∀ {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → D.hall.Pt}
          (u : Placement (H := D.hall) D.M.line P (fun t => (π t).toRingHom)),
          Realizes (placed u) D.legs.arm l.path ∧ Realizes (placed u) D.legs.arm r.path := by
  obtain ⟨F, hF, c, hc, l, r, Q, o, pick⟩ :=
    tuple_model_early V σ hz a m front back hf hp hq face
  refine ⟨F, hF, c, hc, l, r, Q, ?_⟩
  intro J _ w s hs t ht
  obtain ⟨A, both⟩ := pick o.base w s hs t ht ∅ Set.finite_empty
  exact ⟨A.tuple, both⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
