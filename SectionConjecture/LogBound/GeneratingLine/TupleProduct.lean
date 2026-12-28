import SectionConjecture.LogBound.SeedEstimates.DriveShadows

/-! The horizontal boundary equations of a finite tuple of variations. -/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open OAI.AlgebraicGeometry.ZilberPink.Transport RootedSweep

variable (O : VariationTuple) {F : IntermediateField ℚ ℂ} (h : ∀ j, (O.t j).E ≤ F)

/-- Use one block of variables per occurrence, with no extra cusp factors. -/
def tupleProduct : MvPolynomial (TupleIndex O) F :=
  ∏ j : O.J, MvPolynomial.rename (Sigma.mk j : _ → TupleIndex O)
    (MvPolynomial.map (IntermediateField.inclusion (h j)).toRingHom (O.B j).poly)

/-- The separate cusp conditions and the common horizontal test. -/
def tupleOpen (y : TupleIndex O → ℂ) : Prop :=
  (∀ j, y ⟨j, none⟩ ≠ 0) ∧ MvPolynomial.aeval y (tupleProduct O h) ≠ 0

variable (y : TupleIndex O → ℂ)

theorem tupleProduct_eval :
    MvPolynomial.aeval y (tupleProduct O h) = ∏ j : O.J, (O.B j).eval (y ∘ (Sigma.mk j : _ → TupleIndex O)) := by
  rw [tupleProduct, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_rename, MvPolynomial.eval₂_map]
  rfl

theorem tupleProduct_good :
    MvPolynomial.aeval y (tupleProduct O h) ≠ 0 ↔
      ∀ j, y ∘ (Sigma.mk j : _ → TupleIndex O) ∈ (O.B j).good := by
  rw [tupleProduct_eval, Finset.prod_ne_zero_iff]
  exact ⟨fun q j => q j (Finset.mem_univ j), fun q j _ => q j⟩

theorem tupleProduct_open :
    tupleOpen O h y ↔ ∀ j, y ∘ (Sigma.mk j : _ → TupleIndex O) ∈ (O.B j).open.good := by
  rw [tupleOpen, tupleProduct_good]
  exact ⟨fun q j => ((O.B j).good_open _).mpr ⟨q.2 j, q.1 j⟩,
    fun q => ⟨fun j => (((O.B j).good_open _).mp (q j)).2,
      fun j => (((O.B j).good_open _).mp (q j)).1⟩⟩

theorem tupleProduct_face (zero : ∀ j, y ⟨j, none⟩ = 0)
    (good : MvPolynomial.aeval y (tupleProduct O h) ≠ 0) :
    ∀ j, splice (fun i => y ⟨j, some i⟩) 0 ∈ (O.B j).good := by
  intro j
  have eq : splice (fun i => y ⟨j, some i⟩) 0 = y ∘ (Sigma.mk j : _ → TupleIndex O) := by
    funext i
    cases i with
    | none => exact (zero j).symm
    | some => rfl
  rw [eq]
  exact (tupleProduct_good O h y).mp good j

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
