import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Valuation.Basic

/-!
# Continuous interpolation of invariant valuations

For the change of constants on a skeleton in §4, `lem:stable-edge-root`,
of *The p-adic section conjecture* (6 October 2026). Given a continuous
family of valuations and invariant prolongations at a dense set of
parameters, extend the family over a possibly infinite Galois extension.
On each element take the appropriate root of the value of a finite norm.
This yields continuous functions. They satisfy the valuation laws on the
dense set, hence everywhere.
-/

noncomputable section

namespace SectionConjecture.Standard.ValuationInterpolation

open scoped NNReal

variable {K L T : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    [TopologicalSpace T]

/-- A prolongation fixed by the Galois group. -/
structure InvariantLift (v : Valuation K ℝ≥0) (w : Valuation L ℝ≥0) : Prop where
  restrict : ∀ b, w (algebraMap K L b) = v b
  invariant : ∀ (σ : Gal(L/K)) (x : L), w (σ x) = w x

/-- Read the value from the finite normal closure of the element. -/
def normRoot (v : Valuation K ℝ≥0) (x : L) : ℝ≥0 :=
  let E := FiniteGaloisIntermediateField.adjoin K {x}
  let y : E := ⟨x, FiniteGaloisIntermediateField.subset_adjoin K {x} rfl⟩
  v (Algebra.norm K y) ^ ((Fintype.card Gal(E/K) : ℝ)⁻¹)

/-- Every conjugate in the finite norm has the same value. -/
theorem InvariantLift.normRoot_eq {v : Valuation K ℝ≥0} {w : Valuation L ℝ≥0}
    (h : InvariantLift v w) (x : L) : normRoot v x = w x := by
  let E := FiniteGaloisIntermediateField.adjoin K {x}
  let y : E := ⟨x, FiniteGaloisIntermediateField.subset_adjoin K {x} rfl⟩
  have he : v (Algebra.norm K y) = w x ^ Fintype.card Gal(E/K) := by
    rw [← h.restrict, IsScalarTower.algebraMap_apply K E L,
      Algebra.norm_eq_prod_automorphisms, map_prod, map_prod]
    calc
      _ = ∏ _ : Gal(E/K), w x := by
        apply Finset.prod_congr rfl
        intro σ _
        rw [← σ.liftNormal_commutes L]
        exact h.invariant _ x
      _ = _ := by rw [Finset.prod_const, Finset.card_univ]
  change v (Algebra.norm K y) ^ ((Fintype.card Gal(E/K) : ℝ)⁻¹) = _
  rw [he, NNReal.pow_rpow_inv_natCast _ Fintype.card_pos.ne']

variable {v : T → Valuation K ℝ≥0} (hv : ∀ a, Continuous fun t ↦ v t a)

include hv in
/-- The finite norm formula is continuous in each field element. -/
theorem continuous_normRoot (x : L) : Continuous fun t ↦ normRoot (v t) x := by
  let E := FiniteGaloisIntermediateField.adjoin K {x}
  let y : E := ⟨x, FiniteGaloisIntermediateField.subset_adjoin K {x} rfl⟩
  exact (NNReal.continuous_rpow_const
    (show 0 ≤ (Fintype.card Gal(E/K) : ℝ)⁻¹ by positivity)).comp (hv (Algebra.norm K y))

include hv in
/-- Continuous interpolation across a Galois extension. Only the dense
subset needs invariant lifts. No global choices of compatible lifts are
required. Injectivity of the original family is preserved by restriction. -/
theorem exists_continuous_invariantLift (L : Type*) [Field L] [Algebra K L] [IsGalois K L]
    {S : Set T} (hs : Dense S)
    (h : ∀ t ∈ S, ∃ w : Valuation L ℝ≥0, InvariantLift (v t) w) :
    ∃ w : T → Valuation L ℝ≥0, (∀ t, InvariantLift (v t) (w t)) ∧
      (∀ x, Continuous fun t ↦ w t x) ∧
      (Function.Injective v → Function.Injective w) := by
  have hc (x : L) := continuous_normRoot hv x
  have hzero (t : T) : normRoot (v t) (0 : L) = 0 := by
    refine hs.induction (P := fun t ↦ normRoot (v t) (0 : L) = 0) ?_
      (isClosed_eq (hc 0) continuous_const) t
    intro s hs
    obtain ⟨w, hw⟩ := h s hs
    rw [hw.normRoot_eq, map_zero]
  have hone (t : T) : normRoot (v t) (1 : L) = 1 := by
    refine hs.induction (P := fun t ↦ normRoot (v t) (1 : L) = 1) ?_
      (isClosed_eq (hc 1) continuous_const) t
    intro s hs
    obtain ⟨w, hw⟩ := h s hs
    rw [hw.normRoot_eq, map_one]
  have hmul (t : T) (x y : L) :
      normRoot (v t) (x * y) = normRoot (v t) x * normRoot (v t) y := by
    refine hs.induction (P := fun t ↦
      normRoot (v t) (x * y) = normRoot (v t) x * normRoot (v t) y) ?_
      (isClosed_eq (hc _) ((hc _).mul (hc _))) t
    intro s hs
    obtain ⟨w, hw⟩ := h s hs
    simp only [hw.normRoot_eq, map_mul]
  have hadd (t : T) (x y : L) :
      normRoot (v t) (x + y) ≤ max (normRoot (v t) x) (normRoot (v t) y) := by
    refine hs.induction (P := fun t ↦
      normRoot (v t) (x + y) ≤ max (normRoot (v t) x) (normRoot (v t) y)) ?_
      (isClosed_le (hc _) ((hc _).max (hc _))) t
    intro s hs
    obtain ⟨w, hw⟩ := h s hs
    simp only [hw.normRoot_eq]
    exact w.map_add x y
  let w : T → Valuation L ℝ≥0 := fun t ↦
    { toFun := normRoot (v t)
      map_zero' := hzero t
      map_one' := hone t
      map_mul' := hmul t
      map_add_le_max' := hadd t }
  have hrestrict (t : T) (a : K) : w t (algebraMap K L a) = v t a := by
    refine hs.induction (P := fun t ↦ normRoot (v t) (algebraMap K L a) = v t a)
      ?_ (isClosed_eq (hc _) (hv _)) t
    intro s hs
    obtain ⟨w, hw⟩ := h s hs
    rw [hw.normRoot_eq, hw.restrict]
  refine ⟨w, fun t ↦ ⟨hrestrict t, ?_⟩, hc, ?_⟩
  · intro σ x
    refine hs.induction (P := fun t ↦ normRoot (v t) (σ x) = normRoot (v t) x)
      ?_ (isClosed_eq (hc _) (hc _)) t
    intro s hs
    obtain ⟨w, hw⟩ := h s hs
    rw [hw.normRoot_eq, hw.normRoot_eq, hw.invariant]
  · intro hinj t s he
    apply hinj
    ext a
    rw [← hrestrict, ← hrestrict, he]

end SectionConjecture.Standard.ValuationInterpolation
