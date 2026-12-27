import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine
import SectionConjecture.LogBound.GeneratingLine.EtaleSplit

/-!
# The punctured generating line with its prescribed cusp

First remove the factor at zero. The remaining roots can be ordered on a
finite free étale cover, even when the cover has several components.
Inserting zero gives one cusp section on the entire cover.
-/

set_option autoImplicit false
noncomputable section
open Polynomial
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

/-- An ordering with the constant cusp and the smooth auxiliary section at one. -/
theorem ordered_line {R : Type} [CommRing R] [Nontrivial R]
    (p : R[X]) (h : p.Monic) (s : p.Separable) (deg : 2 ≤ p.natDegree)
    (hc : p.eval 0 = 0) (h₁ : IsUnit (p.eval 1)) :
    ∃ (T : Type) (_ : CommRing T) (_ : Nontrivial T) (_ : Algebra R T)
      (_ : Module.Finite R T) (_ : Module.Free R T) (_ : Algebra.Etale R T)
      (C : PuncturedLineData T), C.divisor = p.map (algebraMap R T) ∧
        C.cusp ∧ C.aux = 1 ∧ C.large := by
  classical
  obtain ⟨q, rfl⟩ : X ∣ p := X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])
  have hq := (monic_X (R := R)).of_mul_monic_left h
  have hq₀ : IsUnit (q.eval 0) := by
    simpa [isCoprime_zero_left] using s.isCoprime.map (evalRingHom 0)
  have hq₁ : IsUnit (q.eval 1) := by simpa using h₁
  obtain ⟨T, _, _, _, _, _, _, a, ha, hs⟩ := etale_split q hq s.of_mul_right
  have at_root (w : R) (hw : IsUnit (q.eval w)) (i : Fin q.natDegree) :
      IsUnit (algebraMap R T w - a i) := by
    have ht := hw.map (algebraMap R T)
    rw [← eval_map_apply, ha, eval_prod, IsUnit.prod_iff] at ht
    simpa using ht i (Finset.mem_univ _)
  have hzero (i : Fin q.natDegree) : IsUnit (a i) := by
    simpa using (at_root 0 hq₀ i).neg
  have inj : Function.Injective a := by
    intro i j he
    by_contra hne
    exact (hs i j hne).ne_zero (sub_eq_zero.mpr he)
  let holes := insert (0 : T) (Finset.univ.image a)
  have hn : (0 : T) ∉ Finset.univ.image a := by
    rintro hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact (hzero i).ne_zero hi
  have sep : ∀ x ∈ holes, ∀ y ∈ holes, x ≠ y → IsUnit (x - y) := by
    simp only [holes, Finset.mem_insert, Finset.mem_image]
    rintro x (rfl | ⟨i, _, rfl⟩) y (rfl | ⟨j, _, rfl⟩) hne
    · exact (hne rfl).elim
    · simpa using (hzero j).neg
    · simpa using hzero i
    · exact hs i j (ne_of_apply_ne a hne)
  have clear : ∀ x ∈ holes, IsUnit (1 - x) := by
    simp only [holes, Finset.mem_insert, Finset.mem_image]
    rintro x (rfl | ⟨i, _, rfl⟩)
    · simp
    · simpa using at_root 1 hq₁ i
  refine ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨holes, 1, sep, clear⟩, ?_, Finset.mem_insert_self _ _, rfl, ?_⟩
  · change (∏ x ∈ holes, (X - C x)) = _
    rw [Polynomial.map_mul, map_X, ha, Finset.prod_insert hn, Finset.prod_image inj.injOn,
      map_zero, sub_zero]
  · change 2 ≤ holes.card
    rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ inj,
      Finset.card_univ, Fintype.card_fin]
    rwa [monic_X.natDegree_mul hq, natDegree_X, add_comm] at deg

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
