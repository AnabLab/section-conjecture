import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import SectionConjecture.LogBound.TorusCharts.SpreadRoot

/-!
# Ordering the holes on a finite étale cover

For the punctured generating line, order the roots of a monic separable
polynomial over the whole base. Each root algebra is finite free and étale.
The argument keeps the linear factors in the induction underlying
`Polynomial.Monic.exists_splits_map`.
-/

set_option autoImplicit false
noncomputable section
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

private theorem split_by_degree (n : ℕ) {R : Type} [CommRing R] [Nontrivial R]
    (p : R[X]) (h : p.Monic) (s : p.Separable) (hd : p.natDegree = n) :
    ∃ (T : Type) (_ : CommRing T) (_ : Nontrivial T) (_ : Algebra R T)
      (_ : Module.Finite R T) (_ : Module.Free R T) (_ : Algebra.Etale R T)
      (a : Fin n → T), p.map (algebraMap R T) = ∏ i, (X - C (a i)) := by
  induction n generalizing R with
  | zero =>
    refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, Fin.elim0, ?_⟩
    rw [h.natDegree_eq_zero.mp hd]
    simp
  | succ n ih =>
    let B := AdjoinRoot p
    have : Nontrivial B := (AdjoinRoot.nontrivial_iff_of_monic h).mpr
      (natDegree_pos_iff_degree_pos.mp (hd.symm ▸ Nat.succ_pos n))
    have : Module.Finite R B := h.finite_adjoinRoot
    have : Module.Free R B := h.free_adjoinRoot
    have : Algebra.Etale R B := TorusCharts.Spread.etale h s
    obtain ⟨q, hq⟩ : X - C (AdjoinRoot.root p) ∣ p.map (algebraMap R B) :=
      dvd_iff_isRoot.mpr (AdjoinRoot.isRoot_root p)
    have monic : q.Monic := (monic_X_sub_C (AdjoinRoot.root p)).of_mul_monic_left
      (hq ▸ h.map (algebraMap R B))
    have sep : q.Separable := by
      have hs : (p.map (algebraMap R B)).Separable := s.map
      rw [hq] at hs
      exact hs.of_mul_right
    have deg : q.natDegree = n := by
      rw [← h.natDegree_map (algebraMap R B), hq,
        (monic_X_sub_C _).natDegree_mul monic, natDegree_X_sub_C, add_comm] at hd
      exact Nat.succ.inj hd
    obtain ⟨T, _, _, _, _, _, _, a, ha⟩ := ih q monic sep deg
    let : Algebra R T := Algebra.compHom T (algebraMap R B)
    have : IsScalarTower R B T := IsScalarTower.of_algebraMap_eq' rfl
    refine ⟨T, inferInstance, inferInstance, inferInstance, .trans B T,
      .trans (S := B), .comp R B T, Fin.cons (algebraMap B T (AdjoinRoot.root p)) a, ?_⟩
    rw [IsScalarTower.algebraMap_eq R B T, ← map_map, hq, Polynomial.map_mul,
      Polynomial.map_sub, map_X, map_C, ha, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]

private theorem separated {T : Type} [CommRing T] {n : ℕ} (a : Fin n → T)
    (s : (∏ i, (X - C (a i))).Separable) (i j : Fin n) (hne : i ≠ j) :
    IsUnit (a i - a j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at s
  have h := s.isCoprime.of_prod_right j (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)
  simpa [isCoprime_zero_left] using h.map (evalRingHom (a i))

/-- A monic separable equation admits a full ordering by sections with
unit differences on a finite free étale, hence faithfully flat, cover. -/
theorem etale_split {R : Type} [CommRing R] [Nontrivial R]
    (p : R[X]) (h : p.Monic) (s : p.Separable) :
    ∃ (T : Type) (_ : CommRing T) (_ : Nontrivial T) (_ : Algebra R T)
      (_ : Module.Finite R T) (_ : Module.Free R T) (_ : Algebra.Etale R T)
      (a : Fin p.natDegree → T), p.map (algebraMap R T) = ∏ i, (X - C (a i)) ∧
        ∀ i j, i ≠ j → IsUnit (a i - a j) := by
  obtain ⟨T, _, _, _, _, _, _, a, ha⟩ := split_by_degree _ p h s rfl
  refine ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, a, ha, separated a ?_⟩
  rw [← ha]
  exact s.map

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
