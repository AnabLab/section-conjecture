import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz

namespace SectionConjecture.Standard

open MvPolynomial

/-- The height of the ideal of the origin is at least the number of variables. -/
private theorem height_vanishingIdeal_origin {k ι : Type} [Field k] [Fintype ι] :
    (Fintype.card ι : ℕ∞) ≤ (vanishingIdeal k {(0 : ι → k)}).height := by
  classical
  let e := Fintype.equivFin ι
  let kill (j : ℕ) : MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=
    aeval (fun i ↦ if (e i).val < j then 0 else X i)
  let P (j : ℕ) := RingHom.ker (kill j).toRingHom
  have hkill (j : ℕ) (i : ι) :
      kill j (X i) = if (e i).val < j then 0 else X i := aeval_X _ _
  have hP (j : ℕ) : (P j).IsPrime := RingHom.ker_isPrime _
  have hmono (j : ℕ) (hj : j < Fintype.card ι) : P j < P (j + 1) := by
    have hcomp : (kill (j + 1)).comp (kill j) = kill (j + 1) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, hkill j]
      split_ifs with hi
      · simp [hkill, show (e i).val < j + 1 by omega]
      · rfl
    apply lt_of_le_of_ne
    · intro x hx
      have hx' : kill j x = 0 := hx
      change kill (j + 1) x = 0
      rw [← hcomp, AlgHom.comp_apply, hx', map_zero]
    · intro h
      let i := e.symm ⟨j, hj⟩
      have hi : (e i).val = j := by simp [i]
      have hmem : X i ∈ P (j + 1) := by
        change kill (j + 1) (X i) = 0
        simp [hkill, hi]
      rw [← h] at hmem
      change kill j (X i) = 0 at hmem
      simp [hkill, hi] at hmem
  have hlower (j : ℕ) (hj : j ≤ Fintype.card ι) : (j : ℕ∞) ≤ (P j).height := by
    induction j with
    | zero => simp
    | succ j ih =>
        rw [Nat.cast_succ]
        exact (add_le_add_left (ih (Nat.le_of_succ_le hj)) 1).trans
          (Ideal.height_add_one_le_of_lt_of_isPrime (hmono j (by omega)))
  have hcomp (j : ℕ) :
      (aeval (0 : ι → k)).comp (kill j) = aeval (0 : ι → k) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, hkill, aeval_X, Pi.zero_apply]
    split_ifs
    · exact map_zero _
    · exact aeval_X _ _
  have hle (j : ℕ) : P j ≤ vanishingIdeal k {(0 : ι → k)} := by
    intro x hx
    have hx' : kill j x = 0 := hx
    rw [mem_vanishingIdeal_singleton_iff, ← hcomp j, AlgHom.comp_apply, hx', map_zero]
  exact (hlower _ le_rfl).trans (Ideal.height_mono (hle _))

/-- Over an algebraically closed field, a system of homogeneous equations of positive
degree with fewer equations than variables has a nonzero common solution. -/
theorem exists_ne_zero_of_isHomogeneous {k ι κ : Type} [Field k] [IsAlgClosed k]
    [Fintype ι] [Fintype κ] {n : ℕ} (hn : 0 < n) (f : κ → MvPolynomial ι k)
    (hf : ∀ i, (f i).IsHomogeneous n) (hcard : Fintype.card κ < Fintype.card ι) :
    ∃ x : ι → k, x ≠ 0 ∧ ∀ i, MvPolynomial.eval x (f i) = 0 := by
  classical
  let s := Finset.univ.image f
  let I := Ideal.span (s : Set (MvPolynomial ι k))
  let m := vanishingIdeal k {(0 : ι → k)}
  have hm : m.IsPrime := inferInstanceAs (vanishingIdeal k {(0 : ι → k)}).IsPrime
  by_contra h
  have hzero : zeroLocus k I = {(0 : ι → k)} := by
    rw [show I = Ideal.span (s : Set (MvPolynomial ι k)) from rfl, zeroLocus_span]
    ext x
    constructor
    · intro hx
      apply Set.mem_singleton_iff.mpr
      by_contra hne
      refine h ⟨x, hne, fun i ↦ ?_⟩
      exact hx (f i) (Finset.mem_image_of_mem f (Finset.mem_univ _))
    · intro hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      intro g hg
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg)
      rw [aeval_zero]
      exact (hf i).coeff_eq_zero (d := 0) (by simpa using hn.ne)
  have hrad : I.radical = m := (vanishingIdeal_zeroLocus_eq_radical I).symm.trans
    (congrArg (vanishingIdeal k) hzero)
  have hmin : m ∈ I.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, hrad]
    exact ⟨⟨hm, le_rfl⟩, fun _ hj _ ↦ hj.2⟩
  have hup : m.height ≤ (s.card : ℕ∞) := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have hlow : (Fintype.card ι : ℕ∞) ≤ m.height := height_vanishingIdeal_origin
  have hle : Fintype.card ι ≤ s.card := by exact_mod_cast hlow.trans hup
  exact hcard.not_ge (hle.trans (Finset.card_image_le.trans (by simp)))

end SectionConjecture.Standard
