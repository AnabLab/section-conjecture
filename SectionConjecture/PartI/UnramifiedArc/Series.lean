import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.MvPowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.RingTheory.AdicCompletion.Pi

/-!
# Adic lifting for integral power series

Draft §2, proof of Lemma 2.5 (`intnorms.tex`, lines 365–416).
-/

namespace SectionConjecture.LocalCover

/-- If the constants surject modulo `π` in a `(π)`-adically complete ring, evaluation at `π`
gives a surjection from the formal power series ring. -/
theorem exists_surjective_powerSeries_eval {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (π : S) [IsAdicComplete (Ideal.span {π}) S]
    (h : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {π})).comp f)) :
    ∃ v : PowerSeries R →+* S,
      Function.Surjective v ∧ v.comp PowerSeries.C = f ∧ v PowerSeries.X = π := by
  let : WithIdeal R := ⟨⊥⟩
  let : WithIdeal S := ⟨Ideal.span {π}⟩
  have hadic : IsAdic (Ideal.span {π} : Ideal S) := rfl
  have hcomplete := hadic.isAdicComplete_iff.mp inferInstance
  let : CompleteSpace S := hcomplete.1
  let : T2Space S := hcomplete.2
  have hf : Continuous f :=
    (WithIdeal.uniformContinuous_of_map_le (f := f) (by
      change (⊥ : Ideal R).map f ≤ Ideal.span {π}
      rw [Ideal.map_bot]
      exact bot_le)).continuous
  have hπ : PowerSeries.HasEval π :=
    WithIdeal.isTopologicallyNilpotent_of_mem (by
      change π ∈ (Ideal.span {π} : Ideal S)
      exact Ideal.mem_span_singleton_self π)
  let v : PowerSeries R →+* S := PowerSeries.eval₂Hom hf hπ
  have hX : v PowerSeries.X = π := by
    simp only [v, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_X]
  have hC (r : R) : v (PowerSeries.C r) = f r := by
    simp only [v, PowerSeries.coe_eval₂Hom, PowerSeries.eval₂_C]
  refine ⟨v, ?_, RingHom.ext hC, hX⟩
  have hmap : (Ideal.span {(PowerSeries.X : PowerSeries R)}).map v = Ideal.span {π} := by
    rw [Ideal.map_span, Set.image_singleton, hX]
  have : IsHausdorff ((Ideal.span {(PowerSeries.X : PowerSeries R)}).map v) S := by
    rw [hmap]
    infer_instance
  apply surjective_of_mk_map_comp_surjective (I := Ideal.span {PowerSeries.X}) v
  rw [hmap]
  intro y
  obtain ⟨r, hr⟩ := h y
  exact ⟨PowerSeries.C r, by simpa only [RingHom.comp_apply, hC] using hr⟩

end SectionConjecture.LocalCover

namespace SectionConjecture.LocalCover

open IsLocalRing PowerSeries

private theorem maximalIdeal_powerSeries_eq (R : Type*) [CommRing R] [IsLocalRing R] :
    maximalIdeal (PowerSeries R) =
      (maximalIdeal R).map PowerSeries.C ⊔ Ideal.span {PowerSeries.X} := by
  have hc (f : PowerSeries R) :
      f ∈ maximalIdeal (PowerSeries R) ↔ constantCoeff f ∈ maximalIdeal R :=
    not_congr isUnit_iff_constantCoeff
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro f hf
    rw [eq_X_mul_shift_add_const f]
    rw [add_comm]
    exact Submodule.add_mem_sup
      (Ideal.mem_map_of_mem PowerSeries.C ((hc f).mp hf))
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self PowerSeries.X))
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    exact (hc (PowerSeries.C a)).mpr (by simpa only [constantCoeff_C] using ha)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact (hc PowerSeries.X).mpr (by simp)

private theorem coeff_mem_of_mem_maximalIdeal_pow {R : Type*} [CommRing R] [IsLocalRing R]
    (n i : ℕ) {f : PowerSeries R} (hf : f ∈ maximalIdeal (PowerSeries R) ^ (n + (i + 1))) :
    coeff i f ∈ maximalIdeal R ^ n := by
  rw [maximalIdeal_powerSeries_eq] at hf
  obtain ⟨g, hg, t, ht, rfl⟩ := Submodule.mem_sup.mp (Ideal.sup_pow_add_le_pow_sup_pow hf)
  rw [← Ideal.map_pow] at hg
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ht
  rw [map_add, X_pow_dvd_iff.mp ht i (Nat.lt_succ_self _), add_zero]
  exact MvPowerSeries.coeff_mem_of_mem_map_C (σ := Unit) hg (Finsupp.single () i)

private theorem mem_maximalIdeal_pow_of_coeff_mem {R : Type*} [CommRing R] [IsLocalRing R]
    (n : ℕ) {f : PowerSeries R} (hf : ∀ i < n, coeff i f ∈ maximalIdeal R ^ n) :
    f ∈ maximalIdeal (PowerSeries R) ^ n := by
  have hX : (PowerSeries.X : PowerSeries R) ∈ maximalIdeal (PowerSeries R) := by
    rw [maximalIdeal_powerSeries_eq]
    exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hC : (maximalIdeal R ^ n).map PowerSeries.C ≤ maximalIdeal (PowerSeries R) ^ n := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (by rw [maximalIdeal_powerSeries_eq]; exact le_sup_left) _
  have htrunc : (f.trunc n : PowerSeries R) ∈ maximalIdeal (PowerSeries R) ^ n := by
    rw [trunc_apply, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Ideal.sum_mem _ fun i hi ↦ ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial,
      monomial_eq_C_mul_X_pow]
    exact Ideal.mul_mem_right _ _ (hC (Ideal.mem_map_of_mem PowerSeries.C
      (hf i (Finset.mem_Ico.mp hi).2)))
  rw [eq_X_pow_mul_shift_add_trunc n f]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hX n)) htrunc

/-- Formal power series over a complete Noetherian local ring are adically complete
with respect to every proper ideal. -/
theorem isAdicComplete_powerSeries_of_ne_top {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] (I : Ideal (PowerSeries R))
    (hI : I ≠ ⊤) : IsAdicComplete I (PowerSeries R) := by
  refine { toIsHausdorff := IsHausdorff.of_isLocalRing I _ hI, prec' := ?_ }
  intro f hf
  have hsub {m n : ℕ} (hmn : m ≤ n) : f m - f n ∈ I ^ m := by
    simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hf hmn
  have hseq (i : ℕ) : ∀ {m n : ℕ}, m ≤ n →
      coeff i (f (m + (i + 1))) ≡ coeff i (f (n + (i + 1)))
        [SMOD ((maximalIdeal R) ^ m • (⊤ : Submodule R R))] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← map_sub]
    apply coeff_mem_of_mem_maximalIdeal_pow
    exact Ideal.pow_right_mono (le_maximalIdeal hI) _
      (hsub (Nat.add_le_add_right hmn (i + 1)))
  choose c hc using fun i : ℕ ↦
    IsPrecomplete.prec' (I := maximalIdeal R) (fun n ↦ coeff i (f (n + (i + 1)))) (hseq i)
  refine ⟨PowerSeries.mk c, fun n ↦ ?_⟩
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply IsHausdorff.haus (I := maximalIdeal (PowerSeries R))
    (M := PowerSeries R ⧸ (I ^ n)) inferInstance
  intro l
  let j := n + l + l
  have hj : n ≤ j := by dsimp [j]; omega
  have hjl : f j - PowerSeries.mk c ∈ maximalIdeal (PowerSeries R) ^ l := by
    apply mem_maximalIdeal_pow_of_coeff_mem
    intro i hi
    have hl : l ≤ j - (i + 1) := by dsimp [j]; omega
    have hji : j - (i + 1) + (i + 1) = j := by dsimp [j]; omega
    have h := hc i (j - (i + 1))
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hji] at h
    simpa only [map_sub, PowerSeries.coeff_mk] using Ideal.pow_le_pow_right hl h
  rw [SModEq.zero, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
  change Ideal.Quotient.mk (I ^ n) (f n - PowerSeries.mk c) ∈
    (maximalIdeal (PowerSeries R) ^ l).map (Ideal.Quotient.mk (I ^ n))
  have he : Ideal.Quotient.mk (I ^ n) (f n) = Ideal.Quotient.mk (I ^ n) (f j) :=
    Ideal.Quotient.eq.mpr (hsub hj)
  rw [map_sub, he, ← map_sub]
  exact Ideal.mem_map_of_mem _ hjl

end SectionConjecture.LocalCover

namespace SectionConjecture.LocalCover

private theorem exists_uniformizer_expansion_mod_pow {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (π : S)
    (hf : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {π})).comp f))
    (n : ℕ) (y : S) :
    ∃ (c : Fin n → R) (z : S), y = (∑ i, f (c i) * π ^ (i : ℕ)) + π ^ n * z := by
  induction n generalizing y with
  | zero => exact ⟨Fin.elim0, y, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := hf (Ideal.Quotient.mk _ y)
    have ha' : y - f a ∈ Ideal.span {π} := Ideal.Quotient.eq.mp ha.symm
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp ha'
    obtain ⟨c, t, ht⟩ := ih z
    let c' : Fin (n + 1) → R := Fin.cons a c
    refine ⟨c', t, ?_⟩
    calc
      y = f a + π * z := by rw [← hz, add_sub_cancel]
      _ = (∑ i : Fin (n + 1), f (c' i) * π ^ (i : ℕ)) + π ^ (n + 1) * t := by
        rw [ht, Fin.sum_univ_succ]
        simp only [c', Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one,
          pow_succ', mul_add, Finset.mul_sum, mul_assoc, mul_left_comm, add_assoc]

/-- If the constants surject modulo `π` and `π^e ∈ (p)`, then the first `e` powers of `π`
span the target as a module over the `p`-adically complete coefficient ring. -/
theorem exists_sum_uniformizer (p : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (π : S) (e : ℕ) (hdiv : (p : S) ∣ π ^ e)
    (hf : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {π})).comp f))
    [IsAdicComplete (Ideal.span {(p : R)}) R] [IsAdicComplete (Ideal.span {(p : S)}) S]
    (y : S) : ∃ c : Fin e → R, ∑ i, f (c i) * π ^ (i : ℕ) = y := by
  let : Algebra R S := f.toAlgebra
  let I : Ideal R := Ideal.span {(p : R)}
  have hI : I.map (algebraMap R S) = Ideal.span {(p : S)} := by
    change (Ideal.span {(p : R)}).map f = _
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have : IsHausdorff I S := IsHausdorff.map_algebraMap_iff.mp (by rw [hI]; infer_instance)
  let F : (Fin e → R) →ₗ[R] S := Fintype.linearCombination R fun i ↦ π ^ (i : ℕ)
  have hs : Function.Surjective F := by
    apply surjective_of_mkQ_comp_surjective (I := I)
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨c, t, ht⟩ := exists_uniformizer_expansion_mod_pow f π hf e x
    refine ⟨c, ?_⟩
    change Submodule.Quotient.mk (F c) = Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, hI,
      Ideal.mem_span_singleton]
    change (p : S) ∣ (∑ i, f (c i) * π ^ (i : ℕ)) - x
    rw [ht, sub_add_eq_sub_sub, sub_self, zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left hdiv _)
  exact hs y

end SectionConjecture.LocalCover
