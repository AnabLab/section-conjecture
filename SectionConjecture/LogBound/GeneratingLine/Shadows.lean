import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Abel
import SectionConjecture.LogBound.GeneratingLine.Patches
import SectionConjecture.LogBound.GeneratingLine.Starting
import SectionConjecture.LogBound.GeneratingLine.Tracks

/-!
One rational formula for a finite family of based loops. The correction
for a given loop approximates its displacement from the auxiliary point
on a diameter. On every other track the correction is uniformly small.
-/

set_option autoImplicit false

noncomputable section
open scoped unitInterval
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {E : Type} [Field E] [Algebra E ℂ] {ι : Type} [Fintype ι]

variable {c : ι → E}

private def clock (s : ℝ) : I := Set.projIcc 0 1 zero_le_one (s + 1/2)

private theorem clock_zero {s : ℝ} (h : s ≤ -1/2) : clock s = 0 :=
  Set.projIcc_of_le_left zero_le_one (by linarith : s + 1/2 ≤ (0 : ℝ))

private theorem clock_one {s : ℝ} (h : 1/2 ≤ s) : clock s = 1 :=
  Set.projIcc_of_right_le zero_le_one (by linarith : (1 : ℝ) ≤ s + 1/2)

private theorem clock_on {s : ℝ} (u : I)
    (h : (s ≤ -1/2 ∧ u = 0) ∨ (1/2 ≤ s ∧ u = 1) ∨ ((u : ℝ) = s + 1/2)) :
    clock s = u := by
  rcases h with ⟨hl, rfl⟩ | ⟨hr, rfl⟩ | he
  · exact clock_zero hl
  · exact clock_one hr
  · unfold clock
    rw [← he, Set.projIcc_of_mem _ u.property]

/-- Each correction follows one loop and is uniformly small on every other track. -/
theorem patches (dense : DenseRange (algebraMap E ℂ))
    {J : Type} [Fintype J] [DecidableEq J]
    (γ : J → Path (algebraMap E ℂ ∘ c) (algebraMap E ℂ ∘ c))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (w : J → Path (1 : ℂ) 1) (u : J → C(I, I)) (Q : J → Patch E ι),
      (∀ j, u j 0 = 0 ∧ u j 1 = 1) ∧ ∀ j t, 1 ≤ ‖w j t‖ ∧ ∀ k,
        aeval (w j t) (Q k).D ≠ 0 ∧
        ‖(Q k).val (w j t) -
           (if k = j then γ j (u j t) - (algebraMap E ℂ ∘ c) else 0)‖ < ε := by
  let e := Fintype.equivFin J
  let ix (j : J) := (e j).val
  let a (j : J) := 4 + 6 * ix j
  have ha (j : J) : (centre (ix j) : ℂ) = (a j : ℂ) := by simp [centre, a]
  choose w u h using fun j => track (ix j)
  let S := ⋃ j, Set.range (w j)
  have hS : IsCompact S := isCompact_iUnion fun j => isCompact_range (w j).continuous
  let f (j : J) (s : ℝ) := γ j (clock s) - (algebraMap E ℂ ∘ c)
  have hf (j : J) : Continuous (f j) := by
    have hc : Continuous clock := by unfold clock; fun_prop
    exact ((γ j).continuous.comp hc).sub continuous_const
  have hf₀ (j : J) (s : ℝ) (hs : 1/2 ≤ |s|) : f j s = 0 := by
    rcases le_abs.mp hs with hp | hn
    · simp [f, clock_one hp]
    · simp [f, clock_zero (by linarith : s ≤ -1/2)]
  choose Q ho hd using fun j => exists_patch dense (a j) (Nat.le_add_right _ _)
    (f j) (hf j) (hf₀ j) S hS ε hε
  refine ⟨w, u, Q, fun j => ⟨(h j).1, (h j).2.1⟩, fun j t => ?_⟩
  obtain ⟨hw, hsep, hal⟩ := (h j).2.2 t
  have hwS : w j t ∈ S := Set.mem_iUnion.mpr ⟨j, t, rfl⟩
  refine ⟨hw, fun k => ?_⟩
  by_cases hkj : k = j
  · subst k
    rw [ite_eq_left rfl]
    rcases hal with ⟨hfar, he⟩ | ⟨s, hs, hw', hu⟩
    · rw [ha] at hfar
      have hzero : γ j (u j t) = algebraMap E ℂ ∘ c := by
        rcases he with he | he <;> simp [he]
      rw [hzero, sub_self, sub_zero]
      exact ho j _ hwS hfar
    · rw [ha] at hw'
      rw [hw']
      simpa only [f, clock_on _ hu] using hd j s hs
  · rw [ite_eq_right hkj, sub_zero]
    apply ho k _ hwS
    rw [← ha]
    exact hsep _ (fun he => hkj (e.injective (Fin.ext he)))

/-- The loops will be the finite generating loops on one factor at a time.
Adjoin i to the fixed number field for the density assumption if necessary. -/
theorem exists_formula (dense : DenseRange (algebraMap E ℂ))
    (c v : ι → E) (K : Set (ι → ℂ)) (hK : IsCompact K)
    {J : Type} [Finite J] (γ : J → Path (algebraMap E ℂ ∘ c) (algebraMap E ℂ ∘ c))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ P : Formula c v, Shadows P K γ δ := by
  classical
  let := Fintype.ofFinite J
  let ε := δ / (Fintype.card J + 1 : ℝ)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨P, hP⟩ := exists_base c v K hK ε hε
  obtain ⟨w, u, Q, hu, hQ⟩ := patches dense γ ε hε
  let S := ⋃ j, Set.range (w j)
  have hPd (z : ℂ) (hz : z ∈ S) : aeval z P.D ≠ 0 := by
    obtain ⟨j, t, rfl⟩ := Set.mem_iUnion.mp hz
    exact (hP _ (hQ j t).1).1
  have hQd (k : J) (z : ℂ) (hz : z ∈ S) : aeval z (Q k).D ≠ 0 := by
    obtain ⟨j, t, rfl⟩ := Set.mem_iUnion.mp hz
    exact ((hQ j t).2 k).1
  obtain ⟨R, hR⟩ := P.plus_sum S hPd Q hQd Finset.univ
  refine ⟨R, fun j => ⟨w j, u j, (hu j).1, (hu j).2, fun t => ?_⟩⟩
  have hr := hR (w j t) (Set.mem_iUnion.mpr ⟨j, t, rfl⟩)
  refine ⟨(hQ j t).1, hr.1, fun b hb => ?_⟩
  let y := algebraMap E ℂ ∘ c
  let err (k : J) := (Q k).val (w j t) - (if k = j then γ j (u j t) - y else 0)
  have hsum : ‖∑ k, err k‖ ≤ Fintype.card J * ε := by
    refine (norm_sum_le _ _).trans ?_
    simpa using (Finset.sum_le_sum (s := Finset.univ)
      (fun k _ => (show ‖err k‖ < ε from ((hQ j t).2 k).2).le))
  have heq : R.atPoint b (w j t) - γ j (u j t) =
      (P.atPoint b (w j t) - y) + ∑ k, err k := by
    rw [hr.2]
    simp only [err, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    abel
  rw [heq]
  refine (norm_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le
    ((hP _ (hQ j t).1).2 b hb) hsum).trans_eq ?_)
  rw [← one_add_mul, add_comm]
  exact mul_div_cancel₀ _ (by positivity)

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
