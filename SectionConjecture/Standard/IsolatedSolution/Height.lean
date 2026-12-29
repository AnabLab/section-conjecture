import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Polynomial.Basic

/-!
# A prime below a prescribed solution of a square polynomial system

For the lifting step in §5 of *The p-adic section conjecture*, work over a
Noetherian domain with a specified nonzero prime. Substituting the coordinates
of the prescribed section one at a time gives a chain of prime ideals. The
prime over the special point lies strictly above this chain, so it is not
minimal over the equations of the square system.
-/

set_option autoImplicit false

namespace SectionConjecture.Standard.IsolatedSolution

open MvPolynomial

variable {R ι : Type*} [CommRing R] [IsDomain R] [Fintype ι]

/-- Fixing all the coordinates and then reducing the coefficients modulo
a nonzero prime gives a prime of height strictly greater than the number
of coordinates. -/
theorem card_lt_height_comap_eval (p : Ideal R) [p.IsPrime] (hp : p ≠ ⊥) (c : ι → R) :
    (Fintype.card ι : ℕ∞) < (p.comap (eval c)).height := by
  classical
  let e (s : Finset ι) : MvPolynomial ι R →+* MvPolynomial ι R :=
    eval₂Hom C fun i ↦ if i ∈ s then C (c i) else X i
  have hcomp {s t : Finset ι} (h : s ⊆ t) : (e t).comp (e s) = e t := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [e]
    · intro i
      by_cases hi : i ∈ s
      · simp [e, hi, h hi]
      · simp [e, hi]
  have hstep (s : Finset ι) (i : ι) (hi : i ∉ s) :
      RingHom.ker (e s) < RingHom.ker (e (insert i s)) := by
    refine SetLike.lt_iff_le_and_exists.mpr ⟨?_, X i - C (c i), ?_, ?_⟩
    · intro f hf
      rw [RingHom.mem_ker] at hf ⊢
      have he := RingHom.congr_fun (hcomp (Finset.subset_insert i s)) f
      rw [RingHom.comp_apply, hf, map_zero] at he
      exact he.symm
    · rw [RingHom.sub_mem_ker_iff]
      simp [e]
    · intro h
      rw [RingHom.sub_mem_ker_iff] at h
      have h' : c i + 1 = c i := by
        simpa [e, hi] using congrArg (eval fun _ : ι ↦ c i + 1) h
      exact one_ne_zero (add_left_cancel (h'.trans (add_zero _).symm))
  have hheight (s : Finset ι) : (s.card : ℕ∞) ≤ (RingHom.ker (e s)).height := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have : (RingHom.ker (e s)).IsPrime := RingHom.ker_isPrime _
      have : (RingHom.ker (e (insert i s))).IsPrime := RingHom.ker_isPrime _
      rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      exact (add_le_add ih (le_refl (1 : ℕ∞))).trans
        (Ideal.height_add_one_le_of_lt_of_isPrime (hstep s i hi))
  have hlast : RingHom.ker (e Finset.univ) < p.comap (eval c) := by
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
    refine SetLike.lt_iff_le_and_exists.mpr ⟨?_, C r, ?_, ?_⟩
    · have hc : (eval c).comp (e Finset.univ) = eval c := by
        apply MvPolynomial.ringHom_ext
        · intro a
          simp [e]
        · intro i
          simp [e]
      intro f hf
      rw [Ideal.mem_comap, ← hc, RingHom.comp_apply, RingHom.mem_ker.mp hf, map_zero]
      exact p.zero_mem
    · simpa only [Ideal.mem_comap, eval_C] using hr
    · simpa only [RingHom.mem_ker, e, eval₂Hom_C] using
        (show (C r : MvPolynomial ι R) ≠ 0 from C_ne_zero.mpr hr0)
  have : (RingHom.ker (e Finset.univ)).IsPrime := RingHom.ker_isPrime _
  have : (p.comap (eval c)).IsPrime := Ideal.comap_isPrime _ _
  have h := Ideal.height_add_one_le_of_lt_of_isPrime hlast
  have hcard : (Fintype.card ι : ℕ∞) ≤ (RingHom.ker (e Finset.univ)).height := by
    simpa only [Finset.card_univ] using hheight Finset.univ
  have hs := ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self (Fintype.card ι))
  rw [Nat.cast_succ] at hs
  exact hs.trans_le ((add_le_add hcard (le_refl (1 : ℕ∞))).trans h)

/-- A solution modulo a nonzero prime of at most as many equations as
unknowns admits a strict generalization still solving all the equations. -/
theorem exists_prime_lt_comap_eval_of_card_le [IsNoetherianRing R]
    {κ : Type*} [Fintype κ] (p : Ideal R) [p.IsPrime] (hp : p ≠ ⊥) (c : ι → R)
    (F : κ → MvPolynomial ι R) (hcard : Fintype.card κ ≤ Fintype.card ι)
    (hF : ∀ i, eval c (F i) ∈ p) :
    ∃ P : Ideal (MvPolynomial ι R), P.IsPrime ∧ P < p.comap (eval c) ∧
      ∀ i, F i ∈ P := by
  classical
  let s := Finset.univ.image F
  have hle : Ideal.span (s : Set (MvPolynomial ι R)) ≤ p.comap (eval c) := by
    apply Ideal.span_le.mpr
    intro f hf
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show f ∈ Finset.univ.image F from hf)
    exact hF i
  have : (p.comap (eval c)).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨P, hP, hPm⟩ := Ideal.exists_minimalPrimes_le hle
  have hsize : s.card ≤ Fintype.card ι := calc
    s.card ≤ (Finset.univ : Finset κ).card := Finset.card_image_le
    _ = Fintype.card κ := Finset.card_univ
    _ ≤ Fintype.card ι := hcard
  have hlt : P.height < (p.comap (eval c)).height :=
    ((Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP).trans
      (ENat.natCast_le_natCast.mpr hsize)).trans_lt (card_lt_height_comap_eval p hp c)
  refine ⟨P, hP.1.1, lt_of_le_of_ne hPm (fun he ↦ hlt.ne (congrArg Ideal.height he)), fun i ↦ ?_⟩
  exact hP.1.2 (Ideal.subset_span (show F i ∈ s from Finset.mem_image_of_mem F (Finset.mem_univ i)))

end SectionConjecture.Standard.IsolatedSolution
