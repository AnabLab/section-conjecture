import SectionConjecture.Masser.S8.Poincare.Regular.Generic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# S8b (v). Regularity of the Poincaré projections: density of algebraic points

For `E` abelian and defined over `ℚ̄`, every form not vanishing on `E` is nonzero at some
point of `E` with algebraic coordinates (`exists_isAlgPt_ne`).

Write `q = Σ cᵢ qᵢ` with `qᵢ` over `ℚ̄` and `cᵢ` linearly independent over `ℚ̄`
(`exists_decomp_qbar`); some `qᵢ` does not vanish on `E`. By the Nullstellensatz over `ℚ̄`, applied
to the equations of `E` over `ℚ̄`, `qᵢ` does not vanish at some algebraic point `b` of `E`;
then `q(b) = Σ cᵢ qᵢ(b) ≠ 0` by independence, as the `qⱼ(b)` are algebraic.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open MvPolynomial OAI.NumberTheory.ShaFiniteness

namespace SectionConjecture.Masser.S8b

noncomputable section

variable {σ : Type}

/-- Splitting a polynomial along a `ℚ̄`-basis of the span of its coefficients. -/
theorem exists_decomp_qbar (q : MvPolynomial σ ℂ) :
    ∃ (r : ℕ) (c : Fin r → ℂ) (Q : Fin r → MvPolynomial σ ℂ), (∀ i, Q i ∈ polyIn σ alg) ∧
      (∀ i m, (Q i).coeff m ≠ 0 → q.coeff m ≠ 0) ∧ q = ∑ i, C (c i) * Q i ∧
      ∀ a : Fin r → ℂ, (∀ i, a i ∈ alg) → ∑ i, a i * c i = 0 → ∀ i, a i = 0 := by
  classical
  set V : Submodule alg ℂ := Submodule.span alg (q.coeffs : Set ℂ)
  have : FiniteDimensional alg V := FiniteDimensional.span_finset alg q.coeffs
  set b := Module.finBasis alg V
  set coord : Fin (Module.finrank alg V) → ℂ → ℂ := fun i z =>
    if h : z ∈ V then ((b.repr ⟨z, h⟩ i : alg) : ℂ) else 0
  have hcoord : ∀ i z, coord i z ∈ alg := fun i z => by
    simp only [coord]
    split_ifs
    exacts [(b.repr _ i).2, zero_mem _]
  set Q : Fin (Module.finrank alg V) → MvPolynomial σ ℂ := fun i =>
    ∑ m ∈ q.support, monomial m (coord i (q.coeff m))
  have hQc : ∀ i m, (Q i).coeff m = if m ∈ q.support then coord i (q.coeff m) else 0 := by
    intro i m
    simp only [Q, coeff_sum, coeff_monomial]
    exact Finset.sum_ite_eq' _ _ _
  refine ⟨Module.finrank alg V, fun i => (b i : ℂ), Q, fun i => ?_, fun i m hm => ?_, ?_, ?_⟩
  · refine mem_polyIn.mpr fun m => ?_
    rw [hQc]
    split_ifs
    exacts [hcoord _ _, zero_mem _]
  · rw [hQc] at hm
    split_ifs at hm with h
    · exact mem_support_iff.mp h
    · exact absurd rfl hm
  · ext m
    simp only [coeff_sum, coeff_C_mul, hQc]
    by_cases hm : m ∈ q.support
    · simp only [hm, ↓reduceIte]
      have hV : q.coeff m ∈ V :=
        Submodule.subset_span (coeff_mem_coeffs m (mem_support_iff.mp hm))
      have := congrArg Subtype.val (b.sum_repr ⟨q.coeff m, hV⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, MvPolynomial.coeff] at this
      simp only [coord, hV, ↓reduceDIte]
      conv_lhs => rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, mul_comm]
      rfl
    · simp only [hm, ↓reduceIte, mul_zero, Finset.sum_const_zero]
      exact (notMem_support_iff.mp hm)
  · intro a ha hsum i
    have hli := Fintype.linearIndependent_iff.mp b.linearIndependent
      (fun i => (⟨a i, ha i⟩ : alg)) (by
        apply Subtype.ext
        simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
        rw [← hsum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def]
        rfl) i
    exact congrArg Subtype.val hli

variable [Fintype σ] {E : ProjGroup σ}

/-- A form over `ℚ̄` not vanishing on `E` does not vanish at some algebraic point. -/
theorem exists_isAlgPt_ne_of_mem (hE : E.IsAbelian) (hQ : E.IsDefinedOverQbar)
    {q : MvPolynomial σ ℂ} {n : ℕ} (hn : 1 ≤ n) (hq : q.IsHomogeneous n)
    (hqa : q ∈ polyIn σ alg) (hq' : ∃ y, eval (E.ι y).rep q ≠ 0) :
    ∃ b : E.G, PS.IsAlgPt (E.ι b) ∧ eval (E.ι b).rep q ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨S, hSa, hSh, hS⟩, -⟩ := hQ
  have hcl : closure (Set.range E.ι) = Set.range E.ι := (show IsClosed _ from hE).closure_eq
  have hSv : ∀ s ∈ S, ∀ y : E.G, eval (E.ι y).rep s = 0 := by
    intro s hs y
    have : E.ι y ∈ closure (Set.range E.ι) := subset_closure ⟨y, rfl⟩
    rw [hS] at this
    exact this s hs
  have : IsAlgClosure ℚ alg := algebraicClosure.isAlgClosure (F := ℚ) (E := ℂ)
  have : IsAlgClosed alg := IsAlgClosure.isAlgClosed ℚ
  have hpre : ∀ p ∈ polyIn σ alg, ∃ p' : MvPolynomial σ alg, map (algebraMap alg ℂ) p' = p :=
    fun p hp => hp
  choose! pre hpre' using hpre
  set I : Ideal (MvPolynomial σ alg) :=
    Ideal.span ((fun s => pre s) '' (S : Set (MvPolynomial σ ℂ)))
  have hmapv : ∀ (p : MvPolynomial σ alg) (v : σ → alg),
      eval (fun i => (v i : ℂ)) (map (algebraMap alg ℂ) p) = (aeval v p : alg) := by
    intro p v
    rw [eval_map, aeval_def, ← coe_eval₂Hom, ← coe_eval₂Hom]
    change _ = (algebraMap alg ℂ) (eval₂Hom (algebraMap alg alg) v p)
    rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
    rfl
  have hvan : pre q ∈ MvPolynomial.vanishingIdeal alg (MvPolynomial.zeroLocus alg I) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro v hv
    rw [MvPolynomial.mem_zeroLocus_iff] at hv
    set v' : σ → ℂ := fun i => (v i : ℂ)
    by_cases hv0 : v' = 0
    · have h00 : eval (0 : σ → ℂ) q = 0 := by
        have := eval_smul_of_isHomogeneous hq (0 : ℂ) (0 : σ → ℂ)
        simpa [zero_pow (by omega : n ≠ 0)] using this
      have := hmapv (pre q) v
      rw [hpre' q hqa, show (fun i => (v i : ℂ)) = v' from rfl, hv0, h00] at this
      exact Subtype.ext this.symm
    · have hmem : PS.mk v' hv0 ∈ Set.range E.ι := by
        rw [← hcl, hS, PS.mk_mem_zeroLocus_iff hSh]
        intro s hs
        have := hmapv (pre s) v
        rw [hpre' s (mem_polyIn_alg (hSa s hs))] at this
        rw [show v' = fun i => (v i : ℂ) from rfl, this,
          hv _ (Ideal.subset_span ⟨s, hs, rfl⟩)]
        rfl
      obtain ⟨b, hb⟩ := hmem
      have halg : PS.IsAlgPt (E.ι b) :=
        ⟨v', hv0, fun i => mem_algebraicClosure_iff.mp (v i).2, hb.symm⟩
      have h1 := (PS.eval_rep_eq_zero_iff hq hb.symm).mp (hcon b halg)
      have := hmapv (pre q) v
      rw [hpre' q hqa, show (fun i => (v i : ℂ)) = v' from rfl, h1] at this
      exact Subtype.ext this.symm
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hvan
  obtain ⟨N, hN⟩ := hvan
  have hspan : ∀ y : E.G, ∀ p ∈ I, eval (E.ι y).rep (map (algebraMap alg ℂ) p) = 0 := by
    intro y p hp
    have : I ≤ RingHom.ker ((eval (E.ι y).rep).comp (map (algebraMap alg ℂ))) := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨s, hs, rfl⟩
      change eval _ (map _ (pre s)) = 0
      rw [hpre' s (mem_polyIn_alg (hSa s hs))]
      exact hSv s hs y
    exact this hp
  obtain ⟨y, hy⟩ := hq'
  apply hy
  have := hspan y _ hN
  rw [map_pow, hpre' q hqa, map_pow] at this
  exact eq_zero_of_pow_eq_zero this

/-- **Algebraic points are dense**: a form not vanishing on `E` does not vanish at some
algebraic point of `E`. -/
theorem exists_isAlgPt_ne (hE : E.IsAbelian) (hQ : E.IsDefinedOverQbar)
    {q : MvPolynomial σ ℂ} {n : ℕ} (hq : q.IsHomogeneous n)
    (hq' : ∃ y, eval (E.ι y).rep q ≠ 0) :
    ∃ b : E.G, PS.IsAlgPt (E.ι b) ∧ eval (E.ι b).rep q ≠ 0 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨c, rfl⟩ : ∃ c, q = C c :=
      ⟨q.coeff 0, totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hq.totalDegree_le)⟩
    obtain ⟨y, hy⟩ := hq'
    exact ⟨0, hQ.2.1, by simpa using hy⟩
  obtain ⟨r, c, Q, hQa, hQs, hqQ, hind⟩ := exists_decomp_qbar q
  have hQh : ∀ i, (Q i).IsHomogeneous n := fun i m hm => hq (hQs i m hm)
  have hev : ∀ v, eval v q = ∑ i, c i * eval v (Q i) := fun v => by
    conv_lhs => rw [hqQ]
    simp [map_sum]
  obtain ⟨i, y, hiy⟩ : ∃ i y, eval (E.ι y).rep (Q i) ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨y, hy⟩ := hq'
    exact hy (by rw [hev]; simp [h])
  obtain ⟨b, hb, hbi⟩ := exists_isAlgPt_ne_of_mem hE hQ hn (hQh i) (hQa i) ⟨y, hiy⟩
  refine ⟨b, hb, fun h0 => ?_⟩
  obtain ⟨v, hv, hva, hvb⟩ := hb
  have h1 : eval v q = 0 := (PS.eval_rep_eq_zero_iff hq hvb).mp h0
  have hvi : ∀ j, eval v (Q j) ∈ alg := fun j =>
    eval_mem_of_mem_polyIn (hQa j) fun k => mem_algebraicClosure_iff.mpr (hva k)
  have := hind (fun j => eval v (Q j)) hvi (by
    rw [← h1, hev]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _) i
  exact hbi ((PS.eval_rep_eq_zero_iff (hQh i) hvb).mpr this)

end

end SectionConjecture.Masser.S8b
