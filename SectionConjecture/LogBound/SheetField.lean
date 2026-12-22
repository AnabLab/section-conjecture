import SectionConjecture.LogBound.Locus
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Function fields at the distinguished centres

The independent subtuple remains independent after algebraic extension of
the constants. The remaining coordinates are algebraic over this rational
function field, by the nonzero derivative in the Lean approximation input.
-/

open Filter Topology MvPolynomial IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Elim
open OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation

namespace SectionConjecture.LogBound.Approximation

noncomputable section

variable {p m : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {x : ι → ℂ_[p]}
  {idx : Fin m → ι}

/-- Descend the specialized polynomial to any field containing the
selected coordinates. Its derivative has strictly positive norm. -/
theorem coordinate_witness (f : Family x idx) (K : Type) [Field K] [Algebra K ℂ_[p]]
    (a : Fin m → K) (ha : ∀ i, algebraMap K ℂ_[p] (a i) = x (idx i)) (n : ℕ) (j : ι) :
    ∃ Q : Polynomial K, Q ≠ 0 ∧ Polynomial.aeval (f.w n j) Q = 0 ∧ Q.natDegree ≤ f.H n := by
  obtain ⟨P, hp, _, _, hr, hd⟩ := (f.sheet n).root j
  let e := IsScalarTower.toAlgHom ℤ K ℂ_[p]
  have he : atTuple (x ∘ idx) P = (atTuple a P).map (algebraMap K ℂ_[p]) := by
    ext i
    rw [coeff_atTuple, Polynomial.coeff_map, coeff_atTuple]
    change _ = e _
    rw [comp_aeval_apply]
    have hfn : (fun i => e (a i)) = x ∘ idx := funext ha
    rw [hfn]
  refine ⟨atTuple a P, ?_, ?_, (natDegree_atTuple a P).trans hp⟩
  · intro h
    rw [he, h, Polynomial.map_zero, Polynomial.derivative_zero, Polynomial.eval_zero, norm_zero] at hd
    exact (Real.exp_pos _).not_ge hd
  · rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← he]
    exact hr

theorem coordinate_algebraic (f : Family x idx) (K : Type) [Field K] [Algebra K ℂ_[p]]
    (a : Fin m → K) (ha : ∀ i, algebraMap K ℂ_[p] (a i) = x (idx i)) (n : ℕ) (j : ι) :
    IsAlgebraic K (f.w n j) := by
  obtain ⟨Q, h, e, _⟩ := coordinate_witness f K a ha n j
  exact ⟨Q, h, e⟩

theorem coordinate_degree (f : Family x idx) (K : Type) [Field K] [Algebra K ℂ_[p]]
    (a : Fin m → K) (ha : ∀ i, algebraMap K ℂ_[p] (a i) = x (idx i)) (n : ℕ) (j : ι) :
    Module.finrank K (adjoin K {f.w n j}) ≤ f.H n := by
  obtain ⟨Q, h, e, hdeg⟩ := coordinate_witness f K a ha n j
  have hi : IsAlgebraic K (f.w n j) := ⟨Q, h, e⟩
  rw [adjoin.finrank hi.isIntegral]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ e) h).trans hdeg

/-- Uniform degree bound without requiring linear disjointness of the roots. -/
theorem tuple_degree {K L : Type} [Field K] [Field L] [Algebra K L] (u : ι → L) (H : ℕ)
    (h : ∀ i, Module.finrank K (adjoin K {u i}) ≤ H) :
    Module.finrank K (adjoin K (Set.range u)) ≤ H ^ Fintype.card ι := by
  have bound (s : Finset ι) : Module.finrank K (adjoin K (u '' (s : Set ι))) ≤ H ^ s.card := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.image_empty, adjoin_empty, IntermediateField.finrank_bot,
        Finset.card_empty, pow_zero]
    | @insert i s hi ih =>
      rw [Finset.coe_insert, Set.image_insert_eq, ← Set.singleton_union, adjoin_union,
        Finset.card_insert_of_notMem hi, pow_succ']
      exact (finrank_sup_le _ _).trans (Nat.mul_le_mul (h i) ih)
  have h' := bound Finset.univ
  rw [Finset.coe_univ, Set.image_univ, Finset.card_univ] at h'
  exact h'

namespace Centres

variable (s : Centres x)

/-- The common transcendence parameters of the approximation covers. -/
def base : Fin s.m → ℂ_[p] := enlarged x s.b s.t ∘ s.idx

theorem independent (k : Type) [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    [Algebra k ℂ_[p]] : AlgebraicIndependent k s.base :=
  s.family.indep.extendScalars k

theorem point_algebraic (K : Type) [Field K] [Algebra K ℂ_[p]]
    (hb : ∀ i, s.base i ∈ Set.range (algebraMap K ℂ_[p])) (n : ℕ) (j : ι) :
    IsAlgebraic K (s.point n j) := by
  choose a ha using hb
  unfold point recover
  rw [div_eq_mul_inv]
  exact (coordinate_algebraic s.family K a ha n (some j)).mul
    ((isAlgebraic_natCast p).pow s.b).inv

/-- The field extension for the affine image graph is finite. -/
theorem graph_finite (k : Type) [Field k] [Algebra k ℂ_[p]] (n : ℕ) :
    FiniteDimensional (adjoin k (Set.range s.base))
      (adjoin (adjoin k (Set.range s.base)) (Set.range (s.point n))) := by
  refine finiteDimensional_adjoin ?_
  rintro _ ⟨j, rfl⟩
  apply IsAlgebraic.isIntegral
  refine s.point_algebraic _ (fun i => ?_) n j
  exact ⟨⟨s.base i, subset_adjoin k _ ⟨i, rfl⟩⟩, rfl⟩

/-- The degree of the field of the original tuple over the independent
parameters is at most H to a fixed power. -/
theorem graph_degree (k : Type) [Field k] [Algebra k ℂ_[p]] (n : ℕ) :
    Module.finrank (adjoin k (Set.range s.base))
      (adjoin (adjoin k (Set.range s.base)) (Set.range (s.point n))) ≤
      s.family.H n ^ Fintype.card ι := by
  let E := adjoin k (Set.range s.base)
  let a : Fin s.m → E := fun i => ⟨s.base i, subset_adjoin k _ ⟨i, rfl⟩⟩
  apply tuple_degree
  intro i
  have hi := coordinate_algebraic s.family E a (fun _ => rfl) n (some i)
  have := adjoin.finiteDimensional hi.isIntegral
  have hmem : s.point n i ∈ adjoin E {s.family.w n (some i)} := by
    unfold point recover
    exact div_mem (mem_adjoin_simple_self _ _) (pow_mem (IntermediateField.natCast_mem _ _) _)
  exact (finrank_le_of_le_right (adjoin_simple_le_iff.mpr hmem)).trans
    (coordinate_degree s.family E a (fun _ => rfl) n (some i))

theorem graph_subpower (k : Type) [Field k] [Algebra k ℂ_[p]] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (Module.finrank (adjoin k (Set.range s.base))
        (adjoin (adjoin k (Set.range s.base)) (Set.range (s.point n))) : ℝ) ≤
        (s.family.k n : ℝ) ^ ε := by
  let d := Fintype.card ι + 1
  have hd : 0 < (d : ℝ) := by unfold d; positivity
  filter_upwards [s.family.subpower (ε / d) (by positivity)] with n hn
  have h₁ := (s.graph_degree k n).trans
    (Nat.pow_le_pow_right (s.family.hH n) (Nat.le_succ _))
  have h₂ := pow_le_pow_left₀ (by positivity) hn d
  rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ hd.ne'] at h₂
  exact le_trans (by exact_mod_cast h₁) h₂

end Centres
end
end SectionConjecture.LogBound.Approximation
