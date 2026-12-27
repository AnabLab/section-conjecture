import SectionConjecture.LogBound.SeedCategory.StepColumns
import SectionConjecture.LogBound.SeedCategory.CoefficientLift

/-!
# The same filtration step on the ordinary and internal sides

For #2721, StandardTree items 1–3. A family of column matrices may be needed,
since the rank can change at special points. The vanishing pattern selects
one matrix on both sides. We apply #3813 only after proving this agreement.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.Pivot

open OAI.AlgebraicGeometry.ZilberPink Nonstandard
open SectionConjecture.LogBound.Active.Stage (test)
open scoped LaurentSeries PowerSeries
open _root_.OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

variable {R ι : Type} [CommRing R]

private theorem test_one (φ : ℕ → R →+* ℂ) (u : R) (P : Prop) :
    ∀ᵂ M, ∀ [BaseArith M] (i : ★ ℕ), ((✧(φ i u) : ★ ℂ) = 0 ↔ P) →
      test {l | φ l u = 0 ↔ P} i := by
  by_cases h : P
  · simp only [h, iff_true]
    exact test_of_coeff_eq_zero φ u
  · simp only [h, iff_false]
    exact test_of_coeff_ne_zero φ u

private theorem test_pattern (φ : ℕ → R →+* ℂ) (S : Set R) (hS : S.Finite)
    (U : Set ℕ) :
    ∀ᵂ M, ∀ [BaseArith M] (i : ★ ℕ) {K : Type} [Field K] (τ : K →+* ★ ℂ)
      (ψ : R →+* K), (∀ u ∈ S, τ (ψ u) = ✧(φ i u)) →
      (∀ l, (∀ u ∈ S, φ l u = 0 ↔ ψ u = 0) → l ∈ U) → test U i := by
  classical
  let := hS.fintype
  let V (P : Set S) (u : S) := {l | φ l u = 0 ↔ u ∈ P}
  have H (P : Set S) :
      ∀ᵂ M, ∀ [BaseArith M] (i : ★ ℕ), (∀ u : S, (✧(φ i u.val) : ★ ℂ) = 0 ↔ u ∈ P) →
        test (⋂ u, V P u) i := by
    have cond := Filter.eventually_all.mpr fun u : S => test_one φ u (u ∈ P)
    refine (cond.and (test_iInter (V P))).mono ?_
    intro M ev _ _ i h
    exact ev.2 i fun u => ev.1 u i (h u)
  have lower (P : Set S) :
      ∀ᵂ M, ∀ i : ★ ℕ, (⋂ u, V P u) ⊆ U → test (⋂ u, V P u) i → test U i := by
    by_cases h : (⋂ u, V P u) ⊆ U
    · eventually M =>
      intro i _ ht
      unfold test at *
      transfer [ht]
      exact h ht
    · eventually M =>
      exact fun _ h' => (h h').elim
  refine ((Filter.eventually_all.mpr H).and (Filter.eventually_all.mpr lower)).mono ?_
  intro M ev _ _ i K _ τ ψ he hu
  let P : Set S := {u | ψ u.val = 0}
  apply ev.2 P i
  · intro l hl
    exact hu l fun u h => Set.mem_iInter.mp hl ⟨u,h⟩
  · apply ev.1 P i
    intro u
    rw [← he u u.property]
    exact map_eq_zero_iff τ τ.injective

variable {n m : Type} [Fintype m] [Fintype n] [IsNoetherianRing R] [Finite ι]

/-- Simultaneous comparison. At the internal centre there are columns with the
right span, and those very columns work on the corresponding ordinary test.
The second test places the same indices on the pivot stratum for the map.
Thus the two ordinary tests imply the ordinary `sp_map_step` formula. -/
theorem HasColumns.compare {F : FlagFamily R n} {j : ℤ} (h : HasColumns F j)
    (π : MvPolynomial ι ℚ →+* R) (hπ : Function.Surjective π)
    (f : Matrix m n R) (φ : ℕ → R →+* ℂ) :
    ∃ (r α : Type) (_ : Fintype r) (_ : Finite α) (A : α → Matrix n r R⟦X⟧),
    ∀ᵂ M, ∀ [BaseArith M] (i : ★ ℕ) {K : Type} [Field K] [CharZero K]
      (τ : K →+* ★ ℂ) (x : ι → K), (∀ b, τ (x b) = ✧(φ i (π (MvPolynomial.X b)))) →
      ∃ ψ : R →+* K, (∀ b, ψ (π (MvPolynomial.X b)) = x b) ∧
      ∃ (a : α) (k ν : ℕ) (I : Fin k → m) (J : Fin k → r),
        F K ψ j = Submodule.span K⸨X⸩ (Set.range fun t z => spec ψ (A a) z t) ∧
        test {l | F ℂ (φ l) j =
          Submodule.span ℂ⸨X⸩ (Set.range fun t z => spec (φ l) (A a) z t)} i ∧
        test {l | OnStratum (f.map (algebraMap R R⟦X⟧) * A a) (φ l) k ν I J} i ∧
        (ModuleFlag.map (castL (f.map ψ)) (F K ψ)).sp.vecScale τ j = Submodule.span (★ ℂ)
          (Set.range fun t z =>
            (✧(pivotVec (f.map (algebraMap R R⟦X⟧) * A a) (φ i) ν I J t z) : ★ ℂ)) := by
  obtain ⟨r, α, fr, fi, A, S, hS, cols⟩ := h
  refine ⟨r, α, fr, fi, A, ?_⟩
  have lift := lift_at_centre φ π hπ S hS
  have all := Filter.eventually_all.mpr fun a => sp_of_coordinates π hπ f (A a) φ
  have tests := Filter.eventually_all.mpr fun a => test_pattern φ S hS
    {l | F ℂ (φ l) j = Submodule.span ℂ⸨X⸩ (Set.range fun t z => spec (φ l) (A a) z t)}
  refine ((lift.and all).and tests).mono ?_
  intro M ev _ _ i K _ _ τ x hx
  obtain ⟨ψ, hψ, read⟩ := ev.1.1 i τ x hx
  obtain ⟨a, ha⟩ := cols ψ
  obtain ⟨ψ', hψ', comp⟩ := ev.1.2 a i τ x hx
  have eq := lift_at_centre_unique π hπ fun b => (hψ' b).trans (hψ b).symm
  subst ψ'
  have hc := ha ψ fun _ _ => Iff.rfl
  rw [Matrix.range_mulVecLin] at hc
  obtain ⟨k, ν, I, J, ht, hm⟩ := comp (F K ψ) j hc
  refine ⟨ψ, hψ, a, k, ν, I, J, hc, ev.2 a i τ ψ read ?_, ht, hm⟩
  intro l hl
  have h' := ha (φ l) hl
  rw [Matrix.range_mulVecLin] at h'
  exact h'

end SectionConjecture.LogBound.SeedCategory.Pivot
