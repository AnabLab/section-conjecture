import SectionConjecture.LogBound.SeedCategory.FiniteSteps
import SectionConjecture.LogBound.SeedCategory.StepComparison

/-!
# A single lift of the centre for the entire Laurent flag

For #2721. The one-step comparison gives a common stratum at a specified
step. We select representatives before the world and take a finite
intersection. At a stage the same coefficient homomorphism works at every
integer, including when the number of columns depends on the step.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.Pivot

open OAI.AlgebraicGeometry.ZilberPink Nonstandard
open SectionConjecture.LogBound.Active.Stage (test)
open scoped LaurentSeries PowerSeries
open _root_.OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

variable {R ι n m : Type} [CommRing R] [Fintype m] [Fintype n]
  [IsNoetherianRing R] [Finite ι] {F : FlagFamily R n}

/-- Choose finitely many matrices over the ordinary ring. One lift ψ works
at every step. At each step the ordinary column test and the ordinary pivot
test hold at the same internal index as the span comparison. -/
theorem FiniteSteps.compare (steps : FiniteSteps F) (cols : ∀ j, HasColumns F j)
    (π : MvPolynomial ι ℚ →+* R) (hπ : Function.Surjective π)
    (f : Matrix m n R) (φ : ℕ → R →+* ℂ) :
    ∃ (U : Set ℤ) (_ : U.Finite) (r α : U → Type)
      (_ : ∀ u, Fintype (r u)) (_ : ∀ u, Finite (α u))
      (A : ∀ u, α u → Matrix n (r u) R⟦X⟧),
    ∀ᵂ M, ∀ [BaseArith M] (i : ★ ℕ) {K : Type} [Field K] [CharZero K]
      (τ : K →+* ★ ℂ) (x : ι → K), (∀ b, τ (x b) = ✧(φ i (π (MvPolynomial.X b)))) →
      ∃ ψ : R →+* K, (∀ b, ψ (π (MvPolynomial.X b)) = x b) ∧
      ∀ j : ℤ, ∃ (u : U) (a : α u) (k ν : ℕ) (I : Fin k → m) (J : Fin k → r u),
        (∀ l, F ℂ (φ l) j = F ℂ (φ l) u) ∧
        F K ψ j = Submodule.span K⸨X⸩ (Set.range fun t z => spec ψ (A u a) z t) ∧
        test {l | F ℂ (φ l) j =
          Submodule.span ℂ⸨X⸩ (Set.range fun t z => spec (φ l) (A u a) z t)} i ∧
        test {l | OnStratum (f.map (algebraMap R R⟦X⟧) * A u a) (φ l) k ν I J} i ∧
        (ModuleFlag.map (castL (f.map ψ)) (F K ψ)).sp.vecScale τ j = Submodule.span (★ ℂ)
          (Set.range fun t z =>
            (✧(pivotVec (f.map (algebraMap R R⟦X⟧) * A u a) (φ i) ν I J t z) : ★ ℂ)) := by
  classical
  obtain ⟨U, hU, reps⟩ := steps.representatives
  let := hU.fintype
  choose r α fr fa A h using fun u : U => (cols u).compare π hπ f φ
  refine ⟨U, hU, r, α, fr, fa, A, ?_⟩
  have hl := lift_at_centre φ π hπ ∅ Set.finite_empty
  refine (hl.and (Filter.eventually_all.mpr h)).mono ?_
  intro M ev _ _ i K _ _ τ x hx
  obtain ⟨ψ, hψ, _⟩ := ev.1 i τ x hx
  refine ⟨ψ, hψ, fun j => ?_⟩
  obtain ⟨j', hj', eq⟩ := reps j
  let u : U := ⟨j', hj'⟩
  obtain ⟨ψ', hψ', a, k, ν, I, J, col, ordinary, stratum, comp⟩ := ev.2 u i τ x hx
  have he := lift_at_centre_unique π hπ fun b => (hψ' b).trans (hψ b).symm
  subst ψ'
  refine ⟨u, a, k, ν, I, J, fun l => (eq (φ l)).symm, (eq ψ).symm.trans col, ?_, stratum, ?_⟩
  · simp_rw [← eq]
    exact ordinary
  · unfold ModuleFlag.vecScale ModuleFlag.sp ModuleFlag.integral ModuleFlag.map
    rw [← eq ψ]
    exact comp

end SectionConjecture.LogBound.SeedCategory.Pivot
