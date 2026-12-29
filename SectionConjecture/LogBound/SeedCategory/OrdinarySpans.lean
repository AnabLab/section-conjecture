import SectionConjecture.LogBound.SeedCategory.AllSteps

/-!
# One finite list of ordinary spanning vectors for the two readings

For #2721 and the active central flag in #2098. The length and the entries
of every candidate list are fixed before choosing a world. Which list works
may depend on the point and on the filtration step. This permits finite
transfer of subsequent period and frame identities for the ordinary spans.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.Pivot

open OAI.AlgebraicGeometry.ZilberPink Nonstandard
open SectionConjecture.LogBound.Active.Stage (test)
open scoped LaurentSeries PowerSeries
open _root_.OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

variable {R ι m n r : Type} [CommRing R] [Fintype n] [Fintype m] [Fintype r]
  {F : FlagFamily R n}

private theorem test_nonempty :
    ∀ᵂ M, ∀ (i : ★ ℕ) (U : Set ℕ), test U i → U.Nonempty := by
  have h : ∀ᵂ M, ∀ i : ★ ℕ, ¬ test ∅ i := by
    eventually M =>
    intro i
    unfold test
    transfer
    simp
  refine h.mono ?_
  intro M hm _ i U hu
  by_contra he
  rw [Set.not_nonempty_iff_eq_empty.mp he] at hu
  exact hm i hu

omit [Fintype m] [Fintype r] in
private theorem ordinary_test (φ : ℕ → R →+* ℂ) (F : FlagFamily R n) (j : ℤ)
    (f : Matrix m n R) (A : Matrix n r R⟦X⟧) {k : ℕ} (ν : ℕ)
    (I : Fin k → m) (J : Fin k → r) :
    ∀ᵂ M, ∀ i : ★ ℕ,
      test {l | F ℂ (φ l) j =
        Submodule.span ℂ⸨X⸩ (Set.range fun t z => spec (φ l) A z t)} i →
      test {l | OnStratum (f.map (algebraMap R R⟦X⟧) * A) (φ l) k ν I J} i →
      test {l | (ModuleFlag.map (castL (f.map (φ l))) (F ℂ (φ l))).sp j =
        Submodule.span ℂ (Set.range
          (pivotVec (f.map (algebraMap R R⟦X⟧) * A) (φ l) ν I J))} i := by
  let U := {l | F ℂ (φ l) j =
    Submodule.span ℂ⸨X⸩ (Set.range fun t z => spec (φ l) A z t)}
  let V := {l | OnStratum (f.map (algebraMap R R⟦X⟧) * A) (φ l) k ν I J}
  let W := {l | (ModuleFlag.map (castL (f.map (φ l))) (F ℂ (φ l))).sp j =
    Submodule.span ℂ (Set.range (pivotVec (f.map (algebraMap R R⟦X⟧) * A) (φ l) ν I J))}
  have h : U ∩ V ∩ V ⊆ W := by
    intro l hl
    exact sp_map_step (φ l) f A (F ℂ (φ l)) j hl.1.1 hl.2
  eventually M =>
  intro i u v
  exact ‡(test_of_inter₃ h) i u v v

variable [IsNoetherianRing R] [Finite ι]

/-- Ordinary spanning vectors for the entire specialized flag. In particular the
number of possible valuation orders is bounded before the stage. Both spans
use the same list at the original index. -/
theorem FiniteSteps.spans (steps : FiniteSteps F) (cols : ∀ j, HasColumns F j)
    (π : MvPolynomial ι ℚ →+* R) (hπ : Function.Surjective π)
    (f : Matrix m n R) (φ : ℕ → R →+* ℂ) :
    ∃ (T : Type) (_ : Finite T) (d : T → ℕ) (v : ∀ a, ℕ → Fin (d a) → m → ℂ),
    ∀ᵂ M, ∀ [BaseArith M] (i : ★ ℕ) {K : Type} [Field K] [CharZero K]
      (τ : K →+* ★ ℂ) (x : ι → K), (∀ b, τ (x b) = ✧(φ i (π (MvPolynomial.X b)))) →
      ∃ ψ : R →+* K, (∀ b, ψ (π (MvPolynomial.X b)) = x b) ∧
      ∀ j : ℤ, ∃ a : T,
        test {l | (ModuleFlag.map (castL (f.map (φ l))) (F ℂ (φ l))).sp j =
          Submodule.span ℂ (Set.range (v a l))} i ∧
        (ModuleFlag.map (castL (f.map ψ)) (F K ψ)).sp.vecScale τ j = Submodule.span (★ ℂ)
          (Set.range fun t z => (✧(v a i t z) : ★ ℂ)) := by
  classical
  obtain ⟨U, hU, r, α, fr, fa, A, cmp⟩ := steps.compare cols π hπ f φ
  let := hU.fintype
  let B (u : U) (a : α u) := f.map (algebraMap R R⟦X⟧) * A u a
  choose N hN using fun (u : U) (a : α u) => exists_stratum (B u a)
  let T := Σ u : U, Σ a : α u, Strata m (r u) (N u a)
  let d : T → ℕ := fun a => a.2.2.1
  let v : ∀ a : T, ℕ → Fin (d a) → m → ℂ := fun ⟨u, a, _, ν, I, J⟩ l =>
    pivotVec (B u a) (φ l) ν I J
  refine ⟨T, inferInstance, d, v, ?_⟩
  have h := Filter.eventually_all.mpr fun (q : T) =>
    ordinary_test φ F q.1 f (A q.1 q.2.1) (q.2.2.2.1 : ℕ) q.2.2.2.2.1 q.2.2.2.2.2
  refine ((cmp.and test_nonempty).and h).mono ?_
  intro M ev _ _ i K _ _ τ x hx
  obtain ⟨ψ, he, all⟩ := ev.1.1 i τ x hx
  refine ⟨ψ, he, fun j => ?_⟩
  obtain ⟨u, a, k, ν, I, J, e, _, ho, hs, cp⟩ := all j
  obtain ⟨l, hl⟩ := ev.1.2 i _ hs
  have ht := ((hN u a (φ l)).2 k ν I J).mp hl
  let q : T := ⟨u, a, ⟨k, Nat.lt_succ_of_le (ht.size.trans (min_le_left _ _))⟩,
    ⟨ν, Nat.lt_succ_of_le ht.order⟩, I, J⟩
  refine ⟨q, ?_, cp⟩
  simp_rw [e] at ho
  unfold ModuleFlag.sp ModuleFlag.integral ModuleFlag.map
  simp_rw [e]
  exact ev.2 q i ho hs

end SectionConjecture.LogBound.SeedCategory.Pivot
