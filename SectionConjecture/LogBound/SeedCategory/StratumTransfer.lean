import SectionConjecture.LogBound.SeedCategory.PivotStrata
import SectionConjecture.LogBound.Active.Indices

/-!
# Doubt 2/3: the pivot stratum and `sp` at an internal centre

Part of #2721 (doubt 3 of #3672, S2, the input `StandardTree`, item (2) and the step from it to
(P-b)). A column representation `A` over `R⟦X⟧` of one step of a Laurent flag is fixed first,
together with ordinary specializations `φ n : R →+* ℂ` at the lifted centres. If all of them lie
on one pivot stratum `(k, ν, I, J)` (`Pivot.OnStratum`, #3681) for the retained `n`, then at every
internal index of the retained set the internal specialization `ψ` (the transfer of `φ` at that
index) lies on the same stratum. `sp` of the specialized step is then spanned by the pivot vectors
of `ψ` (`Pivot.sp_map_step`), and these are the transfers of the ordinary pivot vectors: the
pivot vectors are leading Cramer ratios of finitely many coefficients.

* `coeff_eq_zero_transfer`, `coeff_ne_zero_transfer`, `coeffs_eq_zero_transfer`,
  `coeff_div_transfer`: single coefficient conditions, finitely many together
  (`Filter.eventually_all`), and quotients.
* `onStratum_transfer`: the stratum transfers. The proof goes through the literal finite list of
  tests `Pivot.Tests N` of `Pivot.exists_stratum`; each test is an equation or inequation of one
  coefficient, so it transfers.
* `pivotVec_transfer`, `pivotVecs_transfer`: the pivot vectors of `ψ` are the transferred
  ordinary pivot vectors.
* `sp_transfer`: hence `sp` of the step specialized by `ψ`, mapped by `f`, is spanned by the
  transferred ordinary pivot vectors.

Not here: the column representation `A` of the tree below `Z₀` and the identification of the
generated internal flag with `spec ψ A` (`StandardTree`, items (1) and (3)).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedCategory.Pivot

noncomputable section

open PowerSeries
open scoped LaurentSeries
open _root_.OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
open OAI.AlgebraicGeometry.ZilberPink Nonstandard
open SectionConjecture.LogBound.Active.Stage (test)

variable {R : Type} [CommRing R] {m r : Type} [Fintype m] [Fintype r]

/-- A vanishing coefficient transfers: if `φ n c = 0` on the retained lifts, then the transfer
of `φ · c` vanishes at every internal index of the retained set. -/
theorem coeff_eq_zero_transfer (φ : ℕ → R →+* ℂ) (retained : Set ℕ) (c : R)
    (h : ∀ n ∈ retained, φ n c = 0) :
    ∀ᵂ M, ∀ [BaseArith M] (i : ★ ℕ), test retained i → (✧(φ i c) : ★ ℂ) = 0 := by
  eventually M =>
  intro _ i hi
  unfold test at hi
  obtain ⟨E, hE⟩ : ∃ E : ★ ℂ, E = ✧(φ i c) := ⟨_, rfl⟩
  rw [← hE]
  transfer [hi, hE]
  subst hE
  exact h _ hi

/-- A nonvanishing coefficient transfers. -/
theorem coeff_ne_zero_transfer (φ : ℕ → R →+* ℂ) (retained : Set ℕ) (c : R)
    (h : ∀ n ∈ retained, φ n c ≠ 0) :
    ∀ᵂ M, ∀ [BaseArith M] (i : ★ ℕ), test retained i → (✧(φ i c) : ★ ℂ) ≠ 0 := by
  eventually M =>
  intro _ i hi
  unfold test at hi
  obtain ⟨E, hE⟩ : ∃ E : ★ ℂ, E = ✧(φ i c) := ⟨_, rfl⟩
  rw [← hE]
  transfer [hi, hE]
  subst hE
  exact h _ hi

/-- A quotient of two coefficients transfers. -/
theorem coeff_div_transfer (φ : ℕ → R →+* ℂ) (c d : R) :
    ∀ᵂ M, ∀ [BaseArith M] (i : ★ ℕ),
      (✧(φ i c / φ i d) : ★ ℂ) = (✧(φ i c) : ★ ℂ) / ✧(φ i d) := by
  eventually M =>
  intro _ i
  obtain ⟨E, hE⟩ : ∃ E : ★ ℂ, E = ✧(φ i c / φ i d) := ⟨_, rfl⟩
  obtain ⟨E₁, hE₁⟩ : ∃ E : ★ ℂ, E = ✧(φ i c) := ⟨_, rfl⟩
  obtain ⟨E₂, hE₂⟩ : ∃ E : ★ ℂ, E = ✧(φ i d) := ⟨_, rfl⟩
  rw [← hE, ← hE₁, ← hE₂]
  transfer [hE, hE₁, hE₂]
  subst hE hE₁ hE₂
  rfl

/-- Finitely many vanishing coefficients transfer together. -/
theorem coeffs_eq_zero_transfer (φ : ℕ → R →+* ℂ) (retained : Set ℕ) {ι : Type} [Finite ι]
    (c : ι → R) (h : ∀ x, ∀ n ∈ retained, φ n (c x) = 0) :
    ∀ᵂ M, ∀ [BaseArith M] (i : ★ ℕ), test retained i → ∀ x, (✧(φ i (c x)) : ★ ℂ) = 0 := by
  have H := Filter.eventually_all.mpr fun x => coeff_eq_zero_transfer φ retained (c x) (h x)
  refine H.mono fun M hM => ?_
  intro _ _ i hi x
  exact hM x i hi

/-- **The stratum transfers.** If the ordinary specializations `φ n` lie on the stratum
`(k, ν, I, J)` for the retained `n`, then every internal specialization `ψ` which is the transfer
of `φ` at an internal index of the retained set lies on the same stratum. -/
theorem onStratum_transfer [IsNoetherianRing R] (A : Matrix m r R⟦X⟧) (φ : ℕ → R →+* ℂ)
    (retained : Set ℕ) (hne : retained.Nonempty) {k ν : ℕ} {I : Fin k → m} {J : Fin k → r}
    (h : ∀ n ∈ retained, OnStratum A (φ n) k ν I J) :
    ∀ᵂ M, ∀ [BaseArith M] (i : ★ ℕ), test retained i → ∀ ψ : R →+* ★ ℂ,
      (∀ c, ψ c = ✧(φ i c)) → OnStratum A ψ k ν I J := by
  obtain ⟨N, hN⟩ := exists_stratum A
  have hT : ∀ n ∈ retained, Tests N A (φ n) k ν I J := fun n hn =>
    ((hN (φ n)).2 k ν I J).mp (h n hn)
  obtain ⟨n₀, hn₀⟩ := hne
  have hrank := coeffs_eq_zero_transfer φ retained
    (fun x : (Fin (k + 1) → m) × (Fin (k + 1) → r) × Fin (N + 1) =>
      coeff (x.2.2 : ℕ) (minor A x.1 x.2.1))
    (fun x n hn => (hT n hn).rank x.1 x.2.1 x.2.2 (Nat.lt_succ_iff.mp x.2.2.isLt))
  have hlow := coeffs_eq_zero_transfer φ retained
    (fun x : (Fin k → m) × (Fin k → r) × Fin ν => coeff (x.2.2 : ℕ) (minor A x.1 x.2.1))
    (fun x n hn => (hT n hn).low x.1 x.2.1 x.2.2 x.2.2.isLt)
  have hpiv := coeff_ne_zero_transfer φ retained (coeff ν (minor A I J))
    (fun n hn => (hT n hn).pivot)
  eventually M =>
  intro _ i hi ψ hψ
  refine ((hN ψ).2 k ν I J).mpr ⟨(hT n₀ hn₀).size, (hT n₀ hn₀).order, ?_, ?_, ?_⟩
  · intro I' J' j hj
    rw [hψ]
    exact (‡hrank) i hi ⟨I', J', ⟨j, Nat.lt_succ_of_le hj⟩⟩
  · intro I' J' j hj
    rw [hψ]
    exact (‡hlow) i hi ⟨I', J', ⟨j, hj⟩⟩
  · rw [hψ]
    exact (‡hpiv) i hi

omit [Fintype m] [Fintype r] in
/-- **The pivot vectors transfer**, one entry. -/
theorem pivotVec_transfer (A : Matrix m r R⟦X⟧) (φ : ℕ → R →+* ℂ) {k : ℕ} (ν : ℕ)
    (I : Fin k → m) (J : Fin k → r) (t : Fin k) (a : m) :
    ∀ᵂ M, ∀ [BaseArith M] (i : ★ ℕ) (ψ : R →+* ★ ℂ), (∀ c, ψ c = ✧(φ i c)) →
      pivotVec A ψ ν I J t a = ✧(pivotVec A (φ i) ν I J t a) := by
  have hd := coeff_div_transfer φ (coeff ν (minor A (Function.update I t a) J))
    (coeff ν (minor A I J))
  eventually M =>
  intro _ i ψ hψ
  unfold pivotVec
  rw [hψ, hψ]
  exact ((‡hd) i).symm

omit [Fintype r] in
/-- The pivot vectors transfer, all entries at once. -/
theorem pivotVecs_transfer (A : Matrix m r R⟦X⟧) (φ : ℕ → R →+* ℂ) {k : ℕ} (ν : ℕ)
    (I : Fin k → m) (J : Fin k → r) :
    ∀ᵂ M, ∀ [BaseArith M] (i : ★ ℕ) (ψ : R →+* ★ ℂ), (∀ c, ψ c = ✧(φ i c)) →
      pivotVec A ψ ν I J = fun t a => ✧(pivotVec A (φ i) ν I J t a) := by
  have H := Filter.eventually_all.mpr fun x : Fin k × m =>
    pivotVec_transfer A φ ν I J x.1 x.2
  refine H.mono fun M hM => ?_
  intro _ _ i ψ hψ
  funext t a
  exact hM (t, a) i ψ hψ

/-- **`sp` at the internal centre.** On the stratum of the retained ordinary centres, `sp` of the
step specialized by the internal `ψ` and mapped by `f` is spanned by the transferred ordinary
pivot vectors (`sp_map_step` at `ψ`). -/
theorem sp_transfer [IsNoetherianRing R] {n : Type} [Fintype n] (f : Matrix m n R)
    (C : Matrix n r R⟦X⟧) (φ : ℕ → R →+* ℂ) (retained : Set ℕ) (hne : retained.Nonempty)
    {k ν : ℕ} {I : Fin k → m} {J : Fin k → r}
    (h : ∀ n ∈ retained, OnStratum (f.map (algebraMap R R⟦X⟧) * C) (φ n) k ν I J) :
    ∀ᵂ M, ∀ [BaseArith M] (i : ★ ℕ), test retained i → ∀ ψ : R →+* ★ ℂ,
      (∀ c, ψ c = ✧(φ i c)) → ∀ (F : ModuleFlag (★ ℂ)⸨X⸩ n) (j : ℤ),
      F j = Submodule.span (★ ℂ)⸨X⸩ (Set.range fun t a => spec ψ C a t) →
      (ModuleFlag.map (castL (f.map ψ)) F).sp j = Submodule.span (★ ℂ)
        (Set.range fun t a => (✧(pivotVec (f.map (algebraMap R R⟦X⟧) * C) (φ i) ν I J t a) :
          ★ ℂ)) := by
  have hs := onStratum_transfer (f.map (algebraMap R R⟦X⟧) * C) φ retained hne h
  have hp := pivotVecs_transfer (f.map (algebraMap R R⟦X⟧) * C) φ ν I J
  eventually M =>
  intro _ i hi ψ hψ F j hF
  rw [sp_map_step ψ f C F j hF ((‡hs) i hi ψ hψ), (‡hp) i ψ hψ]

end

end SectionConjecture.LogBound.SeedCategory.Pivot
