import SectionConjecture.LogBound.SeedCategory.PivotStrata
import SectionConjecture.LogBound.Active.Indices

/-!
# Doubt 2/3: the pivot stratum and `sp` at an internal centre

Part of #2721 (doubt 3 of #3672, S2): the finite stratum comparison from the input
`StandardTree` (items (2) and (3)) to (P-b). A column representation `C` over `R⟦X⟧` of one step of
a Laurent flag is fixed first, together with ordinary specializations `φ l : R →+* ℂ` at the
lifted centres. At an internal index `i`, the generated flag is the column span of `spec ψ C` for
an internal specialization `ψ : R →+* K` into a field with an embedding `τ : K →+* ★ℂ` (in the
output case `K = S.K` and `τ = S.twist p`); `ψ` is not the transfer of `φ`, only
`τ (ψ a) = ✧(φ i a)` for the finitely many standard coefficients `a` that are read.

Any stratum is allowed, on both sides; no stratum is fixed for the retained lifts. At `i` a stratum
of `ψ` is chosen by `Pivot.exists_stratum`. Its finite list of tests `Pivot.Tests N` passes to
`τ ∘ ψ` and then to the ordinary side, as a test at `i`. `sp` of the step is spanned by the pivot
vectors of `ψ` (`Pivot.sp_map_step`), extended along `τ` these are the transferred ordinary pivot
vectors of the same stratum. The result does not depend on the chosen stratum.

* `test_inter`, `test_of_inter₃`, `test_iInter`: finitely many tests at once.
* `test_of_coeff_eq_zero`, `test_of_coeff_ne_zero`, `test_of_coeffs_eq_zero`: a condition on
  transferred coefficients is a test; `coeff_div_transfer`: quotients.
* `coeffSet`, `Strata`: the finitely many coefficients that are read and the finitely many strata
  allowed by the bound `N`.
* `pivotVec_comp`, `onStratum_comp_iff`: change of field along `τ`.
* `mem_stratum_transfer`: every stratum of the internal specialization is a stratum of the ordinary
  specializations along a set of ordinary indices that contains `i`.
* `pivotVecs_transfer`: the pivot vectors transfer, on every such stratum.
* `sp_vecScale_transfer`: the comparison in the form (P-b) uses.

Not here: the column representation `C` of the tree below `Z₀`, the internal specialization `ψ`
with its finitely many coefficient matches (`StandardTree`, items (1) and (3)), and the transfer
of the ordinary pivot span to the table tape (`asFlt`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedCategory.Pivot

noncomputable section

open PowerSeries
open scoped LaurentSeries
open _root_.OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
open OAI.AlgebraicGeometry.ZilberPink Nonstandard
open SectionConjecture.LogBound.Active.Stage (test)
open _root_.OAI.NumberTheory.Transcendence.Groups (vecSpan vecSpan_span_range vecMap_apply)

variable {R : Type} [CommRing R] {m r : Type} [Fintype m] [Fintype r]

/-! ### Tests at an internal index -/

/-- Two tests at once. -/
theorem test_inter (s t : Set ℕ) :
    ∀ᵂ M, ∀ i : ★ ℕ, test s i → test t i → test (s ∩ t) i := by
  eventually M =>
  intro i a b
  unfold test at *
  transfer [a, b]
  exact ⟨a, b⟩

/-- Three tests imply every consequence of them. -/
theorem test_of_inter₃ {s₁ s₂ s₃ t : Set ℕ} (h : s₁ ∩ s₂ ∩ s₃ ⊆ t) :
    ∀ᵂ M, ∀ i : ★ ℕ, test s₁ i → test s₂ i → test s₃ i → test t i := by
  eventually M =>
  intro i a b c
  unfold test at *
  transfer [a, b, c]
  exact h ⟨⟨a, b⟩, c⟩

/-- Finitely many tests at once. -/
theorem test_iInter {ι : Type} [Finite ι] (S : ι → Set ℕ) :
    ∀ᵂ M, ∀ i : ★ ℕ, (∀ x, test (S x) i) → test (⋂ x, S x) i := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have H : ∀ s : Finset ι, ∀ᵂ M, ∀ i : ★ ℕ, (∀ x ∈ s, test (S x) i) →
      test (⋂ x ∈ s, S x) i := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · have e : (⋂ x ∈ (∅ : Finset ι), S x) = Set.univ := by simp
      rw [e]
      eventually M =>
      intro i _
      unfold test
      transfer
      trivial
    · intro a s _ ih
      have hb := test_inter (S a) (⋂ x ∈ s, S x)
      rw [Finset.set_biInter_insert]
      eventually M =>
      intro i h
      exact (‡hb) i (h a (Finset.mem_insert_self a s))
        ((‡ih) i fun x hx => h x (Finset.mem_insert_of_mem hx))
  have e : (⋂ x ∈ (Finset.univ : Finset ι), S x) = ⋂ x, S x := by simp
  have H' := H Finset.univ
  rw [e] at H'
  eventually M =>
  intro i h
  exact (‡H') i fun x _ => h x

/-! ### Coefficients read back at an internal index -/

/-- A vanishing transferred coefficient is a test: the internal index lies in the set of
ordinary indices where the coefficient vanishes. -/
theorem test_of_coeff_eq_zero (φ : ℕ → R →+* ℂ) (c : R) :
    ∀ᵂ M, ∀ [BaseArith M] (i : ★ ℕ), (✧(φ i c) : ★ ℂ) = 0 → test {l | φ l c = 0} i := by
  eventually M =>
  intro _ i h
  unfold test
  obtain ⟨E, hE⟩ : ∃ E : ★ ℂ, E = ✧(φ i c) := ⟨_, rfl⟩
  rw [← hE] at h
  transfer [h, hE]
  subst hE
  exact h

/-- A nonvanishing transferred coefficient is a test. -/
theorem test_of_coeff_ne_zero (φ : ℕ → R →+* ℂ) (c : R) :
    ∀ᵂ M, ∀ [BaseArith M] (i : ★ ℕ), (✧(φ i c) : ★ ℂ) ≠ 0 → test {l | φ l c ≠ 0} i := by
  eventually M =>
  intro _ i h
  unfold test
  obtain ⟨E, hE⟩ : ∃ E : ★ ℂ, E = ✧(φ i c) := ⟨_, rfl⟩
  rw [← hE] at h
  transfer [h, hE]
  subst hE
  exact h

/-- Finitely many vanishing transferred coefficients are one test. -/
theorem test_of_coeffs_eq_zero (φ : ℕ → R →+* ℂ) {ι : Type} [Finite ι] (c : ι → R) :
    ∀ᵂ M, ∀ [BaseArith M] (i : ★ ℕ), (∀ x, (✧(φ i (c x)) : ★ ℂ) = 0) →
      test (⋂ x, {l | φ l (c x) = 0}) i := by
  have H := Filter.eventually_all.mpr fun x => test_of_coeff_eq_zero φ (c x)
  have hI := test_iInter fun x => {l | φ l (c x) = 0}
  refine (H.and hI).mono fun M hM => ?_
  intro _ _ i h
  exact hM.2 i fun x => hM.1 x i (h x)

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

/-! ### The finitely many coefficients and strata -/

/-- The coefficients of order at most `N` of the minors of `A` of size at most `card m + 1`.
These are all the coefficients that the tests `Pivot.Tests N` and the pivot vectors read. -/
def coeffSet (A : Matrix m r R⟦X⟧) (N : ℕ) : Set R :=
  Set.range fun x : Σ k : Fin (Fintype.card m + 2), (Fin (k : ℕ) → m) × (Fin (k : ℕ) → r) ×
      Fin (N + 1) => coeff (x.2.2.2 : ℕ) (minor A x.2.1 x.2.2.1)

theorem coeffSet_finite (A : Matrix m r R⟦X⟧) (N : ℕ) : (coeffSet A N).Finite :=
  Set.finite_range _

omit [Fintype r] in
theorem coeff_mem_coeffSet (A : Matrix m r R⟦X⟧) {N k j : ℕ} (I : Fin k → m) (J : Fin k → r)
    (hk : k ≤ Fintype.card m + 1) (hj : j ≤ N) : coeff j (minor A I J) ∈ coeffSet A N :=
  ⟨⟨⟨k, by omega⟩, I, J, ⟨j, by omega⟩⟩, rfl⟩

/-- The strata `(k, ν, I, J)` with `k ≤ card m` and `ν ≤ N`, a finite type. Every stratum of
`Pivot.exists_stratum` with bound `N` is one of them. -/
abbrev Strata (m r : Type) [Fintype m] (N : ℕ) : Type :=
  Σ k : Fin (Fintype.card m + 1), Fin (N + 1) × (Fin (k : ℕ) → m) × (Fin (k : ℕ) → r)

/-! ### Change of field -/

omit [Fintype m] [Fintype r] in
/-- Pivot vectors commute with field homomorphisms. -/
theorem pivotVec_comp {L L' : Type} [Field L] [Field L'] (τ : L →+* L') (A : Matrix m r R⟦X⟧)
    (ψ : R →+* L) {k : ℕ} (ν : ℕ) (I : Fin k → m) (J : Fin k → r) (t : Fin k) (a : m) :
    pivotVec A (τ.comp ψ) ν I J t a = τ (pivotVec A ψ ν I J t a) := by
  simp [pivotVec, map_div₀]

omit [Fintype m] [Fintype r] in
/-- The stratum does not change along a field homomorphism. -/
theorem onStratum_comp_iff {L L' : Type} [Field L] [Field L'] (τ : L →+* L')
    (A : Matrix m r R⟦X⟧) (ψ : R →+* L) {k ν : ℕ} {I : Fin k → m} {J : Fin k → r} :
    OnStratum A (τ.comp ψ) k ν I J ↔ OnStratum A ψ k ν I J := by
  have hz : ∀ x, τ.comp ψ x = 0 ↔ ψ x = 0 := fun x => by
    rw [RingHom.comp_apply]
    exact map_eq_zero_iff τ τ.injective
  have hs : ∀ g : R⟦X⟧, PowerSeries.map (τ.comp ψ) g = 0 ↔ PowerSeries.map ψ g = 0 := by
    intro g
    simp only [PowerSeries.ext_iff, coeff_map, map_zero, hz]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨fun I' J' => (hs _).mp (h₁ I' J'), fun I' J' j hj => (hz _).mp (h₂ I' J' j hj),
      fun h => h₃ ((hz _).mpr h)⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨fun I' J' => (hs _).mpr (h₁ I' J'), fun I' J' j hj => (hz _).mpr (h₂ I' J' j hj),
      fun h => h₃ ((hz _).mp h)⟩

/-! ### The stratum of the internal centre, read on the ordinary side -/

/-- **One stratum read back.** If an internal specialization `ψ` agrees with the transfer of `φ`
at `i` on the coefficients `coeffSet A N` and passes the tests `Tests N` of one stratum, then `i`
lies in the set of ordinary indices whose specialization passes the same tests. -/
theorem mem_tests_transfer (A : Matrix m r R⟦X⟧) (φ : ℕ → R →+* ℂ) (N : ℕ) {k ν : ℕ}
    (I : Fin k → m) (J : Fin k → r) :
    ∀ᵂ M, ∀ [BaseArith M] (i : ★ ℕ) (ψ : R →+* ★ ℂ), (∀ a ∈ coeffSet A N, ψ a = ✧(φ i a)) →
      Tests N A ψ k ν I J → test {l | Tests N A (φ l) k ν I J} i := by
  by_cases hso : k ≤ min (Fintype.card m) (Fintype.card r) ∧ ν ≤ N
  · have hkm : k ≤ Fintype.card m := hso.1.trans (min_le_left _ _)
    have hr := test_of_coeffs_eq_zero φ
      (fun x : (Fin (k + 1) → m) × (Fin (k + 1) → r) × Fin (N + 1) =>
        coeff (x.2.2 : ℕ) (minor A x.1 x.2.1))
    have hl := test_of_coeffs_eq_zero φ
      (fun x : (Fin k → m) × (Fin k → r) × Fin ν => coeff (x.2.2 : ℕ) (minor A x.1 x.2.1))
    have hp := test_of_coeff_ne_zero φ (coeff ν (minor A I J))
    have hsub : (⋂ x : (Fin (k + 1) → m) × (Fin (k + 1) → r) × Fin (N + 1),
          {l | φ l (coeff (x.2.2 : ℕ) (minor A x.1 x.2.1)) = 0}) ∩
        (⋂ x : (Fin k → m) × (Fin k → r) × Fin ν,
          {l | φ l (coeff (x.2.2 : ℕ) (minor A x.1 x.2.1)) = 0}) ∩
        {l | φ l (coeff ν (minor A I J)) ≠ 0} ⊆ {l | Tests N A (φ l) k ν I J} := by
      rintro l ⟨⟨hr, hl⟩, hp⟩
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hr hl hp
      exact ⟨hso.1, hso.2, fun I' J' j hj => hr ⟨I', J', ⟨j, Nat.lt_succ_of_le hj⟩⟩,
        fun I' J' j hj => hl ⟨I', J', ⟨j, hj⟩⟩, hp⟩
    have h₃ := test_of_inter₃ hsub
    eventually M =>
    intro _ i ψ hψ hT
    refine (‡h₃) i ((‡hr) i fun x => ?_) ((‡hl) i fun x => ?_) ((‡hp) i ?_)
    · rw [← hψ _ (coeff_mem_coeffSet A x.1 x.2.1 (by omega)
        (Nat.lt_succ_iff.mp x.2.2.isLt))]
      exact hT.rank x.1 x.2.1 x.2.2 (Nat.lt_succ_iff.mp x.2.2.isLt)
    · rw [← hψ _ (coeff_mem_coeffSet A x.1 x.2.1 (by omega) (x.2.2.isLt.le.trans hso.2))]
      exact hT.low x.1 x.2.1 x.2.2 x.2.2.isLt
    · rw [← hψ _ (coeff_mem_coeffSet A I J (by omega) hso.2)]
      exact hT.pivot
  · eventually M =>
    intro _ i ψ _ hT
    exact absurd ⟨hT.size, hT.order⟩ hso

/-- **Every stratum read back.** With `N` from `Pivot.exists_stratum`: if an internal
specialization `ψ` agrees with the transfer of `φ` at `i` on `coeffSet A N`, then every stratum
of `ψ`, chosen at `i`, is a stratum of the ordinary specializations along a set of ordinary
indices containing `i`. -/
theorem mem_stratum_transfer (A : Matrix m r R⟦X⟧) (φ : ℕ → R →+* ℂ) (N : ℕ)
    (hN : ∀ {L : Type} [Field L] (φ : R →+* L) (k ν : ℕ) (I : Fin k → m) (J : Fin k → r),
      OnStratum A φ k ν I J ↔ Tests N A φ k ν I J) :
    ∀ᵂ M, ∀ [BaseArith M] (i : ★ ℕ) (ψ : R →+* ★ ℂ), (∀ a ∈ coeffSet A N, ψ a = ✧(φ i a)) →
      ∀ (k ν : ℕ) (I : Fin k → m) (J : Fin k → r), OnStratum A ψ k ν I J →
        test {l | OnStratum A (φ l) k ν I J} i := by
  have e : ∀ (k ν : ℕ) (I : Fin k → m) (J : Fin k → r),
      {l | OnStratum A (φ l) k ν I J} = {l | Tests N A (φ l) k ν I J} := fun k ν I J =>
    Set.ext fun l => hN (φ l) k ν I J
  have H := Filter.eventually_all.mpr fun s : Strata m r N =>
    mem_tests_transfer A φ N (ν := s.2.1) s.2.2.1 s.2.2.2
  refine H.mono fun M hM => ?_
  intro _ _ i ψ hψ k ν I J hS
  have hT := (hN ψ k ν I J).mp hS
  rw [e]
  exact hM ⟨⟨k, Nat.lt_succ_of_le (hT.size.trans (min_le_left _ _))⟩,
    ⟨ν, Nat.lt_succ_of_le hT.order⟩, I, J⟩ i ψ hψ hT

/-- **The pivot vectors transfer**, on every stratum with `k ≤ card m` and `ν ≤ N`, chosen at
`i`. -/
theorem pivotVecs_transfer (A : Matrix m r R⟦X⟧) (φ : ℕ → R →+* ℂ) (N : ℕ) :
    ∀ᵂ M, ∀ [BaseArith M] (i : ★ ℕ) (ψ : R →+* ★ ℂ), (∀ a ∈ coeffSet A N, ψ a = ✧(φ i a)) →
      ∀ (k ν : ℕ) (I : Fin k → m) (J : Fin k → r), k ≤ Fintype.card m → ν ≤ N →
        pivotVec A ψ ν I J = fun t a => ✧(pivotVec A (φ i) ν I J t a) := by
  have H := Filter.eventually_all.mpr fun x : Σ s : Strata m r N, Fin (s.1 : ℕ) × m =>
    coeff_div_transfer φ
      (coeff (x.1.2.1 : ℕ) (minor A (Function.update x.1.2.2.1 x.2.1 x.2.2) x.1.2.2.2))
      (coeff (x.1.2.1 : ℕ) (minor A x.1.2.2.1 x.1.2.2.2))
  refine H.mono fun M hM => ?_
  intro _ _ i ψ hψ k ν I J hk hν
  funext t a
  have e := hM ⟨⟨⟨k, Nat.lt_succ_of_le hk⟩, ⟨ν, Nat.lt_succ_of_le hν⟩, I, J⟩, t, a⟩ i
  unfold pivotVec
  rw [hψ _ (coeff_mem_coeffSet A (Function.update I t a) J (by omega) hν),
    hψ _ (coeff_mem_coeffSet A I J (by omega) hν)]
  exact e.symm

/-! ### `sp` at the internal centre -/

/-- **The stratum comparison, in the form (P-b) uses.** Fix the column representation `C` of one
step and the ordinary specializations `φ l` at the lifted centres. There is a finite set `S` of
standard coefficients such that the following holds in good worlds. Let `ψ : R →+* K` be an
internal specialization into a field `K` with an embedding `τ : K →+* ★ℂ` (for the output case:
`K = S.K`, `τ = S.twist p`), which agrees with the transfer of `φ` at `i` on `S`. If one step of
`F` is the column span of `spec ψ C`, then for some stratum `(k, ν, I, J)` (chosen at `i`):
* `i` lies in the set of ordinary indices whose specialization is on that stratum, so the
  ordinary pivot formula `Pivot.sp_map_step` at `φ l` transfers to `i`; and
* `sp` of the step, mapped by `f` and extended along `τ`, is spanned by the transferred ordinary
  pivot vectors of that stratum.

The left side does not depend on the stratum. No stratum is fixed on the ordinary side. -/
theorem sp_vecScale_transfer [IsNoetherianRing R] {n : Type} [Fintype n] (f : Matrix m n R)
    (C : Matrix n r R⟦X⟧) (φ : ℕ → R →+* ℂ) :
    ∃ S : Set R, S.Finite ∧ ∀ᵂ M, ∀ [BaseArith M] (i : ★ ℕ) {K : Type} [Field K]
      (τ : K →+* ★ ℂ) (ψ : R →+* K), (∀ a ∈ S, τ (ψ a) = ✧(φ i a)) →
      ∀ (F : ModuleFlag K⸨X⸩ n) (j : ℤ),
      F j = Submodule.span K⸨X⸩ (Set.range fun t a => spec ψ C a t) →
      ∃ (k ν : ℕ) (I : Fin k → m) (J : Fin k → r),
        test {l | OnStratum (f.map (algebraMap R R⟦X⟧) * C) (φ l) k ν I J} i ∧
        (ModuleFlag.map (castL (f.map ψ)) F).sp.vecScale τ j = Submodule.span (★ ℂ)
          (Set.range fun t a =>
            (✧(pivotVec (f.map (algebraMap R R⟦X⟧) * C) (φ i) ν I J t a) : ★ ℂ)) := by
  obtain ⟨N, hN⟩ := exists_stratum (f.map (algebraMap R R⟦X⟧) * C)
  refine ⟨coeffSet (f.map (algebraMap R R⟦X⟧) * C) N, coeffSet_finite _ N, ?_⟩
  have hm := mem_stratum_transfer (f.map (algebraMap R R⟦X⟧) * C) φ N fun φ => (hN φ).2
  have hp := pivotVecs_transfer (f.map (algebraMap R R⟦X⟧) * C) φ N
  eventually M =>
  intro _ i K _ τ ψ hψ F j hF
  obtain ⟨k, ν, I, J, hS⟩ := (hN ψ).1
  have hS' : OnStratum (f.map (algebraMap R R⟦X⟧) * C) (τ.comp ψ) k ν I J :=
    (onStratum_comp_iff τ _ ψ).mpr hS
  have hT := ((hN (τ.comp ψ)).2 k ν I J).mp hS'
  refine ⟨k, ν, I, J, (‡hm) i (τ.comp ψ) hψ k ν I J hS', ?_⟩
  change vecSpan τ ((ModuleFlag.map (castL (f.map ψ)) F).sp j) = _
  rw [sp_map_step ψ f C F j hF hS, vecSpan_span_range]
  congr 2
  funext t a
  rw [vecMap_apply, ← pivotVec_comp,
    (‡hp) i (τ.comp ψ) hψ k ν I J (hT.size.trans (min_le_left _ _)) hT.order]

end

end SectionConjecture.LogBound.SeedCategory.Pivot
