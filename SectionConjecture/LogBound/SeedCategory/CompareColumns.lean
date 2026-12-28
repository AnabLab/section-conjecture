import SectionConjecture.LogBound.SeedCategory.FiniteSteps
import SectionConjecture.LogBound.SeedCategory.PivotKernel

/-!
# Spread agreement of two flag families over one principal open

For #2721 and doubt 2 of #3672. Compare the evaluated central operations
with the prescribed algebraic target through their constant Laurent flags.
The same denominator must work at all steps and all later marks.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.Pivot

variable {R n : Type} [CommRing R] [IsNoetherianRing R] [Fintype n]

section Helpers

open PowerSeries
open scoped LaurentSeries Matrix

/-- Over a field, the Schur identity of a pivot of `A` holds for every matrix whose columns
lie in the column span of `A`. -/
private theorem schur_of_range_le {L m r t : Type} [Field L] [Fintype r] [Fintype t]
    (A : Matrix m r L) (B : Matrix m t L) {k : ℕ} (I : Fin k → m) (J : Fin k → r)
    (hp : minor A I J ≠ 0)
    (hr : ∀ (I' : Fin (k + 1) → m) (J' : Fin (k + 1) → r), minor A I' J' = 0)
    (h : LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin) :
    A.submatrix id J * (A.submatrix I J).adjugate * B.submatrix I id = minor A I J • B := by
  classical
  choose w hw using fun c =>
    LinearMap.mem_range.mp (h (LinearMap.mem_range_self B.mulVecLin (Pi.single c 1)))
  have hB : B = A * Matrix.of fun b c => w c b := by
    ext a c
    have e := congrFun (hw c) a
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at e
    exact e.symm
  have hBI : B.submatrix I id = A.submatrix I id * Matrix.of fun b c => w c b := by
    rw [hB]
    rfl
  rw [hBI, ← Matrix.mul_assoc, schur_adjugate A I J hp hr, Matrix.smul_mul, ← hB]

omit [IsNoetherianRing R] in
/-- One element whose nonvanishing keeps every test of a finite set at its value at an
injective point. -/
private theorem tests_spread (S : Set R) (hS : S.Finite) {K : Type} [Field K] (π : R →+* K)
    (hπ : Function.Injective π) :
    ∃ e : R, π e ≠ 0 ∧ ∀ {L : Type} [Field L] (φ : R →+* L), φ e ≠ 0 →
      ∀ u ∈ S, φ u = 0 ↔ π u = 0 := by
  classical
  refine ⟨∏ u ∈ hS.toFinset.filter (· ≠ 0), u, ?_, fun φ hφ u hu => ?_⟩
  · rw [map_prod, Finset.prod_ne_zero_iff]
    exact fun u hu => (map_ne_zero_iff π hπ).mpr (Finset.mem_filter.mp hu).2
  · rw [map_prod, Finset.prod_ne_zero_iff] at hφ
    by_cases h0 : u = 0
    · simp [h0]
    · exact iff_of_false (hφ u (Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hu, h0⟩))
        ((map_ne_zero_iff π hπ).mpr h0)

/-- One inclusion of column spans spreads from an injective point to a principal open: the
Schur identity of a pivot at the point holds over the power series ring. -/
private theorem range_le_spread {r t : Type} [Fintype r] [Fintype t]
    (A : Matrix n r R⟦X⟧) (B : Matrix n t R⟦X⟧) {K : Type} [Field K] (π : R →+* K)
    (hπ : Function.Injective π)
    (h : LinearMap.range (spec π B).mulVecLin ≤ LinearMap.range (spec π A).mulVecLin) :
    ∃ d : R, π d ≠ 0 ∧ ∀ {L : Type} [Field L] (φ : R →+* L), φ d ≠ 0 →
      LinearMap.range (spec φ B).mulVecLin ≤ LinearMap.range (spec φ A).mulVecLin := by
  classical
  obtain ⟨N, hN⟩ := exists_stratum A
  obtain ⟨k, ν, I, J, hS⟩ := (hN π).1
  set E : Matrix n t R⟦X⟧ :=
    A.submatrix id J * (A.submatrix I J).adjugate * B.submatrix I id - minor A I J • B with hE
  have hmap {L : Type} [Field L] (φ : R →+* L) :
      E.map ((algebraMap L⟦X⟧ L⸨X⸩).comp (PowerSeries.map φ)) =
        (spec φ A).submatrix id J * ((spec φ A).submatrix I J).adjugate *
          (spec φ B).submatrix I id - minor (spec φ A) I J • spec φ B := by
    set σ := (algebraMap L⟦X⟧ L⸨X⸩).comp (PowerSeries.map φ)
    change _ = (A.map σ).submatrix id J * ((A.map σ).submatrix I J).adjugate *
      (B.map σ).submatrix I id - minor (A.map σ) I J • B.map σ
    have hs (D D' : Matrix n t R⟦X⟧) : (D - D').map σ = D.map σ - D'.map σ :=
      Matrix.ext fun _ _ => map_sub σ _ _
    have hm : (minor A I J • B).map σ = σ (minor A I J) • B.map σ :=
      Matrix.ext fun _ _ => map_mul σ _ _
    have ha : (A.submatrix I J).adjugate.map σ = ((A.submatrix I J).map σ).adjugate :=
      σ.map_adjugate _
    rw [hE, hs, hm, Matrix.map_mul, Matrix.map_mul, ha, map_minor]
    simp only [← Matrix.submatrix_map]
  have hzero {L : Type} [Field L] (φ : R →+* L) :
      (0 : Matrix n t R⟦X⟧).map ((algebraMap L⟦X⟧ L⸨X⸩).comp (PowerSeries.map φ)) = 0 :=
    Matrix.map_zero _ (map_zero _)
  have piv {L : Type} [Field L] (φ : R →+* L) (hφ : φ (coeff ν (minor A I J)) ≠ 0) :
      minor (spec φ A) I J ≠ 0 := by
    change minor (A.map ((algebraMap L⟦X⟧ L⸨X⸩).comp (PowerSeries.map φ))) I J ≠ 0
    have hinj : Function.Injective (algebraMap L⟦X⟧ L⸨X⸩) := HahnSeries.ofPowerSeries_injective
    rw [← map_minor, RingHom.comp_apply, map_ne_zero_iff _ hinj]
    intro he
    apply hφ
    rw [← coeff_map, he, map_zero]
  have rank (I' : Fin (k + 1) → n) (J' : Fin (k + 1) → r) : minor (spec π A) I' J' = 0 := by
    change minor (A.map ((algebraMap K⟦X⟧ K⸨X⸩).comp (PowerSeries.map π))) I' J' = 0
    rw [← map_minor, RingHom.comp_apply, hS.rank, map_zero]
  have hE0 : E = 0 := by
    have hinj : Function.Injective (algebraMap K⟦X⟧ K⸨X⸩) := HahnSeries.ofPowerSeries_injective
    have hσ : Function.Injective ((algebraMap K⟦X⟧ K⸨X⸩).comp (PowerSeries.map π)) := by
      rw [RingHom.coe_comp]
      exact hinj.comp (PowerSeries.map_injective π hπ)
    refine Matrix.map_injective hσ ?_
    beta_reduce
    rw [hmap π, hzero π, sub_eq_zero]
    exact schur_of_range_le (spec π A) (spec π B) I J (piv π hS.pivot) rank h
  refine ⟨coeff ν (minor A I J), hS.pivot, fun {L} _ φ hφ => ?_⟩
  have key := hmap φ
  rw [hE0, hzero φ, eq_comm, sub_eq_zero] at key
  have hΔ := piv φ hφ
  have hcol : spec φ A * (1 : Matrix r r L⸨X⸩).submatrix id J = (spec φ A).submatrix id J := by
    ext a s
    simp [Matrix.mul_apply, Matrix.one_apply]
  rintro _ ⟨v, rfl⟩
  refine ⟨(minor (spec φ A) I J)⁻¹ • (((1 : Matrix r r L⸨X⸩).submatrix id J *
    ((spec φ A).submatrix I J).adjugate * (spec φ B).submatrix I id) *ᵥ v), ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcol, key, Matrix.smul_mulVec, smul_smul,
    inv_mul_cancel₀ hΔ, one_smul]

/-- At one step, the two families agree on a principal open around `π`. -/
private theorem step_spread {F G : FlagFamily R n} {i : ℤ} (hF : HasColumns F i)
    (hG : HasColumns G i) {K : Type} [Field K] (π : R →+* K) (hπ : Function.Injective π)
    (same : F K π i = G K π i) :
    ∃ d : R, π d ≠ 0 ∧ ∀ {L : Type} [Field L] (φ : R →+* L), φ d ≠ 0 → F L φ i = G L φ i := by
  obtain ⟨r, ι, _, _, A, S, hS, cols⟩ := hF
  obtain ⟨t, κ, _, _, B, S', hS', cols'⟩ := hG
  obtain ⟨a, ha⟩ := cols π
  obtain ⟨b, hb⟩ := cols' π
  have e : LinearMap.range (spec π (A a)).mulVecLin =
      LinearMap.range (spec π (B b)).mulVecLin := by
    rw [← ha π fun _ _ => Iff.rfl, ← hb π fun _ _ => Iff.rfl, same]
  obtain ⟨d₁, h₁, hd₁⟩ := range_le_spread (A a) (B b) π hπ e.ge
  obtain ⟨d₂, h₂, hd₂⟩ := range_le_spread (B b) (A a) π hπ e.le
  obtain ⟨e₁, h₃, he₁⟩ := tests_spread S hS π hπ
  obtain ⟨e₂, h₄, he₂⟩ := tests_spread S' hS' π hπ
  refine ⟨d₁ * d₂ * (e₁ * e₂), ?_, fun {L} _ φ hφ => ?_⟩
  · simp only [map_mul, ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨h₁, h₂⟩, h₃, h₄⟩
  · simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hφ
    rw [ha φ (he₁ φ hφ.2.1), hb φ (he₂ φ hφ.2.2)]
    exact le_antisymm (hd₂ φ hφ.1.2) (hd₁ φ hφ.1.1)

end Helpers

/-- The generic equality persists simultaneously at all steps after
one shrink. The new evaluation need not be injective. -/
theorem FiniteSteps.agree_on_open {F G : FlagFamily R n}
    (stepsF : FiniteSteps F) (stepsG : FiniteSteps G)
    (colsF : ∀ j, HasColumns F j) (colsG : ∀ j, HasColumns G j)
    {K : Type} [Field K] (π : R →+* K) (hπ : Function.Injective π)
    (same : F K π = G K π) :
    ∃ d : R, π d ≠ 0 ∧ ∀ {L : Type} [Field L] (φ : R →+* L),
      φ d ≠ 0 → F L φ = G L φ := by
  classical
  obtain ⟨T, _, key, hs⟩ := stepsF
  obtain ⟨T', _, key', hs'⟩ := stepsG
  choose dd hdπ hdφ using fun i => step_spread (colsF i) (colsG i) π hπ (congrFun same i)
  let P := Set.range fun i => (key i, key' i)
  have : Fintype P := Fintype.ofFinite P
  choose rep hrep using fun p : P => p.property
  refine ⟨∏ p : P, dd (rep p), ?_, fun {L} _ φ hφ => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun p _ => hdπ (rep p)
  · rw [map_prod, Finset.prod_ne_zero_iff] at hφ
    funext j
    let p : P := ⟨(key j, key' j), j, rfl⟩
    have hp : (key (rep p), key' (rep p)) = (key j, key' j) := hrep p
    rw [← hs (rep p) j (congrArg Prod.fst hp) φ, ← hs' (rep p) j (congrArg Prod.snd hp) φ]
    exact hdφ (rep p) φ (hφ p (Finset.mem_univ p))

end SectionConjecture.LogBound.SeedCategory.Pivot
