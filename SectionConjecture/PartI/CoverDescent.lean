import SectionConjecture.PartI.AbelianCovers
import SectionConjecture.PartI.PointSectionSurj
import OAI.NumberTheory.Transcendence.Arith.Galois

/-!
# The covers of a descended section

Draft Lemma 8.2 (`lem:graph`, cutjoint.tex l.125–163) descends a geometrically abelian section `f`
over `K` to a section `fE` over a subfield `E`, and §5 (`eq:mv`, cuttest.tex) uses the covers
`C_n` of the descended section. This file shows that the base change of the cover of `fE` at
level `n` is the cover of `f` at level `n`, on the side of fields.

The setting is that of `PartI.MarkDescent`: `F/K` and `FE/E` are function fields, and
`e : Ω_{FE} ≃ Ω_F` is an identification of algebraic closures that carries `FE` into `F` and is
a field embedding `E → K` on the constants. The section `fE` agrees with `f` modulo the closures
of the commutator subgroups of the geometric fundamental groups (`compat`).

* `conjGal e he`: conjugation `σ ↦ e⁻¹ σ e`, a continuous homomorphism
  `Gal(Ω_F/F) → Gal(Ω_{FE}/FE)` that preserves the geometric part (`res_conjGal_eq_one`);
* `conjGal_mem_coverSubgroup`: conjugation carries the preimage of `coverSubgroup f p n` into the
  preimage of `coverSubgroup fE p n`;
* `apply_coverField`: hence every `σ` in the preimage of `coverSubgroup f p n` fixes
  `e(coverField fE p n)` pointwise.

The proof. An element of `coverSubgroup f p n` is `f(g)` times an element of `Δ_n`
(`exists_mem_abelianLevel_of_mem_coverSubgroup`). A lift of `f(g)` represents a value of `f`, so by
`compat` its conjugate represents a value of `fE` modulo the closed commutator subgroup, and lies
in `coverSubgroup fE p n`. The inertia subgroup is handled in the same way. The commutators and
`p^n`-th powers of geometric elements are carried to commutators and `p^n`-th powers of geometric
elements, and `Δ_n` is their closure. Since conjugation is continuous and `coverSubgroup fE p n` is
closed (`isOpen_coverSubgroup`), the closure is carried along as well.
-/

noncomputable section

namespace SectionConjecture

open IntermediateField
open scoped commutatorElement

variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {E FE : Type} [Field E] [Field FE] [Algebra E FE]

section Conj

variable (e : Ω FE ≃+* Ω F)
  (he : ∀ x : FE, ∃ y : F, e (algebraMap FE (Ω FE) x) = algebraMap F (Ω F) y)

/-- Conjugation `σ ↦ e⁻¹ ∘ σ ∘ e` by an identification `e : Ω_{FE} ≃ Ω_F` of algebraic closures
that carries `FE` into `F`. -/
def conjGal : Gal(Ω F / F) →* Gal(Ω FE / FE) where
  toFun σ := AlgEquiv.ofRingEquiv (f := (e.trans σ.toRingEquiv).trans e.symm) fun x ↦ by
    obtain ⟨y, hy⟩ := he x
    change e.symm (σ (e (algebraMap FE (Ω FE) x))) = _
    rw [hy, σ.commutes, ← hy, e.symm_apply_apply]
  map_one' := AlgEquiv.ext fun x ↦ e.symm_apply_apply x
  map_mul' σ τ := AlgEquiv.ext fun x ↦ by
    change e.symm (σ (τ (e x))) = e.symm (σ (e (e.symm (τ (e x)))))
    rw [e.apply_symm_apply]

theorem conjGal_apply (σ : Gal(Ω F / F)) (x : Ω FE) :
    conjGal e he σ x = e.symm (σ (e x)) := rfl

theorem apply_conjGal (σ : Gal(Ω F / F)) (x : Ω FE) :
    e (conjGal e he σ x) = σ (e x) := by
  rw [conjGal_apply, e.apply_symm_apply]

/-- Conjugation is continuous for the Krull topologies. -/
theorem continuous_conjGal : Continuous (conjGal e he) := by
  refine OAI.NumberTheory.Transcendence.continuous_krull_iff.mpr fun x _ σ ↦ ?_
  filter_upwards [OAI.NumberTheory.Transcendence.eventually_krull_apply_eq
    (Algebra.IsAlgebraic.isAlgebraic (R := F) (e x)) σ] with τ hτ
  rw [conjGal_apply, conjGal_apply, hτ]

/-- If `e` is a field embedding `ι : E → K` on the constants, it carries elements algebraic over
`E` to elements algebraic over `K`. -/
theorem isAlgebraic_apply_of_constants (ι : E →+* K)
    (hc : ∀ a : E, e (algebraMap FE (Ω FE) (algebraMap E FE a)) = algebraMap K (Ω F) (ι a))
    {z : Ω FE} (hz : IsAlgebraic E z) : IsAlgebraic K (e z) := by
  obtain ⟨q, hq0, hqz⟩ := hz
  refine ⟨q.map ι, (Polynomial.map_ne_zero_iff ι.injective).mpr hq0, ?_⟩
  have hcomp : (algebraMap K (Ω F)).comp ι = (e : Ω FE →+* Ω F).comp (algebraMap E (Ω FE)) := by
    ext a
    rw [RingHom.comp_apply, RingHom.comp_apply, ← hc a,
      IsScalarTower.algebraMap_apply E FE (Ω FE)]
    rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
  change Polynomial.eval₂ _ ((e : Ω FE →+* Ω F) z) q = 0
  rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hqz, map_zero]

/-- Conjugation preserves the geometric part, if `e` carries algebraic elements over `E` to
algebraic elements over `K`. -/
theorem res_conjGal_eq_one (he_alg : ∀ z : Ω FE, IsAlgebraic E z → IsAlgebraic K (e z))
    {γ : Gal(Ω F / F)} (hγ : res K F γ = 1) : res E FE (conjGal e he γ) = 1 := by
  refine AlgEquiv.ext fun z ↦ Subtype.ext ?_
  have hz : e z ∈ Kbar K F :=
    mem_algebraicClosure_iff.mpr (he_alg z (mem_algebraicClosure_iff.mp z.2))
  have h1 : γ (e z) = e z := by
    have := res_apply_coe K F γ ⟨e z, hz⟩
    rw [hγ] at this
    exact this.symm
  rw [res_apply_coe, AlgEquiv.one_apply, conjGal_apply, h1, e.symm_apply_apply]

end Conj

section Descent

variable {e : Ω FE ≃+* Ω F}
  {he : ∀ x : FE, ∃ y : F, e (algebraMap FE (Ω FE) x) = algebraMap F (Ω F) y}
  {f : GK K F → Pi1 K F} {fE : GK E FE → Pi1 E FE}
  (hcompat : ∀ (σ : Gal(Ω F / F)) (τ : Gal(Ω FE / FE)), (∀ x, e (τ x) = σ (e x)) →
    ((σ : Pi1 K F) * (f (res K F σ))⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ↔
      (τ : Pi1 E FE) * (fE (res E FE τ))⁻¹ ∈
        (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure))

include hcompat in
/-- The conjugate of an element representing a value of `f` modulo the closed commutator subgroup
lies in `coverSubgroup fE p n`. -/
theorem conjGal_mem_coverSubgroup_of_mem_closure (p n : ℕ) {σ : Gal(Ω F / F)}
    (hσ : (σ : Pi1 K F) * (f (res K F σ))⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) :
    (conjGal e he σ : Pi1 E FE) ∈ coverSubgroup fE p n := by
  have h := (hcompat σ (conjGal e he σ) (apply_conjGal e he σ)).mp hσ
  have h' := (coverSubgroup fE p n).mul_mem
    (abelianLevel_le_coverSubgroup fE p n (closure_commutator_le_abelianLevel p n h))
    (mem_coverSubgroup fE p n (res E FE (conjGal e he σ)))
  rwa [inv_mul_cancel_right] at h'

include hcompat in
/-- The conjugate of an element of `Δ_n` lies in `coverSubgroup fE p n`. -/
theorem conjGal_mem_coverSubgroup_of_mem_abelianLevel [CharZero E]
    (hFE : IsCurveFunctionField E FE) (hcontE : Continuous fE)
    (hresE : ∀ g, pi1Res E FE (fE g) = g)
    (habE : ∀ g h, fE (g * h) * (fE g * fE h)⁻¹ ∈
      (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (he_alg : ∀ z : Ω FE, IsAlgebraic E z → IsAlgebraic K (e z))
    (p : ℕ) [Fact p.Prime] (n : ℕ) {δ : Gal(Ω F / F)}
    (hδ : (δ : Pi1 K F) ∈ abelianLevel K F p n) :
    (conjGal e he δ : Pi1 E FE) ∈ coverSubgroup fE p n := by
  -- Conjugation followed by the quotient map to `π₁(X_E)`.
  let φ : Gal(Ω F / F) →* Pi1 E FE :=
    (QuotientGroup.mk' (inertiaKernel E FE)).comp (conjGal e he)
  have hφ : Continuous φ := continuous_quot_mk.comp (continuous_conjGal e he)
  let Q := (coverSubgroup fE p n).comap φ
  let P := (abelianLevel E FE p n).comap φ
  have hQ : IsClosed (Q : Set Gal(Ω F / F)) :=
    (Subgroup.isClosed_of_isOpen _ (isOpen_coverSubgroup hFE fE hcontE hresE p n
      fun g h ↦ closure_commutator_le_abelianLevel p n (habE g h))).preimage hφ
  have hf1 : f 1 ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
    have := hab 1 1
    rw [mul_one, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul] at this
    simpa using Subgroup.inv_mem _ this
  -- The inertia subgroup is carried into `coverSubgroup fE p n`.
  have hinert : inertiaKernel K F ≤ Q := by
    intro σ hσ
    have h1 : (σ : Pi1 K F) = 1 := (QuotientGroup.eq_one_iff σ).mpr hσ
    have h2 : res K F σ = 1 := by
      change pi1Res K F (σ : Pi1 K F) = 1
      rw [h1, map_one]
    refine conjGal_mem_coverSubgroup_of_mem_closure hcompat p n ?_
    rw [h1, h2, one_mul]
    exact Subgroup.inv_mem _ hf1
  -- Geometric elements are carried to geometric elements.
  have hgeom (γ : Gal(Ω F / F)) (hγ : res K F γ = 1) : φ γ ∈ (pi1Res E FE).ker :=
    MonoidHom.mem_ker.mpr (res_conjGal_eq_one e he he_alg hγ)
  have hlift (y : Pi1 K F) (hy : y ∈ (pi1Res K F).ker) :
      ∃ γ : Gal(Ω F / F), res K F γ = 1 ∧ (γ : Pi1 K F) = y := by
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨γ, hy, rfl⟩
  let P' := P ⊔ inertiaKernel K F
  have hP'n : P'.Normal := Subgroup.sup_normal _ _
  have hP'Q : P' ≤ Q := sup_le (Subgroup.comap_mono (abelianLevel_le_coverSubgroup fE p n)) hinert
  let mk := QuotientGroup.mk' (inertiaKernel K F)
  let T := Q.map mk
  let T' := P'.map mk
  have hT'n : T'.Normal := hP'n.map mk (QuotientGroup.mk'_surjective _)
  have hcomapT : T.comap mk = Q := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']
    exact sup_eq_left.mpr hinert
  have hTcl : IsClosed (T : Set (Pi1 K F)) := by
    rw [← (QuotientGroup.isQuotientMap_mk (inertiaKernel K F)).isClosed_preimage]
    have : ((↑) : Gal(Ω F / F) → Pi1 K F) ⁻¹' (T : Set (Pi1 K F)) = Q :=
      congrArg (fun S : Subgroup Gal(Ω F / F) ↦ (S : Set Gal(Ω F / F))) hcomapT
    rw [this]
    exact hQ
  have hcomm : ⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ ≤ T' := by
    rw [Subgroup.commutator_le]
    intro y₁ hy₁ y₂ hy₂
    obtain ⟨γ₁, hγ₁, rfl⟩ := hlift y₁ hy₁
    obtain ⟨γ₂, hγ₂, rfl⟩ := hlift y₂ hy₂
    refine ⟨⁅γ₁, γ₂⁆, Subgroup.mem_sup_left ?_, map_commutatorElement mk γ₁ γ₂⟩
    change φ ⁅γ₁, γ₂⁆ ∈ abelianLevel E FE p n
    rw [map_commutatorElement]
    exact closure_commutator_le_abelianLevel p n (Subgroup.le_topologicalClosure _
      (Subgroup.commutator_mem_commutator (hgeom γ₁ hγ₁) (hgeom γ₂ hγ₂)))
  have hpow : Subgroup.normalClosure {x | ∃ y ∈ (pi1Res K F).ker, y ^ p ^ n = x} ≤ T' := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨γ, hγ, rfl⟩ := hlift y hy
    refine ⟨γ ^ p ^ n, Subgroup.mem_sup_left ?_, map_pow mk γ (p ^ n)⟩
    change φ (γ ^ p ^ n) ∈ abelianLevel E FE p n
    rw [map_pow]
    exact Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right
      (Subgroup.subset_normalClosure ⟨φ γ, hgeom γ hγ, rfl⟩))
  have hle : abelianLevel K F p n ≤ T :=
    Subgroup.topologicalClosure_minimal _ ((sup_le hcomm hpow).trans (Subgroup.map_mono hP'Q))
      hTcl
  have hδT : δ ∈ T.comap mk := hle hδ
  rw [hcomapT] at hδT
  exact hδT

include hcompat in
/-- **Conjugation carries the cover subgroup of `f` into that of `fE`.** -/
theorem conjGal_mem_coverSubgroup [CharZero E]
    (hFE : IsCurveFunctionField E FE) (hcontE : Continuous fE)
    (hresE : ∀ g, pi1Res E FE (fE g) = g)
    (habE : ∀ g h, fE (g * h) * (fE g * fE h)⁻¹ ∈
      (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (he_alg : ∀ z : Ω FE, IsAlgebraic E z → IsAlgebraic K (e z))
    (p : ℕ) [Fact p.Prime] (n : ℕ) {σ : Gal(Ω F / F)}
    (hσ : (σ : Pi1 K F) ∈ coverSubgroup f p n) :
    (conjGal e he σ : Pi1 E FE) ∈ coverSubgroup fE p n := by
  obtain ⟨g, hg⟩ := exists_mem_abelianLevel_of_mem_coverSubgroup f p n
    (fun g h ↦ closure_commutator_le_abelianLevel p n (hab g h)) hσ
  obtain ⟨σ₀, hσ₀⟩ := QuotientGroup.mk_surjective (f g)
  have hres₀ : res K F σ₀ = g := by
    change pi1Res K F (σ₀ : Pi1 K F) = g
    rw [hσ₀, hres]
  have h₀ : (conjGal e he σ₀ : Pi1 E FE) ∈ coverSubgroup fE p n := by
    refine conjGal_mem_coverSubgroup_of_mem_closure hcompat p n ?_
    rw [hres₀, hσ₀, mul_inv_cancel]
    exact Subgroup.one_mem _
  have h₁ : (conjGal e he (σ₀⁻¹ * σ) : Pi1 E FE) ∈ coverSubgroup fE p n := by
    refine conjGal_mem_coverSubgroup_of_mem_abelianLevel hcompat hFE hcontE hresE habE hab
      he_alg p n ?_
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hσ₀]
    exact hg
  have h := (coverSubgroup fE p n).mul_mem h₀ h₁
  rwa [← QuotientGroup.mk_mul, ← map_mul, mul_inv_cancel_left] at h

include hcompat in
/-- **The base change of the cover of `fE` is the cover of `f`**, on fields: every `σ` in the
preimage of `coverSubgroup f p n` fixes `e(coverField fE p n)` pointwise. -/
theorem apply_coverField [CharZero E]
    (hFE : IsCurveFunctionField E FE) (hcontE : Continuous fE)
    (hresE : ∀ g, pi1Res E FE (fE g) = g)
    (habE : ∀ g h, fE (g * h) * (fE g * fE h)⁻¹ ∈
      (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (he_alg : ∀ z : Ω FE, IsAlgebraic E z → IsAlgebraic K (e z))
    (he' : ∀ x : FE, ∃ y : F, e (algebraMap FE (Ω FE) x) = algebraMap F (Ω F) y)
    (p : ℕ) [Fact p.Prime] (n : ℕ) {σ : Gal(Ω F / F)}
    (hσ : (σ : Pi1 K F) ∈ coverSubgroup f p n) (x : coverField fE p n) :
    σ (e x) = e x := by
  have hx := (mem_fixedField_iff _ _).mp x.2 (conjGal e he' σ)
    (conjGal_mem_coverSubgroup hcompat hFE hcontE hresE habE hres hab he_alg p n hσ)
  rw [← apply_conjGal e he' σ, hx]

end Descent

end SectionConjecture
