import SectionConjecture.PartI.CoverDescent
import SectionConjecture.PartI.PointedRestriction

/-!
# The fundamental groups of a descended curve

Let `F/K` and `FE/E` be function fields, where `E ⊆ K` is a subfield of a number field, and let
`e : Ω_{FE} ≃ Ω_F` identify their algebraic closures, be the inclusion on `E`, carry `FE` into `F`,
and satisfy `F = K · e(FE)`, as in `PartI.MarkDescent`. Conjugation by `e` compares the Galois
groups:

* `e` carries the algebraic closure `Ē` of `E` in `Ω_{FE}` onto the algebraic closure `K̄` of `K`
  in `Ω_F` (`kbarEquiv`), since `K/E` is algebraic. So conjugation by `e` is an injective
  continuous homomorphism `conjGK : G_K → G_E`, onto the automorphisms of `Ē` fixing `e⁻¹(K)`;
* `conjGal : Gal(Ω_F/F) → Gal(Ω_{FE}/FE)` maps onto the automorphisms fixing `e⁻¹(K)`
  (`exists_conjGal_eq`), and it is compatible with `conjGK` on the constants (`res_conjGal`);
* `F/K` is a curve function field, the constant extension of `FE/E`
  (`isCurveFunctionField_of_descent`);
* `conjGal` matches the inertia kernels (`comap_conjGal_inertiaKernel`), by
  `inertiaKernel_le_comap_restriction` and `mem_inertiaKernel_of_geometric_restriction`;
* so it induces an injective continuous homomorphism `ι : π₁(X_K) → π₁(X_E)` that is compatible
  with `conjGK`, carries `Δ_K` onto `Δ_E`, and has as image the preimage of the image of `conjGK`
  (`exists_pi1Hom_of_descent`). These are the hypotheses of `PartI.exists_abelian_section_lift`.
-/

noncomputable section

namespace SectionConjecture

open IntermediateField

/-- Being a curve function field is invariant under isomorphism over the constants. -/
theorem IsCurveFunctionField.of_algEquiv {K F F' : Type} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] (h : IsCurveFunctionField K F) (φ : F ≃ₐ[K] F') :
    IsCurveFunctionField K F' := by
  classical
  refine ⟨?_, φ.trdeg_eq.symm.trans h.trdeg_eq_one, fun x hx ↦ ?_⟩
  · obtain ⟨t, ht⟩ := h.fg
    refine ⟨t.image φ, ?_⟩
    have : adjoin K ((φ : F →ₐ[K] F') '' (t : Set F)) = ⊤ := by
      rw [← adjoin_map, ht]
      exact eq_top_iff.mpr fun y _ ↦ (mem_map _).mpr ⟨φ.symm y, trivial, φ.apply_symm_apply y⟩
    rw [Finset.coe_image]
    exact this
  · obtain ⟨a, ha⟩ := h.algClosed (φ.symm x) (hx.algHom φ.symm.toAlgHom)
    exact ⟨a, by rw [← φ.commutes, ha, φ.apply_symm_apply]⟩

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
  {E : IntermediateField ℚ K} {FE : Type} [Field FE] [Algebra E FE]

section Constants

variable (e : Ω FE ≃+* Ω F)
  (hc : ∀ a : E, e (algebraMap FE (Ω FE) (algebraMap E FE a)) = algebraMap K (Ω F) a)

include hc

/-- `e` carries the algebraic closure of `E` in `Ω_{FE}` into the algebraic closure of `K` in
`Ω_F`. -/
theorem apply_mem_kbar (z : Kbar E FE) : e z ∈ Kbar K F :=
  mem_algebraicClosure_iff.mpr (isAlgebraic_apply_of_constants e (algebraMap E K) hc
    (mem_algebraicClosure_iff.mp z.2))

/-- `e⁻¹` carries the algebraic closure of `K` in `Ω_F` into the algebraic closure of `E` in
`Ω_{FE}`, since `K` is algebraic over `E`. -/
theorem symm_apply_mem_kbar (w : Kbar K F) : e.symm w ∈ Kbar E FE := by
  have : Algebra.IsAlgebraic E K := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  have hw : IsAlgebraic E (w : Ω F) := (mem_algebraicClosure_iff.mp w.2).restrictScalars E
  let eE : Ω F →ₐ[E] Ω FE :=
    { e.symm.toRingHom with
      commutes' := fun a ↦ by
        change e.symm (algebraMap K (Ω F) (a : K)) = algebraMap E (Ω FE) a
        rw [← hc a, RingEquiv.symm_apply_apply, ← IsScalarTower.algebraMap_apply] }
  exact mem_algebraicClosure_iff.mpr (hw.algHom eE)

/-- The restriction of `e` to the algebraic closures of the constants, `Ē ≃ K̄`. -/
def kbarEquiv : Kbar E FE ≃+* Kbar K F where
  toFun z := ⟨e z, apply_mem_kbar e hc z⟩
  invFun w := ⟨e.symm w, symm_apply_mem_kbar e hc w⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (map_mul e _ _)
  map_add' _ _ := Subtype.ext (map_add e _ _)

/-- `kbarEquiv` is `e` on elements. -/
theorem coe_kbarEquiv_apply (z : Kbar E FE) : (kbarEquiv e hc z : Ω F) = e z := rfl

/-- The inverse of `kbarEquiv` is `e⁻¹` on elements. -/
theorem coe_kbarEquiv_symm_apply (w : Kbar K F) : ((kbarEquiv e hc).symm w : Ω FE) = e.symm w :=
  rfl

/-- On `E`, the restriction of `e` is the inclusion `E ⊆ K`. -/
theorem kbarEquiv_algebraMap (a : E) :
    kbarEquiv e hc (algebraMap E (Kbar E FE) a) = algebraMap K (Kbar K F) a := by
  refine Subtype.ext ?_
  change e (algebraMap E (Ω FE) a) = algebraMap K (Ω F) a
  rw [IsScalarTower.algebraMap_apply E FE (Ω FE), hc]

/-- Conjugation by `e` on the absolute Galois groups of the constants, `g ↦ e⁻¹ g e`. -/
def conjGK : GK K F →* GK E FE where
  toFun g := AlgEquiv.ofRingEquiv
    (f := ((kbarEquiv e hc).trans g.toRingEquiv).trans (kbarEquiv e hc).symm) fun a ↦ by
      change (kbarEquiv e hc).symm (g (kbarEquiv e hc (algebraMap E (Kbar E FE) a))) = _
      rw [kbarEquiv_algebraMap, AlgEquiv.commutes, RingEquiv.symm_apply_eq,
        kbarEquiv_algebraMap]
  map_one' := AlgEquiv.ext fun x ↦ (kbarEquiv e hc).symm_apply_apply x
  map_mul' g h := AlgEquiv.ext fun x ↦ by
    change (kbarEquiv e hc).symm (g (h (kbarEquiv e hc x))) =
      (kbarEquiv e hc).symm (g (kbarEquiv e hc ((kbarEquiv e hc).symm (h (kbarEquiv e hc x)))))
    rw [RingEquiv.apply_symm_apply]

/-- `conjGK e hc g` acts as `e⁻¹ g e`. -/
theorem conjGK_apply (g : GK K F) (z : Kbar E FE) :
    conjGK e hc g z = (kbarEquiv e hc).symm (g (kbarEquiv e hc z)) := rfl

/-- Conjugation on the absolute Galois groups of the constants is injective. -/
theorem conjGK_injective : Function.Injective (conjGK e hc) := by
  intro g h hgh
  refine AlgEquiv.ext fun w ↦ ?_
  have := congrArg (kbarEquiv e hc) (AlgEquiv.congr_fun hgh ((kbarEquiv e hc).symm w))
  simpa only [conjGK_apply, RingEquiv.apply_symm_apply] using this

/-- Conjugation on the absolute Galois groups of the constants is continuous for the Krull
topologies. -/
theorem continuous_conjGK : Continuous (conjGK e hc) := by
  refine OAI.NumberTheory.Transcendence.continuous_krull_iff.mpr fun z _ g ↦ ?_
  filter_upwards [OAI.NumberTheory.Transcendence.eventually_krull_apply_eq
    (Algebra.IsAlgebraic.isAlgebraic (R := K) (kbarEquiv e hc z)) g] with h hh
  rw [conjGK_apply, conjGK_apply, hh]

/-- Conjugation by `e` is compatible with restriction to the constants. -/
theorem res_conjGal (he : ∀ x : FE, ∃ y : F, e (algebraMap FE (Ω FE) x) = algebraMap F (Ω F) y)
    (σ : Gal(Ω F / F)) : res E FE (conjGal e he σ) = conjGK e hc (res K F σ) := by
  refine AlgEquiv.ext fun z ↦ Subtype.ext ?_
  rw [res_apply_coe, conjGK_apply, coe_kbarEquiv_symm_apply, res_apply_coe,
    coe_kbarEquiv_apply, conjGal_apply]

/-- An automorphism `τ` of `Ē` in the image of `conjGK` fixes `e⁻¹(K)`. -/
theorem apply_symm_algebraMap_of_mem_range {τ : GK E FE} (hτ : τ ∈ (conjGK e hc).range)
    (a : K) :
    (τ ((kbarEquiv e hc).symm (algebraMap K (Kbar K F) a)) : Ω FE) =
      e.symm (algebraMap K (Ω F) a) := by
  obtain ⟨g, rfl⟩ := hτ
  rw [conjGK_apply, RingEquiv.apply_symm_apply, AlgEquiv.commutes, coe_kbarEquiv_symm_apply]
  rfl

end Constants

section Galois

variable {e : Ω FE ≃+* Ω F}
  (hc : ∀ a : E, e (algebraMap FE (Ω FE) (algebraMap E FE a)) = algebraMap K (Ω F) a)
  (he : ∀ x : FE, ∃ y : F, e (algebraMap FE (Ω FE) x) = algebraMap F (Ω F) y)
  (hgen : ∀ y : F, algebraMap F (Ω F) y ∈
    IntermediateField.adjoin K (Set.range fun x : FE ↦ e (algebraMap FE (Ω FE) x)))

omit [NumberField K] in
include hgen in
/-- **Conjugation by `e` maps onto the automorphisms fixing `e⁻¹(K)`.** An automorphism `τ` of
`Ω_{FE}` over `FE` that fixes `e⁻¹(K)` is `e⁻¹ σ e` for `σ = e τ e⁻¹`, which fixes `K` and
`e(FE)`, hence `F = K · e(FE)`. -/
theorem exists_conjGal_eq (τ : Gal(Ω FE / FE))
    (hτ : ∀ a : K, τ (e.symm (algebraMap K (Ω F) a)) = e.symm (algebraMap K (Ω F) a)) :
    ∃ σ : Gal(Ω F / F), conjGal e he σ = τ := by
  let ρ : Ω F →ₐ[K] Ω F :=
    { (e.symm.trans (τ.toRingEquiv.trans e)).toRingHom with
      commutes' := fun a ↦ by
        change e (τ (e.symm (algebraMap K (Ω F) a))) = algebraMap K (Ω F) a
        rw [hτ, RingEquiv.apply_symm_apply] }
  have hρ : ρ.comp (adjoin K (Set.range fun x : FE ↦ e (algebraMap FE (Ω FE) x))).val =
      (adjoin K (Set.range fun x : FE ↦ e (algebraMap FE (Ω FE) x))).val := by
    refine adjoin_algHom_ext K ?_
    rintro _ ⟨x, rfl⟩
    change e (τ (e.symm (e (algebraMap FE (Ω FE) x)))) = e (algebraMap FE (Ω FE) x)
    rw [RingEquiv.symm_apply_apply, AlgEquiv.commutes]
  refine ⟨AlgEquiv.ofRingEquiv (f := e.symm.trans (τ.toRingEquiv.trans e)) fun y ↦
    AlgHom.congr_fun hρ ⟨_, hgen y⟩, AlgEquiv.ext fun x ↦ ?_⟩
  rw [conjGal_apply]
  change e.symm (e (τ (e.symm (e x)))) = τ x
  rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]

include hc he hgen in
/-- **`F/K` is a curve function field**: it is the constant extension `K · e(FE)` of the curve
`FE/E` (`isCurve_adjoin_of_algebraic_constants`), and `e` identifies it with `F`. -/
theorem isCurveFunctionField_of_descent (hE : IsCurveFunctionField E FE) :
    IsCurveFunctionField K F := by
  have : Algebra.IsAlgebraic E K := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let f : FE →ₐ[E] Ω F :=
    { (e : Ω FE →+* Ω F).comp (algebraMap FE (Ω FE)) with commutes' := fun a ↦ hc a }
  have hf : (IsScalarTower.toAlgHom K F (Ω F)).fieldRange = adjoin K (Set.range f) := by
    refine le_antisymm ?_ (adjoin_le_iff.mpr ?_)
    · rintro _ ⟨y, rfl⟩
      exact hgen y
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := he x
      exact ⟨y, hy.symm⟩
  exact (isCurve_adjoin_of_algebraic_constants (C := K) hE f).of_algEquiv
    ((AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K F (Ω F))).trans (equivOfEq hf)).symm

include hc he hgen in
/-- **Conjugation by `e` matches the inertia kernels**: `conjGal⁻¹(inertiaKernel E FE)` is
`inertiaKernel K F`. Conjugation carries places of `Ω_F` over places of `F/K` to places of
`Ω_{FE}` over places of `FE/E`, and inertia to inertia (`inertiaKernel_le_comap_restriction`).
Conversely, an element `σ` whose conjugate lies in `inertiaKernel E FE` acts trivially on `K̄`
(`res_conjGal`), so it lies in `inertiaKernel K F` by the invariance of geometric covers under the
constant extension `F = K · e(FE)` of the curve `FE/E`
(`mem_inertiaKernel_of_geometric_restriction`, for the whole group `π₁(X_E)`). -/
theorem comap_conjGal_inertiaKernel (hE : IsCurveFunctionField E FE) :
    (inertiaKernel E FE).comap (conjGal e he) = inertiaKernel K F := by
  have : CharZero FE := charZero_of_injective_algebraMap (algebraMap E FE).injective
  have hi : (algebraMap K (Ω F)).comp (algebraMap E K) =
      (e : Ω FE →+* Ω F).comp (algebraMap E (Ω FE)) := by
    ext a
    change algebraMap K (Ω F) (a : K) = e (algebraMap E (Ω FE) a)
    rw [IsScalarTower.algebraMap_apply E FE (Ω FE), hc]
  refine le_antisymm (fun σ hσ ↦ ?_) (inertiaKernel_le_comap_restriction hE (algebraMap E K) e hi
    (conjGal e he) (continuous_conjGal e he) (apply_conjGal e he))
  have hσ1 : res K F σ = 1 := by
    apply conjGK_injective e hc
    rw [← res_conjGal e hc he, map_one]
    exact inertiaKernel_le_ker_res hσ
  have hsurj : Function.Surjective (pi1Res E FE) := fun g ↦ by
    obtain ⟨τ, hτ⟩ := surjective_res_of_curve hE g
    exact ⟨τ, hτ⟩
  have hbase : (algebraMap F (Ω F)).fieldRange = (algebraMap K (Ω F)).fieldRange ⊔
      (fixedField (((⊤ : OpenSubgroup (Pi1 E FE)) : Subgroup (Pi1 E FE)).comap
        (QuotientGroup.mk' (inertiaKernel E FE)))).toSubfield.map (e : Ω FE →+* Ω F) := by
    have hbot : (fixedField (((⊤ : OpenSubgroup (Pi1 E FE)) : Subgroup (Pi1 E FE)).comap
        (QuotientGroup.mk' (inertiaKernel E FE)))).toSubfield =
        (algebraMap FE (Ω FE)).fieldRange := by
      ext x
      rw [OpenSubgroup.toSubgroup_top, Subgroup.comap_top, InfiniteGalois.fixedField_bot]
      exact mem_bot
    rw [hbot]
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro _ ⟨y, rfl⟩
      have hy := hgen y
      rw [← mem_toSubfield, adjoin_toSubfield] at hy
      refine (Subfield.closure_le.mpr (Set.union_subset ?_ ?_)) hy
      · rintro _ ⟨a, rfl⟩
        exact (le_sup_left : (algebraMap K (Ω F)).fieldRange ≤ _) ⟨a, rfl⟩
      · rintro _ ⟨x, rfl⟩
        exact (le_sup_right : _ ≤ _ ⊔ (algebraMap FE (Ω FE)).fieldRange.map (e : Ω FE →+* Ω F))
          ⟨_, ⟨x, rfl⟩, rfl⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨algebraMap K F a, (IsScalarTower.algebraMap_apply K F (Ω F) a).symm⟩
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      obtain ⟨y, hy⟩ := he x
      exact ⟨y, hy.symm⟩
  exact mem_inertiaKernel_of_geometric_restriction hE ⊤ (by rw [OpenSubgroup.toSubgroup_top,
    Subgroup.map_top_of_surjective _ hsurj]) (isCurveFunctionField_of_descent hc he hgen hE)
    (algebraMap E K) e hi hbase σ hσ1 (conjGal e he σ) hσ (apply_conjGal e he σ)

include hc he hgen in
/-- **The fundamental groups of the descended curve.** Conjugation by `e` induces an injective
continuous homomorphism `ι : π₁(X_K) → π₁(X_E)`, compatible with conjugation `γ : G_K → G_E` on the
constants, that carries `Δ_K` onto `Δ_E` and whose image is the preimage of the image of `γ`: the
hypotheses of `PartI.exists_abelian_section_lift`.

Proof: `ι` is induced by `conjGal`, and it is injective since `conjGal` matches the inertia
kernels (`comap_conjGal_inertiaKernel`). `γ` is `conjGK`, compatible with `conjGal` by
`res_conjGal`. An element of `π₁(X_E)` whose image in `G_E` lies in the image of `γ` is represented
by an automorphism fixing `e⁻¹(K)` (`apply_symm_algebraMap_of_mem_range`), which is in the image
of `conjGal` (`exists_conjGal_eq`). -/
theorem exists_pi1Hom_of_descent (hE : IsCurveFunctionField E FE) :
    ∃ (γ : GK K F →* GK E FE) (ι : Pi1 K F →ₜ* Pi1 E FE),
      Function.Injective γ ∧ Continuous γ ∧ Function.Injective ι ∧
      (∀ x, pi1Res E FE (ι x) = γ (pi1Res K F x)) ∧
      (pi1Res K F).ker.map ι.toMonoidHom = (pi1Res E FE).ker ∧
      ι.toMonoidHom.range = γ.range.comap (pi1Res E FE) ∧
      (∀ σ : Gal(Ω F / F), ι (σ : Pi1 K F) = (conjGal e he σ : Pi1 E FE)) ∧
      ∀ σ : Gal(Ω F / F), res E FE (conjGal e he σ) = γ (res K F σ) := by
  have hI := comap_conjGal_inertiaKernel hc he hgen hE
  let ι₀ : Pi1 K F →* Pi1 E FE := QuotientGroup.map _ _ (conjGal e he) hI.ge
  have hι₀ : Continuous ι₀ :=
    (QuotientGroup.isQuotientMap_mk (inertiaKernel K F)).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp (continuous_conjGal e he))
  let ι : Pi1 K F →ₜ* Pi1 E FE := ⟨ι₀, hι₀⟩
  have hιmk (σ : Gal(Ω F / F)) : ι (σ : Pi1 K F) = (conjGal e he σ : Pi1 E FE) := rfl
  have hcomm (x : Pi1 K F) : pi1Res E FE (ι x) = conjGK e hc (pi1Res K F x) := by
    induction x using QuotientGroup.induction_on with
    | H σ => exact res_conjGal e hc he σ
  -- An element whose image in `G_E` lies in the image of `γ` is in the image of `ι`.
  have hsurj (y : Pi1 E FE) (hy : pi1Res E FE y ∈ (conjGK e hc).range) :
      ∃ σ : Gal(Ω F / F), ι (σ : Pi1 K F) = y := by
    obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨σ, hσ⟩ := exists_conjGal_eq he hgen τ fun a ↦ by
      have h := apply_symm_algebraMap_of_mem_range e hc hy a
      rwa [show pi1Res E FE (τ : Pi1 E FE) = res E FE τ from rfl, res_apply_coe,
        coe_kbarEquiv_symm_apply] at h
    exact ⟨σ, by rw [hιmk, hσ]⟩
  refine ⟨conjGK e hc, ι, conjGK_injective e hc, continuous_conjGK e hc, ?_, hcomm, ?_, ?_, hιmk,
    res_conjGal e hc he⟩
  · rw [injective_iff_map_eq_one]
    intro x hx
    induction x using QuotientGroup.induction_on with
    | H σ =>
      rw [hιmk, QuotientGroup.eq_one_iff] at hx
      rw [QuotientGroup.eq_one_iff, ← hI]
      exact hx
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker] at hx
      change pi1Res E FE (ι x) = 1
      rw [hcomm, hx, map_one]
    · intro hy
      obtain ⟨σ, rfl⟩ := hsurj y ⟨1, by rw [map_one, MonoidHom.mem_ker.mp hy]⟩
      refine ⟨σ, MonoidHom.mem_ker.mpr (conjGK_injective e hc ?_), rfl⟩
      rw [← hcomm, map_one]
      exact MonoidHom.mem_ker.mp hy
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨pi1Res K F x, (hcomm x).symm⟩
    · intro hy
      obtain ⟨σ, rfl⟩ := hsurj y hy
      exact ⟨σ, rfl⟩

end Galois

end SectionConjecture
