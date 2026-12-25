import SectionConjecture.PartI.DescentConj
import SectionConjecture.PartI.MarkCurveDescent

/-!
# The descent data carry the marks to the marks

Draft Lemma 8.2 (`lem:graph`, cutjoint.tex l.133–134 and l.155–156): "Conjugation permutes the
permitted places", so the conjugate of the section by the descent data is conjugate to the section
at every permitted place.

The setting is that of `PartI.CurveDescent`: `e : Ω_{FE} ≃ Ω_F` identifies algebraic closures, is
the inclusion `E ⊆ K` on constants and carries `FE` into `F`, with `F = K · e(FE)`. Fix
`τ ∈ Gal(Ω_{FE}/FE)` and put `ρ = e τ e⁻¹`, which permutes the marked residue graphs at the odd
primes (`markGraphSubgroup`).

A *marked valuation* is a valuation subring `W` of `Ω_F` with a residue map `r : W → ℚ̄_p` whose
graph on the geometric function field `K̄ · F` is a marked residue graph, with maximal domain: every
element of nonzero residue is a unit of `W`. Its decomposition
elements acting on `r` through `Gal(ℚ̄_p/ℚ_p)` play the role of the local section at `W`.

`exists_local_conj_of_markedValuations` derives local conjugacy at a place `V` of `K̄` over an odd
prime `p` from two properties of marked valuations:
* (`hmark`) at every place `V'` of `K̄` over `p`, some marked valuation carries the values of `f`
  on the decomposition group of `V'`, modulo `Δ'`;
* (`hrigid`) the decomposition elements of a marked valuation acting through `Gal(ℚ̄_p/ℚ_p)` are,
  modulo `Δ'`, the values of one geometric conjugate of `f`.

Apply `hmark` at `V₀ = ρ⁻¹(V)`. Transport the marked valuation by `ρ`; it stays marked since `ρ`
permutes the marked residue graphs. Transport the decomposition elements carrying `f` as well.
Then apply `hrigid` to the transported marked valuation. The comparison of the classes modulo
`Δ'` uses `mem_closure_commutator_of_descent_rel`.
-/

noncomputable section

namespace SectionConjecture.PartI

open IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar GQp)
open scoped Pointwise

variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
  {E : IntermediateField ℚ K} {FE : Type} [Field FE] [Algebra E FE]
  {e : Ω FE ≃+* Ω F}
  (he : ∀ x : FE, ∃ y : F, e (algebraMap FE (Ω FE) x) = algebraMap F (Ω F) y)
  (hc : ∀ a : E, e (algebraMap FE (Ω FE) (algebraMap E FE a)) = algebraMap K (Ω F) a)
  (hF : IsCurveFunctionField K F)
  (hgen : ∀ y : F, algebraMap F (Ω F) y ∈
    IntermediateField.adjoin K (Set.range fun x : FE ↦ e (algebraMap FE (Ω FE) x)))

omit [CharZero K] in
/-- Two automorphisms of `Ω_F` over `F` with the same restriction to `K̄` agree on `K̄ · F`. -/
theorem eq_on_geomField_of_res_eq {σ σ' : Gal(Ω F / F)} (h : res K F σ = res K F σ')
    {x : Ω F} (hx : x ∈ geomField K F) : σ x = σ' x := by
  have hagree : geomField K F ≤ σ.toRingHom.eqLocusField σ'.toRingHom := by
    refine sup_le ?_ ?_
    · intro y hy
      let c : Kbar K F := ⟨y, hy⟩
      change σ (c : Ω F) = σ' (c : Ω F)
      rw [← res_apply_coe K F σ c, ← res_apply_coe K F σ' c, h]
    · rintro _ ⟨a, rfl⟩
      change σ (algebraMap F (Ω F) a) = σ' (algebraMap F (Ω F) a)
      rw [AlgEquiv.commutes, AlgEquiv.commutes]
  exact hagree hx

omit [CharZero K] [Algebra K F] in
/-- Membership in a decomposition group, elementwise. -/
theorem mem_decompositionSubgroup_of_forall {σ : Gal(Ω F / F)} {U : ValuationSubring (Ω F)}
    (h : ∀ x, σ x ∈ U ↔ x ∈ U) : σ ∈ ValuationSubring.decompositionSubgroup F U := by
  refine MulAction.mem_stabilizer_iff.mpr ?_
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← h, AlgEquiv.smul_def,
    AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]

omit [CharZero K] [Algebra K F] in
/-- An element of a decomposition group preserves the valuation subring, elementwise. -/
theorem apply_mem_iff_of_mem_decompositionSubgroup {σ : Gal(Ω F / F)}
    {U : ValuationSubring (Ω F)} (h : σ ∈ ValuationSubring.decompositionSubgroup F U) (x : Ω F) :
    σ x ∈ U ↔ x ∈ U := by
  have h1 := MulAction.mem_stabilizer_iff.mp h
  calc σ x ∈ U ↔ σ x ∈ σ • U := by rw [h1]
    _ ↔ x ∈ U := by
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
        ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

include he hc hF hgen in
/-- **The descent data preserve the class of the section at an odd place, from the marked
valuations** (draft Lemma 8.2, `lem:graph`, cutjoint.tex l.133–134 and l.155–156: "Conjugation
permutes the permitted places"). Write `ρ = e τ e⁻¹` and `Δ'` for the closure of the commutator
subgroup of the geometric fundamental group. Let `V` be a place of `K̄` over an odd prime `p`.
Suppose that `ρ` permutes the marked residue graphs (`markGraphSubgroup`), and:
* (`hmark`) at every place `V'` of `K̄` over `p`, some marked valuation `(W, r)` carries the values
  of `f` on the decomposition group of `V'` modulo `Δ'`, by decomposition elements of `W` acting
  on `r` through `Gal(ℚ̄_p/ℚ_p)`;
* (`hrigid`) for each marked valuation `(W, r)`, one geometric conjugate of `f` takes, modulo `Δ'`,
  the class of every decomposition element of `W` acting on `r` through `Gal(ℚ̄_p/ℚ_p)`.

Then there is a geometric `a` such that the following holds whenever `σ ∈ Gal(Ω_F/F)` agrees with
`f(σ|_K̄)` modulo `Δ'`, and `σ' = ρ σ ρ⁻¹` lies in `Gal(Ω_F/F)` and restricts into the
decomposition group of `V`: the element `σ'` agrees with `a f(σ'|_K̄) a⁻¹` modulo `Δ'`.

Proof. Apply `hmark` at `V₀ = ρ⁻¹(V)`, which contains the restriction of `σ` to `K̄`. This gives
a marked valuation `(W₀, r₀)` and a decomposition element `τ₀` of `W₀` agreeing with `σ` modulo
`Δ'`. The transported pair `(ρ(W₀), r₀ ∘ ρ⁻¹)` is a marked valuation, since `ρ⁻¹` permutes the
marked residue graphs and preserves `K̄ · F`. The element `τ' = ρ τ₀ ρ⁻¹` fixes `F`, since `τ₀` agrees
with `σ` on `K̄ · F`, and it is a decomposition element of the transported pair. By `hrigid`, `τ'`
agrees with `a f(τ'|_K̄) a⁻¹` modulo `Δ'`, where `a` depends only on the transported pair. Finally
`σ'⁻¹ τ' = ρ (σ⁻¹ τ₀) ρ⁻¹` lies in `Δ'` with `σ⁻¹ τ₀` (`mem_closure_commutator_of_descent_rel`). -/
theorem exists_local_conj_of_markedValuations [NumberField K] (hFE : IsCurveFunctionField E FE)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (f : GK K F → Pi1 K F)
    (hres : ∀ g, pi1Res K F (f g) = g) (τ : Gal(Ω FE / FE))
    (hρ : e.symm.trans (τ.toRingEquiv.trans e) ∈ markGraphSubgroup φ f)
    {p : ℕ} [Fact p.Prime] (hp : Odd p) (V : ValuationSubring (Kbar K F))
    (hpV : V.valuation (p : Kbar K F) < 1)
    (hmark : ∀ V' : ValuationSubring (Kbar K F), V'.valuation (p : Kbar K F) < 1 →
      ∃ (W : ValuationSubring (Ω F)) (r : W →+* Qpbar p),
        {z : Ω F × Qpbar p | z.1 ∈ geomField K F ∧ ∃ hz : z.1 ∈ W, r ⟨z.1, hz⟩ = z.2} ∈
          markedResidueGraphs φ f p ∧ (∀ z : W, r z ≠ 0 → (z : Ω F)⁻¹ ∈ W) ∧
        ∀ x ∈ ValuationSubring.decompositionSubgroup K V',
          ∃ σ ∈ ValuationSubring.decompositionSubgroup F W,
            (∃ g : GQp p, ∀ z (hz : z ∈ W) (hz' : σ z ∈ W), r ⟨σ z, hz'⟩ = g (r ⟨z, hz⟩)) ∧
            (σ : Pi1 K F) * (f x)⁻¹ ∈
              (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (hrigid : ∀ (W : ValuationSubring (Ω F)) (r : W →+* Qpbar p),
      {z : Ω F × Qpbar p | z.1 ∈ geomField K F ∧ ∃ hz : z.1 ∈ W, r ⟨z.1, hz⟩ = z.2} ∈
        markedResidueGraphs φ f p → (∀ z : W, r z ≠ 0 → (z : Ω F)⁻¹ ∈ W) →
      ∃ a ∈ (pi1Res K F).ker, ∀ σ ∈ ValuationSubring.decompositionSubgroup F W,
        (∃ g : GQp p, ∀ z (hz : z ∈ W) (hz' : σ z ∈ W), r ⟨σ z, hz'⟩ = g (r ⟨z, hz⟩)) →
        (σ : Pi1 K F) * (a * f (res K F σ) * a⁻¹)⁻¹ ∈
          (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) :
    ∃ a ∈ (pi1Res K F).ker, ∀ σ σ' : Gal(Ω F / F),
      (∀ x, σ' (e (τ (e.symm x))) = e (τ (e.symm (σ x)))) →
      res K F σ' ∈ ValuationSubring.decompositionSubgroup K V →
      (σ : Pi1 K F) * (f (res K F σ))⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure →
      (σ' : Pi1 K F) * (a * f (res K F σ') * a⁻¹)⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  classical
  set D := (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure with hD
  have hDn : D.Normal := Subgroup.is_normal_topologicalClosure _
  have hDle : D ≤ (pi1Res K F).ker :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le_left _ _)
      (isClosed_ker_pi1Res K F)
  set ρ : RingAut (Ω F) := e.symm.trans (τ.toRingEquiv.trans e) with hρdef
  have hρinv : IsMarkGraph φ f ρ⁻¹ := inv_mem hρ
  have hgeom (x : Ω F) : x ∈ geomField K F ↔ ρ.symm x ∈ geomField K F := hρinv.1 x
  -- The restriction of `ρ` to `K̄`, and `V₀ = ρ⁻¹(V)`.
  let ρK : Kbar K F →+* Kbar K F :=
    (ρ : Ω F →+* Ω F).restrict (Kbar K F) (Kbar K F) fun c hc ↦ apply_mem_kbar ρ ⟨c, hc⟩
  have hρK (c : Kbar K F) : (ρK c : Ω F) = ρ c := rfl
  let V₀ := V.comap ρK
  have hp0 : (p : Kbar K F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hlt (U : ValuationSubring (Kbar K F)) :
      U.valuation (p : Kbar K F) < 1 ↔ (p : Kbar K F)⁻¹ ∉ U := by
    rw [← U.valuation_le_one_iff, map_inv₀, not_le,
      one_lt_inv₀ ((Valuation.pos_iff _).mpr hp0)]
  have hpV₀ : V₀.valuation (p : Kbar K F) < 1 := by
    rw [hlt] at hpV ⊢
    change ρK (p : Kbar K F)⁻¹ ∉ V
    rwa [map_inv₀, map_natCast]
  obtain ⟨W₀, r₀, hG₀, hr₀, hrep⟩ := hmark V₀ hpV₀
  -- The transported marked valuation.
  let W' : ValuationSubring (Ω F) := W₀.comap (ρ.symm : Ω F →+* Ω F)
  let r' : W' →+* Qpbar p :=
    r₀.comp ((ρ.symm : Ω F →+* Ω F).restrict W' W₀ fun _ hx ↦ hx)
  have hr' (z : Ω F) (hz : z ∈ W') : r' ⟨z, hz⟩ = r₀ ⟨ρ.symm z, hz⟩ := rfl
  have hG' : {z : Ω F × Qpbar p | z.1 ∈ geomField K F ∧ ∃ hz : z.1 ∈ W', r' ⟨z.1, hz⟩ = z.2} ∈
      markedResidueGraphs φ f p := by
    have h := (hρinv.2 p hp _).mp hG₀
    convert h using 1
    ext ⟨x, y⟩
    change (x ∈ geomField K F ∧ ∃ hz : ρ.symm x ∈ W₀, r₀ ⟨ρ.symm x, hz⟩ = y) ↔
      (ρ.symm x ∈ geomField K F ∧ ∃ hz : ρ.symm x ∈ W₀, r₀ ⟨ρ.symm x, hz⟩ = y)
    rw [← hgeom]
  have hr'max (z : W') (hz : r' z ≠ 0) : (z : Ω F)⁻¹ ∈ W' := by
    change ρ.symm (z : Ω F)⁻¹ ∈ W₀
    rw [map_inv₀]
    exact hr₀ ⟨ρ.symm z, z.2⟩ hz
  obtain ⟨a, ha, hrig⟩ := hrigid W' r' hG' hr'max
  refine ⟨a, ha, fun σ σ' hrel hσ' hσ ↦ ?_⟩
  have hrelρ (x : Ω F) : σ' (ρ x) = ρ (σ x) := hrel x
  have hσinv (x : Ω F) : σ (ρ.symm x) = ρ.symm (σ' x) := by
    have h1 := hrelρ (ρ.symm x)
    rw [RingEquiv.apply_symm_apply] at h1
    rw [h1, RingEquiv.symm_apply_apply]
  -- `σ|_K̄` lies in the decomposition group of `V₀`.
  have hσ₀ : res K F σ ∈ ValuationSubring.decompositionSubgroup K V₀ := by
    have hσ'V := MulAction.mem_stabilizer_iff.mp hσ'
    refine MulAction.mem_stabilizer_iff.mpr ?_
    ext c
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change ρK ((res K F σ)⁻¹ • c) ∈ V ↔ ρK c ∈ V
    have key : ρK ((res K F σ)⁻¹ • c) = (res K F σ')⁻¹ • ρK c := by
      apply Subtype.ext
      rw [hρK, ← map_inv, ← map_inv, AlgEquiv.smul_def, AlgEquiv.smul_def, res_apply_coe,
        res_apply_coe, hρK]
      apply σ'.injective
      rw [hrelρ, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, mul_inv_cancel, mul_inv_cancel,
        AlgEquiv.one_apply, AlgEquiv.one_apply]
    rw [key, ← ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, hσ'V]
  obtain ⟨τ₀, hτ₀W, ⟨g, hg⟩, hτ₀f⟩ := hrep (res K F σ) hσ₀
  have hτ₀res : res K F τ₀ = res K F σ := by
    have h1 := MonoidHom.mem_ker.mp (hDle hτ₀f)
    rw [map_mul, map_inv, hres, mul_inv_eq_one] at h1
    exact h1
  have hagree {x : Ω F} (hx : x ∈ geomField K F) : τ₀ x = σ x :=
    eq_on_geomField_of_res_eq hτ₀res hx
  -- The transported decomposition element `τ' = ρ τ₀ ρ⁻¹`.
  have hτ'F (y : F) : (ρ.symm.trans (τ₀.toRingEquiv.trans ρ)) (algebraMap F (Ω F) y) =
      algebraMap F (Ω F) y := by
    have hy : ρ.symm (algebraMap F (Ω F) y) ∈ geomField K F :=
      (hgeom _).mp (le_sup_right (a := (Kbar K F).toSubfield) ⟨y, rfl⟩)
    change ρ (τ₀ (ρ.symm (algebraMap F (Ω F) y))) = _
    rw [hagree hy, hσinv, AlgEquiv.commutes, RingEquiv.apply_symm_apply]
  let τ' : Gal(Ω F / F) := AlgEquiv.ofRingEquiv (f := ρ.symm.trans (τ₀.toRingEquiv.trans ρ)) hτ'F
  have hτ' (x : Ω F) : τ' x = ρ (τ₀ (ρ.symm x)) := rfl
  have hτ'W : τ' ∈ ValuationSubring.decompositionSubgroup F W' := by
    refine mem_decompositionSubgroup_of_forall fun x ↦ ?_
    change ρ.symm (τ' x) ∈ W₀ ↔ ρ.symm x ∈ W₀
    rw [hτ', RingEquiv.symm_apply_apply]
    exact apply_mem_iff_of_mem_decompositionSubgroup hτ₀W _
  have hτ'g : ∀ z (hz : z ∈ W') (hz' : τ' z ∈ W'), r' ⟨τ' z, hz'⟩ = g (r' ⟨z, hz⟩) := by
    intro z hz hz'
    have hz'' : τ₀ (ρ.symm z) ∈ W₀ :=
      (apply_mem_iff_of_mem_decompositionSubgroup hτ₀W _).mpr hz
    rw [hr', hr', ← hg (ρ.symm z) hz hz'']
    congr 2
    rw [hτ', RingEquiv.symm_apply_apply]
  have hfin := hrig τ' hτ'W ⟨g, hτ'g⟩
  -- `σ'⁻¹ τ'` lies in `Δ'`.
  have hκ : ((σ⁻¹ * τ₀ : Gal(Ω F / F)) : Pi1 K F) ∈ D := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    have h1 := D.mul_mem (D.inv_mem hσ) hτ₀f
    convert hDn.conj_mem _ h1 (f (res K F σ))⁻¹ using 1
    group
  have hrelκ (x : Ω F) : (σ'⁻¹ * τ') (e (τ (e.symm x))) = e (τ (e.symm ((σ⁻¹ * τ₀) x))) := by
    change σ'⁻¹ (τ' (ρ x)) = ρ (σ⁻¹ (τ₀ x))
    rw [hτ', RingEquiv.symm_apply_apply]
    apply σ'.injective
    rw [hrelρ, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, ← AlgEquiv.mul_apply,
      mul_inv_cancel, AlgEquiv.one_apply]
  have hκ' := mem_closure_commutator_of_descent_rel he hc hF hgen hFE τ hrelκ hκ
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hκ'
  have hres' : res K F τ' = res K F σ' := by
    have h1 := MonoidHom.mem_ker.mp (hDle hκ')
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1.symm
  rw [hres'] at hfin
  convert D.mul_mem (hDn.conj_mem _ (D.inv_mem hκ') (σ' : Pi1 K F)) hfin using 1
  group

end SectionConjecture.PartI
