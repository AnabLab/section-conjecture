import SectionConjecture.PartI.PermutationLevels
import TauCeti.RepresentationTheory.Homological.ContCohomology.Shapiro.AllDegrees

/-!
# Shapiro's lemma for the twisted permutation modules (draft §5)

Item P1 of the proof plan of Theorem 5.1 (#557, #705). In §5 of the draft (`splitglobal.tex`
l.314–318): "Consequently `ℚ_p[Γ/P_j](1)` is the permutation module twisted by `(1)` for `C_n`
together with this field extension. By Shapiro the rational cohomology in degree two is computed
over `L_j` with the twisted permutation coefficients of `C_n`."

Let `π : 𝒢 →* Γ` be a continuous surjection of topological groups with `𝒢` profinite, `P` an
open subgroup of `Γ` of finite index, and `A` a discrete `𝒢`-module. Put `U = π⁻¹(P)`.

* `TwistedPerm.coindEquiv`: the `𝒢`-equivariant isomorphism
  `A[Γ/P] ≃+ Coind_U^𝒢 A`, `F ↦ (g ↦ g • F((π g)⁻¹ P))`, onto TauCeti's coinduced module
  (`TauCeti.DiscreteCoind`, with `(h • f) x = f (x h)`).
* `TwistedPerm.shapiroIso`: Shapiro's lemma for `A[Γ/P]`,
  `Hⁿ(𝒢, A[Γ/P]) ≅ Hⁿ(U, A)`. It is TauCeti's `shapiroIso` after `coindEquiv`.

For `𝒢 = Π`, `P = P_j` and `A = μ_{p^m}` this is Shapiro for the finite levels of
`ℚ_p[Γ/P_j](1)`. TauCeti's Shapiro is stated for discrete coefficients, so the rational version
of the draft is the inverse limit of these, tensored with `ℚ_p`.
-/

namespace SectionConjecture.PartI

open CategoryTheory TauCeti TauCeti.ContinuousCohomology

namespace TwistedPerm

universe u

variable {𝒢 Γ : Type u} [Group 𝒢] [Group Γ] [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢]
  [TopologicalSpace Γ]
  {π : 𝒢 →* Γ} {P : Subgroup Γ} {A : Type u} [AddCommGroup A] [TopologicalSpace A]
  [DiscreteTopology A] [DistribMulAction 𝒢 A] [ContinuousSMul 𝒢 A]

omit [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [TopologicalSpace Γ] [AddCommGroup A]
  [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction 𝒢 A] [ContinuousSMul 𝒢 A] in
/-- The value `F((π g)⁻¹ P)`, as a function of `g`, is constant on the right cosets of `π⁻¹(P)`. -/
theorem apply_mk_inv_mul (F : TwistedPerm π P A) {u : 𝒢} (hu : u ∈ P.comap π) (g : 𝒢) :
    toFun F (((π (u * g))⁻¹ : Γ) : Γ ⧸ P) = toFun F (((π g)⁻¹ : Γ) : Γ ⧸ P) := by
  congr 1
  refine QuotientGroup.eq.mpr ?_
  simpa [mul_assoc] using hu

omit [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction 𝒢 A]
  [ContinuousSMul 𝒢 A] in
theorem isLocallyConstant_apply_mk_inv (hπ : Continuous π) (hP : IsOpen (P : Set Γ))
    (F : TwistedPerm π P A) :
    IsLocallyConstant fun g : 𝒢 => toFun F (((π g)⁻¹ : Γ) : Γ ⧸ P) := by
  intro s
  refine isOpen_iff_forall_mem_open.mpr fun g hg => ?_
  refine ⟨(fun x => x * g⁻¹) ⁻¹' (P.comap π : Set 𝒢), fun x hx => ?_,
    (hP.preimage hπ).preimage (continuous_mul_const g⁻¹), by simp⟩
  have h := apply_mk_inv_mul F hx g
  rw [inv_mul_cancel_right] at h
  simpa [Set.mem_preimage, h] using hg

/-- The map `A[Γ/P] → Coind_U^𝒢 A`, `F ↦ (g ↦ g • F((π g)⁻¹ P))`. -/
noncomputable def toCoind (hπ : Continuous π) (hP : IsOpen (P : Set Γ))
    (F : TwistedPerm π P A) : DiscreteCoind 𝒢 (P.comap π) A :=
  DiscreteCoind.mk 𝒢 (P.comap π) A (fun g => g • toFun F (((π g)⁻¹ : Γ) : Γ ⧸ P))
    (IsLocallyConstant.iff_continuous _ |>.mpr
      (continuous_id.smul (isLocallyConstant_apply_mk_inv hπ hP F).continuous))
    fun u g => by
      simp only [apply_mk_inv_mul F u.2 g, mul_smul]
      rfl

@[simp]
theorem toCoind_apply (hπ : Continuous π) (hP : IsOpen (P : Set Γ)) (F : TwistedPerm π P A)
    (g : 𝒢) : toCoind hπ hP F g = g • toFun F (((π g)⁻¹ : Γ) : Γ ⧸ P) :=
  rfl

/-- The inverse map `Coind_U^𝒢 A → A[Γ/P]`: the value at `x` is `g⁻¹ • f g` for any `g` with
`(π g)⁻¹ P = x`. -/
noncomputable def ofCoind (hπ : Function.Surjective π) (f : DiscreteCoind 𝒢 (P.comap π) A) :
    TwistedPerm π P A :=
  ofFun fun x => (Function.surjInv hπ (Quotient.out x)⁻¹)⁻¹ •
    f (Function.surjInv hπ (Quotient.out x)⁻¹)

omit [TopologicalSpace 𝒢] [IsTopologicalGroup 𝒢] [TopologicalSpace Γ] in
theorem mk_inv_surjInv (hπ : Function.Surjective π) (x : Γ ⧸ P) :
    (((π (Function.surjInv hπ (Quotient.out x)⁻¹))⁻¹ : Γ) : Γ ⧸ P) = x := by
  rw [Function.surjInv_eq hπ, inv_inv, QuotientGroup.out_eq']

/-- **The twisted permutation module is coinduced** (draft §5, splitglobal.tex l.314–318): the
`𝒢`-equivariant isomorphism `A[Γ/P] ≃+ Coind_U^𝒢 A`, `U = π⁻¹(P)`, sending `F` to
`g ↦ g • F((π g)⁻¹ P)` (`coindEquiv_smul`). -/
noncomputable def coindEquiv (hπ : Continuous π) (hπ' : Function.Surjective π)
    (hP : IsOpen (P : Set Γ)) : TwistedPerm π P A ≃+ DiscreteCoind 𝒢 (P.comap π) A where
  toFun := toCoind hπ hP
  invFun := ofCoind hπ'
  left_inv F := by
    ext x
    simp only [ofCoind, toFun_ofFun, toCoind_apply, inv_smul_smul, mk_inv_surjInv]
  right_inv f := by
    ext h
    set g := Function.surjInv hπ' (Quotient.out ((((π h)⁻¹ : Γ)) : Γ ⧸ P))⁻¹
    have hg : (((π g)⁻¹ : Γ) : Γ ⧸ P) = (((π h)⁻¹ : Γ) : Γ ⧸ P) := mk_inv_surjInv hπ' _
    have hu : g * h⁻¹ ∈ P.comap π := by
      have := QuotientGroup.eq.mp hg
      simpa using this
    have hgh : g = (⟨g * h⁻¹, hu⟩ : P.comap π) * h := by simp
    simp only [toCoind_apply, ofCoind, toFun_ofFun]
    change h • (g⁻¹ • f g) = f h
    rw [hgh, DiscreteCoind.apply_mul, ← hgh, Subgroup.smul_def, ← mul_smul, ← mul_smul]
    simp [mul_assoc]
  map_add' F F' := by
    ext g
    simp [smul_add]

@[simp]
theorem coindEquiv_apply (hπ : Continuous π) (hπ' : Function.Surjective π)
    (hP : IsOpen (P : Set Γ)) (F : TwistedPerm π P A) (g : 𝒢) :
    coindEquiv hπ hπ' hP F g = g • toFun F (((π g)⁻¹ : Γ) : Γ ⧸ P) :=
  toCoind_apply hπ hP F g

theorem coindEquiv_smul (hπ : Continuous π) (hπ' : Function.Surjective π)
    (hP : IsOpen (P : Set Γ)) (h : 𝒢) (F : TwistedPerm π P A) :
    coindEquiv hπ hπ' hP (h • F) = h • coindEquiv hπ hπ' hP F := by
  ext x
  rw [DiscreteCoind.coe_smul, coindEquiv_apply, coindEquiv_apply, toFun_smul, map_mul,
    mul_inv_rev, mul_smul]
  rfl

variable [CompactSpace 𝒢] [TotallyDisconnectedSpace 𝒢] [Finite (Γ ⧸ P)]

/-- **Shapiro's lemma for the twisted permutation module** (draft §5, splitglobal.tex
l.314–318): `Hⁿ(𝒢, A[Γ/P]) ≅ Hⁿ(π⁻¹(P), A)` for a continuous surjection `π : 𝒢 → Γ` of a
profinite group, an open subgroup `P` of finite index and a discrete `𝒢`-module `A`. This is
TauCeti's `shapiroIso` after `coindEquiv`. -/
noncomputable def shapiroIso (hπ : Continuous π) (hπ' : Function.Surjective π)
    (hP : IsOpen (P : Set Γ)) (n : ℕ) :
    continuousCohomology n (ofDiscreteModule ℤ 𝒢 (TwistedPerm π P A)) ≅
      continuousCohomology n (ofDiscreteModule ℤ (P.comap π) A) :=
  (continuousCohomologyFunctor ℤ 𝒢 n).mapIso
      (ofDiscreteModuleIso (coindEquiv hπ hπ' hP).toIntLinearEquiv
        (coindEquiv_smul hπ hπ' hP)) ≪≫
    TauCeti.ContinuousCohomology.shapiroIso (P.comap π)
      (Subgroup.isClosed_of_isOpen _ (hP.preimage hπ)) A n

end TwistedPerm

end SectionConjecture.PartI
