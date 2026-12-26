import SectionConjecture.PartI.KummerPairsPush
import SectionConjecture.Ported.TauCeti.Topology.Algebra.ContinuousMonoidHom.SubgroupComap

/-!
# Shapiro–Kummer characters at an arbitrary level

Draft §5, splitglobal.tex l.141–150 and l.174–178 ("Shapiro on the geometric group followed by
Kummer theory"). Let `H ⊇ G` be an open level of finite index in `Γ`, with geometric stabilizer
`Δ_H` (`geomStab`), whose fixed field `L_{Δ_H}` (`levelField`) has absolute Galois group
`geomPreimage Δ_H`. The Kummer characters of `Gal(Ω/L_{Δ_H})` that are unramified are the Shapiro
characters `ζ_m^{Sh(v)}`. Both directions are stated here once, for every such `H`. The global
levels `T/p^n`, where `L_{Δ_n} = K̄ · F_n` (`exists_hasShapiroKummer`,
`exists_hasShapiroKummer_of_zsmul_eq`), and the local levels `T_{b,n}` of `Π_v`, where `L_{Δ_H}` is
the function field `B_H` of `C_{n,K̄}/A` (`exists_localKummerWitness`,
`exists_hasShapiroKummer_of_dvd`), are cases.

* `exists_hasShapiroKummer_levelField`: Hilbert 90. Every `v ∈ V(H, m)` gives a unit of `L_{Δ_H}`
  with the Kummer character `ζ_m^{Sh(v)}`.
* `exists_hasShapiroKummer_of_inertia_fixes`: conversely, for `2 ≤ genus K F` and a primitive
  `p^m`-th root of unity `ζ_m`, a unit of `L_{Δ_H}` with a `p^m`-th root fixed by the inertia
  kernel has the Kummer character `ζ_m^{Sh(v)}` for some `v`.
* `Standard.mem_divisibleUnits_iff_forall_dvd_ord`, `levelCoverField_eq_adjoin`,
  `isCurveFunctionField_levelCoverField`: what it takes to apply the Kummer criteria of
  `Standard.KummerCharacters` (`dvd_ord_of_inertia_fixes`, `inertia_fixes_of_dvd_ord`) to
  `B_U = L_U ∩ K̄ · F_n` (`levelCoverField`).
-/

noncomputable section

namespace SectionConjecture

open Standard.GeometricTower
open scoped Semidirect

namespace Standard

variable {k L : Type} [Field k] [Field L] [Algebra k L]

/-- **`div a ∈ m · Div(L)`** (`divisibleUnits`, on TauCeti's places) exactly when `m` divides the
order of `a` at every `Place` of `L/k`, the two kinds of places being the same
(`Place.tauCetiEquiv`). -/
theorem mem_divisibleUnits_iff_forall_dvd_ord (hL : TauCeti.IsFunctionField k L) {m : ℕ}
    {a : Lˣ} : a ∈ divisibleUnits hL m ↔ ∀ P : Place k L, (m : ℤ) ∣ P.ord (a : L) := by
  let t : L ≃ₐ[k] L := AlgEquiv.refl
  rw [mem_divisibleUnits, ← (Place.tauCetiEquiv t).forall_congr_right]
  refine forall_congr' fun P ↦ ?_
  rw [TauCeti.Divisor.coeff_principal, ← Place.ord_tauCetiEquiv t P (a : L)]
  rfl

end Standard

section Shapiro

open TauCeti

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] {p : ℕ} [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p)) (hρ : Continuous ρ) (hχ : Continuous χ)
  (H : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ H)] (hH : IsOpen (H : Set (Gamma ρ)))
  (hHG : ∀ g : tateImage ρ, SemidirectProduct.inr g ∈ H)

/-- **Hilbert 90 for the Shapiro characters** at any level `H` (draft §5, splitglobal.tex
l.141–150 and l.174–178): for `v ∈ V(H, m)` and `ζ_m^{p^m} = 1` there is `a ∈ L_{Δ_H}ˣ` with the
Kummer character `ζ_m^{Sh(v)}` on `Gal(Ω/L_{Δ_H})` (`HasShapiroKummer`). `L_{Δ_H}` contains the
roots of unity, and `Gal(Ω/L_{Δ_H})` is `geomPreimage Δ_H` (`fixingSubgroup_levelField`). The
character `σ ↦ ζ_m^{Sh(v)(σ̄)}` of `Gal(Ω/L_{Δ_H})` is continuous, since `Sh(v)` is, so by
Hilbert 90 it is the Kummer character of some `a` (`Standard.KummerFixing.exists_kummerChar_eq`).
-/
theorem exists_hasShapiroKummer_levelField (ζ : ℕ → Ω F) {m : ℕ} (hζ : ζ m ^ p ^ m = 1)
    (v : (levelEdgeCoeffs p s χ H m hρ hχ hH).V) :
    ∃ a : (levelField (geomStab s H))ˣ, HasShapiroKummer s χ hD hρ hχ H hH hHG ζ m v
      ((a : levelField (geomStab s H)) : Ω F) := by
  classical
  have := totallyDisconnectedSpace_geomKernel ρ hD
  have hm : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  set V := geomStab s H
  have hfixV : (levelField V).fixingSubgroup = geomPreimage K F p V :=
    fixingSubgroup_levelField V (isClosed_geomStab s hρ _ hH)
  have hμ : ∀ z : Ω F, z ^ (p ^ m) = 1 → z ∈ levelField V := fun z hz ↦
    constants_mem_levelField V ⟨z, (mem_algebraicClosure_iff' (F := K)).mpr
      ⟨Polynomial.X ^ (p ^ m) - Polynomial.C 1, Polynomial.monic_X_pow_sub_C _ hm, by simp [hz]⟩⟩
  -- `σ ↦ Sh(v)(σ̄)` on `Gal(Ω/L_{Δ_H})`, and the character `σ ↦ ζ_m^{Sh(v)(σ̄)}`
  let ψ : (levelField V).fixingSubgroup →* Multiplicative (ZMod (p ^ m)) :=
    ((Additive.toMul (levelShapiro p s χ H m hρ hχ hH hHG v)).toMonoidHom.comp
      (inclK.subgroupComap (levelStab s H))).comp
      ((geomPreimageProj V).comp (MulEquiv.subgroupCongr hfixV).toMonoidHom)
  have hψ : Continuous ψ := by
    refine (map_continuous (Additive.toMul (levelShapiro p s χ H m hρ hχ hH hHG v))).comp
      (Continuous.subtype_mk ?_ _)
    refine ((OuterPullback.continuous_incl ρ).subtype_mk _).comp
      (continuous_subtype_val.comp ((continuous_geomPreimageProj V).comp ?_))
    exact continuous_subtype_val.subtype_mk _
  let κ : (levelField V).fixingSubgroup →* (Ω F)ˣ := (zpowHom (ζ m) hζ).comp ψ
  have hκ : IsOpen (κ.ker : Set (levelField V).fixingSubgroup) := by
    refine Subgroup.isOpen_mono (H₁ := ψ.ker) (fun σ hσ ↦ ?_)
      ((isOpen_discrete ({1} : Set (Multiplicative (ZMod (p ^ m))))).preimage hψ)
    rw [MonoidHom.mem_ker] at hσ ⊢
    rw [MonoidHom.comp_apply, hσ, map_one]
  have hκm : ∀ σ, κ σ ^ (p ^ m) = 1 := fun σ ↦ Units.ext (by
    rw [Units.val_pow_eq_pow_val, MonoidHom.comp_apply, coe_zpowHom, ← pow_mul, mul_comm,
      pow_mul, hζ, one_pow, Units.val_one])
  obtain ⟨a, ha⟩ := Standard.KummerFixing.exists_kummerChar_eq (hm := hm) (hμ := hμ) κ hκ hκm
  refine ⟨a, fun α hα σ hσ ↦ ?_⟩
  have ha0 : ((a : levelField V) : Ω F) ≠ 0 := by simp
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact ha0 (by rw [← hα, zero_pow hm])
  have h := Standard.KummerFixing.coe_kummerChar_apply (hm := hm) (hμ := hμ) a
    ⟨σ, hfixV ▸ hσ⟩ hα
  rw [ha, MonoidHom.comp_apply, coe_zpowHom] at h
  rw [← div_mul_cancel₀ (σ α) hα0, ← h]
  rfl

/-- **Every unit of `L_{Δ_H}` with an unramified `p^m`-th root has a Shapiro–Kummer character**,
at any level `H` (draft §5, splitglobal.tex l.141–149 and l.174–178: "Here we use Shapiro on the
geometric group and Kummer theory on the curve"): for a primitive `p^m`-th root of unity `ζ_m`,
`2 ≤ genus K F`, and `a ∈ L_{Δ_H}ˣ` with a `p^m`-th root `α` fixed by the inertia kernel, there is
`v ∈ V(H, m)` such that `a` has the Kummer character `ζ_m^{Sh(v)}` on `Gal(Ω/L_{Δ_H})`
(`HasShapiroKummer`). This is the converse of `exists_hasShapiroKummer_levelField`.

Proof. The Kummer character `σ ↦ σα/α = ζ_m^{ψ(σ)}` of `Gal(Ω/L_{Δ_H}) = geomPreimage Δ_H`
(`fixingSubgroup_levelField`, `Standard.KummerFixing.kummerChar`) is continuous, as it is trivial
on the open stabilizer of `α`, and it kills inertia, which fixes `α`. So it factors through `Δ_H`
(`exists_comp_geomPreimageProj`). As `2 ≤ genus K F`, the centre of `Δ` is trivial
(`center_geomProP_eq_bot`), so `incl` is injective (`OuterPullback.incl_injective`) and
`Δ_H ≅ levelStab` (a continuous bijection from a compact group onto a Hausdorff one); hence
`ψ = Sh(v)` for some `v` (`levelShapiro`). -/
theorem exists_hasShapiroKummer_of_inertia_fixes [CharZero K] (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (ζ : ℕ → Ω F) {m : ℕ} (hζ : IsPrimitiveRoot (ζ m) (p ^ m))
    (a : (levelField (geomStab s H))ˣ) {α : Ω F}
    (hα : α ^ (p ^ m) = ((a : levelField (geomStab s H)) : Ω F))
    (hfix : ∀ τ ∈ inertiaKernel K F, τ α = α) :
    ∃ v : (levelEdgeCoeffs p s χ H m hρ hχ hH).V,
      HasShapiroKummer s χ hD hρ hχ H hH hHG ζ m v ((a : levelField (geomStab s H)) : Ω F) := by
  have := totallyDisconnectedSpace_geomKernel ρ hD
  have hm : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have : NeZero (p ^ m) := ⟨hm⟩
  let V := geomStab s H
  have hVc : IsClosed (V : Set (GeomProP K F p)) := isClosed_geomStab s hρ _ hH
  have hfixV : (levelField V).fixingSubgroup = geomPreimage K F p V :=
    fixingSubgroup_levelField V hVc
  have hμ : ∀ z : Ω F, z ^ (p ^ m) = 1 → z ∈ levelField V := fun z hz ↦
    constants_mem_levelField V ⟨z, (mem_algebraicClosure_iff' (F := K)).mpr
      ⟨Polynomial.X ^ (p ^ m) - Polynomial.C 1, Polynomial.monic_X_pow_sub_C _ hm, by simp [hz]⟩⟩
  -- the Kummer character `κ` of `a` on `Gal(Ω/L_{Δ_H})`
  let κ := Standard.KummerFixing.kummerChar (levelField V) hm hμ a
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow hm] at hα
    exact (show ((a : levelField V) : Ω F) ≠ 0 by simp) hα.symm
  -- its discrete logarithm `ψ₀` to the base `ζ_m`
  let Z := zpowHom (ζ m) hζ.pow_eq_one
  have hZ : Function.Injective Z := by
    refine (injective_iff_map_eq_one Z).mpr fun x hx ↦ ?_
    have h1 : ζ m ^ (Multiplicative.toAdd x).val = 1 := by
      rw [← coe_zpowHom (ζ m) hζ.pow_eq_one, hx, Units.val_one]
    rw [hζ.pow_eq_one_iff_dvd] at h1
    exact Multiplicative.toAdd.injective
      (((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt _))).trans
        toAdd_one.symm)
  have hκZ : ∀ σ, κ σ ∈ Z.range := by
    intro σ
    have h1 : (κ σ : Ω F) ^ (p ^ m) = 1 := by
      rw [← Units.val_pow_eq_pow_val, Standard.KummerFixing.kummerChar_pow_eq_one, Units.val_one]
    obtain ⟨i, hi, hζi⟩ := hζ.eq_pow_of_pow_eq_one h1
    refine ⟨Multiplicative.ofAdd (i : ZMod (p ^ m)), Units.ext ?_⟩
    rw [coe_zpowHom, toAdd_ofAdd, ZMod.val_natCast_of_lt hi, hζi]
  let ψ₀ : (levelField V).fixingSubgroup →* Multiplicative (ZMod (p ^ m)) :=
    (MonoidHom.ofInjective hZ).symm.toMonoidHom.comp (κ.codRestrict Z.range hκZ)
  have hψ₀ : ∀ σ, Z (ψ₀ σ) = κ σ := fun σ ↦
    MonoidHom.apply_ofInjective_symm hZ ⟨κ σ, hκZ σ⟩
  -- transported to `geomPreimage Δ_H`: continuous, and trivial on inertia
  let e₁ : geomPreimage K F p V ≃* (levelField V).fixingSubgroup :=
    (MulEquiv.subgroupCongr hfixV).symm
  let ψ : geomPreimage K F p V →* Multiplicative (ZMod (p ^ m)) := ψ₀.comp e₁.toMonoidHom
  have hψ : ∀ (σ : geomPreimage K F p V) {β : Ω F},
      β ^ (p ^ m) = ((a : levelField V) : Ω F) →
        (Z (ψ σ) : Ω F) = (σ : Gal(Ω F/F)) β / β := fun σ β hβ ↦ by
    change (Z (ψ₀ (e₁ σ)) : Ω F) = _
    rw [hψ₀]
    exact Standard.KummerFixing.coe_kummerChar_apply a (e₁ σ) hβ
  have hψker : ∀ σ : geomPreimage K F p V, (σ : Gal(Ω F/F)) α = α → ψ σ = 1 := fun σ h ↦
    hZ (Units.ext (by rw [hψ σ hα, h, div_self hα0, map_one, Units.val_one]))
  have hψc : Continuous ψ := by
    refine continuous_of_continuousAt_one ψ ?_
    rw [ContinuousAt, nhds_discrete (Multiplicative (ZMod (p ^ m))), Filter.tendsto_pure,
      map_one]
    have hU : IsOpen ((MulAction.stabilizer Gal(Ω F/F) α).comap (geomPreimage K F p V).subtype :
        Set (geomPreimage K F p V)) :=
      (stabilizer_isOpen_of_isIntegral α).preimage continuous_subtype_val
    exact Filter.eventually_of_mem (hU.mem_nhds (one_mem _)) fun σ hσ ↦ hψker σ hσ
  have hkill : ∀ (σ : Gal(Ω F/F)) (hσ : σ ∈ geomPreimage K F p V), σ ∈ inertiaSet K F →
      ψ ⟨σ, hσ⟩ = 1 := fun σ _ hI ↦ hψker _
    (hfix σ (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hI)))
  -- it factors through `Δ_H`
  obtain ⟨χ', hχ'c, hχ'⟩ := exists_comp_geomPreimageProj V
    (IsPGroup.of_card (n := m) (by simp)) hVc ψ hψc hkill
  -- `Δ_H ≅ levelStab`, as `Δ` is centre-free
  have hinj := OuterPullback.incl_injective ρ (center_geomProP_eq_bot hF hg p)
  let j : V →* levelStab s H := inclK.subgroupComap (levelStab s H)
  have hj : Function.Bijective j :=
    ⟨fun x y hxy ↦ Subtype.ext (MonoidHom.rangeRestrict_injective_iff.mpr hinj
      (congrArg Subtype.val hxy)),
      MonoidHom.subgroupComap_surjective _ _ (MonoidHom.rangeRestrict_surjective _)⟩
  have hjc : Continuous j :=
    (((OuterPullback.continuous_incl ρ).comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have : CompactSpace V := isCompact_iff_compactSpace.mp hVc.isCompact
  have : T2Space (geomKernel ρ) := IsTopologicalGroup.t2Space_iff_one_closed.mpr (by
    rw [← connectedComponent_eq_singleton]
    exact isClosed_connectedComponent)
  have hjq : Topology.IsQuotientMap j := .of_surjective_continuous hj.2 hjc
  let e := MulEquiv.ofBijective j hj
  let χ'' : levelStab s H →* Multiplicative (ZMod (p ^ m)) := χ'.comp e.symm.toMonoidHom
  have hχ''j : ∀ x, χ'' (j x) = χ' x := fun x ↦ by
    change χ' (e.symm (e x)) = χ' x
    rw [MulEquiv.symm_apply_apply]
  have hχ''c : Continuous χ'' := hjq.continuous_iff.mpr (by
    rw [show (χ'' ∘ j) = χ' from funext hχ''j]
    exact hχ'c)
  -- `v = Sh⁻¹(χ'')`
  refine ⟨(levelShapiro p s χ H m hρ hχ hH hHG).symm (Additive.ofMul ⟨χ'', hχ''c⟩),
    fun β hβ σ hσ ↦ ?_⟩
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow hm] at hβ
    exact (show ((a : levelField V) : Ω F) ≠ 0 by simp) hβ.symm
  have hval : stabValue s χ hD hρ hχ H hH hHG m
      ((levelShapiro p s χ H m hρ hχ hH hHG).symm (Additive.ofMul ⟨χ'', hχ''c⟩)) σ hσ =
        Multiplicative.toAdd (ψ ⟨σ, hσ⟩) := by
    unfold stabValue
    rw [AddEquiv.apply_symm_apply, toMul_ofMul]
    change Multiplicative.toAdd (χ'' (j (geomPreimageProj V ⟨σ, hσ⟩))) = _
    rw [hχ''j, ← MonoidHom.comp_apply, hχ']
  rw [hval, ← coe_zpowHom (ζ m) hζ.pow_eq_one, hψ ⟨σ, hσ⟩ hβ, div_mul_cancel₀ _ hβ0]

end Shapiro

section LevelCoverField

variable {K F : Type} [Field K] [Field F] [Algebra K F] (f : GK K F → Pi1 K F) (p n : ℕ)
  (U : Subgroup (GeomProP K F p))

/-- **`B_U = L_U ∩ K̄ · F_n` is generated over `K̄` by `L_U ∩ K̄ · F_n` as a field over `F`**:
the form `B = K̄ · E` in which the Kummer criteria of `Standard.KummerCharacters`
(`dvd_ord_of_inertia_fixes`, `inertia_fixes_of_dvd_ord`) apply to `B_U` (`levelCoverField`). -/
theorem levelCoverField_eq_adjoin :
    levelCoverField f p n U = IntermediateField.adjoin (Kbar K F)
      ((levelField U ⊓ coverGeomFieldF f p n : IntermediateField F (Ω F)) : Set (Ω F)) := by
  have h : ((levelField U ⊓ coverGeomFieldF f p n : IntermediateField F (Ω F)) : Set (Ω F)) =
      (levelCoverField f p n U : Set (Ω F)) :=
    Set.ext fun _ ↦ ⟨fun hx ↦ IntermediateField.mem_inf.mpr ⟨(IntermediateField.mem_inf.mp hx).1,
      (mem_coverGeomFieldF f p n).mp (IntermediateField.mem_inf.mp hx).2⟩, fun hx ↦
        IntermediateField.mem_inf.mpr ⟨(IntermediateField.mem_inf.mp hx).1,
          (mem_coverGeomFieldF f p n).mpr (IntermediateField.mem_inf.mp hx).2⟩⟩
  rw [h, IntermediateField.adjoin_self]

variable {f p n} in
/-- `B_U = L_U ∩ K̄ · F_n` is a curve function field over `K̄`
(`isFunctionField_levelCoverField`, over the algebraically closed `K̄`). -/
theorem isCurveFunctionField_levelCoverField [CharZero K]
    (hE : IsCurveFunctionField K (coverField f p n)) :
    IsCurveFunctionField (Kbar K F) (levelCoverField f p n U) :=
  haveI : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  PicardDivisible.isCurveFunctionField_of_isAlgClosed (isFunctionField_levelCoverField U hE)

end LevelCoverField

end SectionConjecture
