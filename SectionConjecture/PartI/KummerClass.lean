import SectionConjecture.PartI.KummerPartner

/-!
# Every point of `J_n[p^m](K̄)` is a global Kummer partner

Ingredients of `IsGlobalKummerPair.exists_class` (`KummerComparison.lean`; draft §5,
splitglobal.tex l.141–149: "Here we use Shapiro on the geometric group and Kummer theory on the
curve"). They are the converses of the ingredients of `IsGlobalKummerPair.exists_partner`
(`KummerPartner.lean`).

* `Standard.KummerCharacters.exists_unit_of_dvd_of_le`: if `m` divides the order of `b` at every
  place of a function field `B ⊇ F` over `K̄`, then `b` is a unit up to an `m`-th power of `B` at
  every place of `Ω` over a place of `F/K` (`exists_unit_of_dvd` is the case `B = K̄ · F`).
* `Standard.KummerCharacters.inertia_fixes_of_dvd_ord`: for an intermediate field `E` of `Ω/F`
  fixed by the inertia groups, the inertia kernel fixes the `m`-th roots of every `b ∈ K̄ · E`
  whose order is divisible by `m` at every place. Converse of `dvd_ord_of_inertia_fixes`.
* `inertia_fixes_of_mem_divisibleUnits`: the case `E = F_n`, i.e. `K̄ · F_n` (`coverGeomField`),
  which the inertia groups fix (`inertia_apply_coverField`). Converse of
  `mem_divisibleUnits_of_inertia_fixes`.
* `exists_hasShapiroKummer_of_zsmul_eq`: if `p^m D = div a` on `K̄ · F_n`, then `a` has the
  Kummer character `ζ_m^{Sh(v)}` for some `v ∈ V(T/p^n, m)`. Its Kummer character kills inertia,
  so it factors through `Δ_n` (`exists_comp_geomPreimageProj`); as `Δ` is centre-free,
  `Δ_n ≅ Δ_H` (`OuterPullback.incl_injective`), and `levelShapiro` gives `v`. Converse of
  `exists_hasShapiroKummer`.
-/

noncomputable section

namespace SectionConjecture

open Standard.GeometricTower
open scoped Semidirect

namespace Standard.KummerCharacters

variable {K F : Type} [Field K] [Field F] [Algebra K F] {m : ℕ}

/-- **Unit up to an `m`-th power** at a place of `Ω`, for a function field `B ⊇ F` over `K̄`: if
`m` divides the orders of `b ∈ B` at all places of `B`, then at every place `W` of `Ω` over a
place of `F/K`, `b / c^m` is a unit for some `c ∈ B`. `exists_unit_of_dvd` is the case
`B = K̄ · F`, with the same proof: `W ∩ B` is a place of `B`, and `c = π^k` for a uniformizer `π`
there and `m k = ord b`. -/
theorem exists_unit_of_dvd_of_le [CharZero K] {B : IntermediateField (Kbar K F) (Ω F)}
    (hFB : ∀ y : F, algebraMap F (Ω F) y ∈ B) (hB : IsCurveFunctionField (Kbar K F) B) {b : B}
    (hb0 : b ≠ 0) (hdvd : ∀ P : Place (Kbar K F) B, (m : ℤ) ∣ P.ord b)
    {W : ValuationSubring (Ω F)} {P₀ : Place K F} (hW : LiesOver K F W P₀) :
    ∃ c : B, c ≠ 0 ∧ W.valuation ((b : Ω F) / ((c : B) : Ω F) ^ m) = 1 := by
  have : CharZero (Kbar K F) :=
    charZero_of_injective_algebraMap (algebraMap K (Kbar K F)).injective
  let : WeilCurves.FunctionField.IsFunctionField (Kbar K F) B := hB.isFunctionField
  have hne : W.comap (algebraMap B (Ω F)) ≠ ⊤ := by
    obtain ⟨u, hu0, hu⟩ := P₀.exists_ord_one_ne_zero
    intro htop
    have h : (⟨_, hFB u⁻¹⟩ : B) ∈ W.comap (algebraMap B (Ω F)) := htop ▸ trivial
    rcases (hW u⁻¹).mp h with h' | h'
    · exact inv_ne_zero hu0 h'
    · rw [P₀.ord_inv hu0, hu] at h'
      omega
  let Q : WeilCurves.FunctionField.Place (Kbar K F) B :=
    ⟨W.comap (algebraMap B (Ω F)), hne, fun c ↦ coe_mem_of_liesOver hW c⟩
  have hQ (z : B) : z ∈ Q.1 ↔ (z : Ω F) ∈ W := Iff.rfl
  obtain ⟨k, hk⟩ : (m : ℤ) ∣ Q.ord b := by simpa using hdvd (Place.ofWC Q)
  obtain ⟨π, hπ⟩ := Q.exists_ord_eq_one
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [Q.ord_zero] at hπ
    exact zero_ne_one hπ
  have hc₀ : π ^ k ≠ 0 := zpow_ne_zero _ hπ0
  have hz0 : b / (π ^ k) ^ m ≠ 0 := div_ne_zero hb0 (pow_ne_zero _ hc₀)
  have hz : Q.ord (b / (π ^ k) ^ m) = 0 := by
    rw [Q.ord_div hb0 (pow_ne_zero _ hc₀), Q.ord_pow, Q.ord_zpow, hπ, hk]
    ring
  have hzW : ((b / (π ^ k) ^ m : B) : Ω F) ∈ W :=
    (hQ _).mp (Q.mem_iff_ord_nonneg.mpr (.inr hz.ge))
  have hzW' : (((b / (π ^ k) ^ m)⁻¹ : B) : Ω F) ∈ W :=
    (hQ _).mp (Q.mem_iff_ord_nonneg.mpr (.inr (by rw [Q.ord_inv, hz, neg_zero])))
  refine ⟨π ^ k, hc₀, ?_⟩
  have he : (b : Ω F) / ((π ^ k : B) : Ω F) ^ m = ((b / (π ^ k) ^ m : B) : Ω F) := by
    simp
  rw [he]
  have h1 := (W.valuation_le_one_iff _).mpr hzW
  have h2 := (W.valuation_le_one_iff _).mpr hzW'
  have hpos : 0 < W.valuation ((b / (π ^ k) ^ m : B) : Ω F) :=
    (Valuation.pos_iff _).mpr fun h ↦ hz0 (Subtype.ext h)
  rw [IntermediateField.coe_inv, map_inv₀, inv_le_one₀ hpos] at h2
  exact le_antisymm h1 h2

variable [NeZero m]

/-- **An inertia element fixes a root** `α` of `α^m` when it fixes `α^m` and some `c` with
`α^m / c^m` a unit at its place. `inertia_apply_root` is the case `α^m, c ∈ K₀`, with the same
proof: `τ(α/c) ≡ α/c` modulo the maximal ideal, so the root of unity `τα/α ∈ K̄` is `≡ 1`, and
`K̄` maps injectively to the residue field. -/
theorem inertia_apply_root_of_apply_eq {α c : Ω F} (hα0 : α ≠ 0) (hc0 : c ≠ 0)
    {W : ValuationSubring (Ω F)} {P : Place K F} (hW : LiesOver K F W P)
    (hu : W.valuation (α ^ m / c ^ m) = 1) (τ : ValuationSubring.decompositionSubgroup F W)
    (hτ : τ ∈ ValuationSubring.inertiaSubgroup F W) (hτα : τ.val (α ^ m) = α ^ m)
    (hτc : τ.val c = c) : τ.val α = α := by
  have hw0 : α / c ≠ 0 := div_ne_zero hα0 hc0
  have hv : W.valuation (α / c) = 1 := by
    apply (pow_eq_one_iff_of_nonneg (show 0 ≤ W.valuation (α / c) from zero_le)
      (NeZero.ne m)).mp
    rw [← map_pow, div_pow]
    exact hu
  have hw : α / c ∈ W := (W.valuation_le_one_iff _).mp hv.le
  have hsub : τ.val (α / c) - α / c ∈ W.nonunits :=
    (mem_inertiaSubgroup_iff_sub_mem_nonunits τ).mp hτ ⟨_, hw⟩
  have hratio : τ.val (α / c) / (α / c) = τ.val α / α := by
    rw [map_div₀, hτc]
    field_simp
  have hζ : τ.val α / α ∈ Kbar K F := mem_Kbar_of_pow_eq_one (by
    rw [div_pow, ← map_pow, hτα, div_self (pow_ne_zero _ hα0)])
  have hlt : τ.val α / α - 1 ∈ W.nonunits := by
    rw [← hratio, W.mem_nonunits_iff, div_sub_one hw0, map_div₀, hv, div_one]
    exact W.mem_nonunits_iff.mp hsub
  rcases W.mem_nonunits_iff_or.mp hlt with ht | ht
  · exact (div_eq_one_iff_eq hα0).mp (sub_eq_zero.mp ht)
  · exact False.elim (ht (coe_mem_of_liesOver hW ⟨_, inv_mem (sub_mem hζ (Kbar K F).one_mem)⟩))

variable [CharZero K]

/-- **Radicals of functions with divisible divisor are unramified**, over `K̄ · E` for an
intermediate field `E` of `Ω/F` fixed by the inertia groups: if `m` divides the order of
`b ∈ K̄ · E` at every place, then the inertia kernel fixes every `m`-th root `α` of `b`. This is
the converse of `dvd_ord_of_inertia_fixes`; `ker_toDelta_le_iff` proves both for `E = F`. At a
place `W` of `Ω` over a place of `F/K`, `b = u c^m` with `c ∈ K̄ · E` and `u` a unit at `W`
(`exists_unit_of_dvd_of_le`); an inertia element at `W` fixes `K̄` and `E`, hence `b` and `c`,
hence `α` (`inertia_apply_root_of_apply_eq`). -/
theorem inertia_fixes_of_dvd_ord (E : IntermediateField F (Ω F))
    {B : IntermediateField (Kbar K F) (Ω F)}
    (hBE : B = IntermediateField.adjoin (Kbar K F) (E : Set (Ω F)))
    (hB : IsCurveFunctionField (Kbar K F) B) (hE : ∀ τ ∈ inertiaSet K F, ∀ x ∈ E, τ x = x)
    (b : Bˣ) {α : Ω F} (hαm : α ^ m = ((b : B) : Ω F))
    (hdvd : ∀ P : Place (Kbar K F) B, (m : ℤ) ∣ P.ord (b : B)) :
    ∀ τ ∈ inertiaKernel K F, τ α = α := by
  have hb0 : ((b : B) : Ω F) ≠ 0 := by simp
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne m)] at hαm
    exact hb0 hαm.symm
  refine fixes_of_inertiaSet fun τ hτ ↦ ?_
  have hτE := hE τ hτ
  obtain ⟨W, P₀, hW, σ, hσ, rfl⟩ := hτ
  -- `σ` fixes `K̄` and `E`, hence `B = K̄ · E`
  have hres := res_eq_one_of_mem_inertiaSubgroup hW σ hσ
  let E' : IntermediateField (Kbar K F) (Ω F) :=
    ((σ : Gal(Ω F/F)).toRingHom.eqLocusField (RingHom.id _)).toIntermediateField fun c ↦ by
      change (σ : Gal(Ω F/F)) (c : Ω F) = c
      rw [← res_apply_coe, hres]
      rfl
  have hBE' : B ≤ E' := hBE ▸ IntermediateField.adjoin_le_iff.mpr fun x hx ↦ hτE x hx
  have hfix : ∀ x ∈ B, (σ : Gal(Ω F/F)) x = x := fun x hx ↦ hBE' hx
  obtain ⟨c, hc0, hu⟩ := exists_unit_of_dvd_of_le
    (fun y ↦ hBE ▸ IntermediateField.subset_adjoin _ _ (E.algebraMap_mem y)) hB b.ne_zero hdvd hW
  refine inertia_apply_root_of_apply_eq hα0 (fun h ↦ hc0 (Subtype.ext h)) hW (by rwa [hαm]) σ hσ
    ?_ (hfix _ c.2)
  rw [hαm]
  exact hfix _ (b : B).2

end Standard.KummerCharacters

section Cover

variable {K F : Type} [Field K] [Field F] [Algebra K F] {f : GK K F → Pi1 K F} {p n : ℕ}

/-- **The inertia groups fix `F_n`**: they lie in the inertia kernel, which maps to `1` in
`π₁(X)`, hence into `coverSubgroup f p n`, whose preimage fixes `F_n = coverField f p n`. So the
covers `C_n → X` are unramified. -/
theorem inertia_apply_coverField {τ : Gal(Ω F/F)} (hτ : τ ∈ inertiaKernel K F) {x : Ω F}
    (hx : x ∈ coverField f p n) : τ x = x :=
  (IntermediateField.mem_fixedField_iff _ _).mp hx τ (by
    have h1 : QuotientGroup.mk' (inertiaKernel K F) τ = 1 := (QuotientGroup.eq_one_iff τ).mpr hτ
    rw [Subgroup.mem_comap, h1]
    exact (coverSubgroup f p n).one_mem)

variable [CharZero K]

/-- **Radicals of functions of `K̄ · F_n` with divisible divisor are unramified** (draft §5,
splitglobal.tex l.141–149): if `div a ∈ m · Div(K̄ · F_n)` (`Standard.divisibleUnits`), then the
inertia kernel fixes every `m`-th root of `a`. This is the converse of
`mem_divisibleUnits_of_inertia_fixes`, and the case `E = F_n` of
`Standard.KummerCharacters.inertia_fixes_of_dvd_ord`, as the inertia groups fix `F_n`
(`inertia_apply_coverField`). -/
theorem inertia_fixes_of_mem_divisibleUnits (hE : IsCurveFunctionField K (coverField f p n))
    {m : ℕ} [NeZero m] (a : (coverGeomField f p n)ˣ)
    (ha : a ∈ Standard.divisibleUnits (isFunctionField_coverGeomField hE) m) {α : Ω F}
    (hα : α ^ m = ((a : coverGeomField f p n) : Ω F)) :
    ∀ τ ∈ inertiaKernel K F, τ α = α := by
  have := isFractionRing_coverGeomField hE
  have : CharZero (Kbar K F) :=
    charZero_of_injective_algebraMap (algebraMap K (Kbar K F)).injective
  refine Standard.KummerCharacters.inertia_fixes_of_dvd_ord (coverField f p n)
    coverGeomField_eq_adjoin (ConstantExtension.curve hE _) (fun τ hτ x hx ↦
      inertia_apply_coverField (Subgroup.le_topologicalClosure _
        (Subgroup.subset_normalClosure hτ)) hx) a hα fun P ↦ ?_
  let t : coverGeomField f p n ≃ₐ[Kbar K F] coverGeomField f p n := AlgEquiv.refl
  have h := Standard.mem_divisibleUnits.mp ha (Place.tauCetiEquiv t P)
  rw [TauCeti.Divisor.coeff_principal] at h
  rw [← Place.ord_tauCetiEquiv t P (a : coverGeomField f p n)]
  exact h

end Cover

section Shapiro

open TauCeti

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)

/-- **Every function with `p^m`-divisible divisor has a Shapiro–Kummer character** (draft §5,
splitglobal.tex l.141–149: "Here we use Shapiro on the geometric group and Kummer theory on the
curve. The geometric subgroup fixing the distinguished origin is the pro-`p` group of `C_n`, by
the same cofinality of normal covers"): for a primitive `p^m`-th root of unity `ζ_m`, `a` with
`p^m D = div a` on `K̄ · F_n`, and `2 ≤ genus K F`, there is `v ∈ V(T/p^n, m)` such that `a` has
the Kummer character `ζ_m^{Sh(v)}` on `Gal(Ω/K̄ · F_n)` (`HasShapiroKummer`). This is the
converse of `exists_hasShapiroKummer`.

Proof. The Kummer character `σ ↦ σα/α = ζ_m^{ψ(σ)}` of `Gal(Ω/K̄ · F_n) = Gal(Ω/L_{Δ_n})`
(`levelField_geomTateLevel`, `fixingSubgroup_levelField`, `Standard.KummerFixing.kummerChar`) is
continuous, as it is trivial on the open stabilizer of `α`, and it kills inertia, which fixes `α`
(`inertia_fixes_of_mem_divisibleUnits`). So it factors through `Δ_n`
(`exists_comp_geomPreimageProj`). As `2 ≤ genus K F`, the centre of `Δ` is trivial
(`center_geomProP_eq_bot`), so `incl` is injective (`OuterPullback.incl_injective`) and
`Δ_n ≅ Δ_H = levelStab` (a continuous bijection from a compact group onto a Hausdorff one); hence
`ψ = Sh(v)` for some `v` (`levelShapiro`). -/
theorem exists_hasShapiroKummer_of_zsmul_eq (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g) {n : ℕ}
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (hE : IsCurveFunctionField K (coverField f p n))
    (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p)) (hρ : Continuous ρ)
    (hχ : Continuous χ) [Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]
    (hq : IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (ζ : ℕ → Ω F) {m : ℕ}
    (hζ : IsPrimitiveRoot (ζ m) (p ^ m)) (a : (coverGeomField f p n)ˣ)
    (D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n))
    (hDa : ((p ^ m : ℕ) : ℤ) • D =
      TauCeti.Divisor.principal (isFunctionField_coverGeomField hE) a) :
    ∃ v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq).V,
      HasShapiroKummer s χ hD hρ hχ _ hq (inr_mem_gammaLevel n) ζ m v
        ((a : coverGeomField f p n) : Ω F) := by
  have := totallyDisconnectedSpace_geomKernel ρ hD
  have hm : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have : NeZero (p ^ m) := ⟨hm⟩
  set H := gammaLevel ρ (p ^ n)
  set V := geomStab s H with hVdef
  have hVc : IsClosed (V : Set (GeomProP K F p)) := isClosed_geomStab s hρ _ hq
  have hVeq : levelField V = coverGeomFieldF f p n := by
    rw [hVdef, geomStab_gammaLevel s n, levelField_geomTateLevel p hF f hcont hres n hab,
      coverGeomFieldF_eq]
  have hfixV : (levelField V).fixingSubgroup = geomPreimage K F p V :=
    fixingSubgroup_levelField V hVc
  have hμ : ∀ z : Ω F, z ^ (p ^ m) = 1 → z ∈ levelField V := fun z hz ↦
    constants_mem_levelField V ⟨z, (mem_algebraicClosure_iff' (F := K)).mpr
      ⟨Polynomial.X ^ (p ^ m) - Polynomial.C 1, Polynomial.monic_X_pow_sub_C _ hm, by simp [hz]⟩⟩
  -- the Kummer character `κ` of `a` on `Gal(Ω/L_{Δ_n})`, and a root `α`
  let a' : (levelField V)ˣ := Units.map (coverLevelEquiv hVeq).toMonoidHom a
  let κ := Standard.KummerFixing.kummerChar (levelField V) hm hμ a'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq ((a : coverGeomField f p n) : Ω F)
    (Nat.pos_of_ne_zero hm)
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow hm] at hα
    exact (show ((a : coverGeomField f p n) : Ω F) ≠ 0 by simp) hα.symm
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
  -- transported to `geomPreimage Δ_n`: continuous, and trivial on inertia
  let e₁ : geomPreimage K F p V ≃* (levelField V).fixingSubgroup :=
    (MulEquiv.subgroupCongr hfixV).symm
  let ψ : geomPreimage K F p V →* Multiplicative (ZMod (p ^ m)) := ψ₀.comp e₁.toMonoidHom
  have hψ : ∀ (σ : geomPreimage K F p V) {β : Ω F},
      β ^ (p ^ m) = ((a : coverGeomField f p n) : Ω F) →
        (Z (ψ σ) : Ω F) = (σ : Gal(Ω F/F)) β / β := fun σ β hβ ↦ by
    change (Z (ψ₀ (e₁ σ)) : Ω F) = _
    rw [hψ₀]
    exact Standard.KummerFixing.coe_kummerChar_apply a' (e₁ σ) hβ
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
      ψ ⟨σ, hσ⟩ = 1 := fun σ hσ hI ↦ hψker _
    (inertia_fixes_of_mem_divisibleUnits hE a (fun R ↦ by
      rw [← hDa, AlgebraicGeometry.WeilDivisor.coeff_zsmul]
      exact dvd_mul_right _ _) hα σ
      (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hI)))
  -- it factors through `Δ_n`
  obtain ⟨χ', hχ'c, hχ'⟩ := exists_comp_geomPreimageProj V
    (IsPGroup.of_card (n := m) (by simp)) hVc ψ hψc hkill
  -- `Δ_n ≅ Δ_H`, as `Δ` is centre-free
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
  refine ⟨(levelShapiro p s χ H m hρ hχ hq (inr_mem_gammaLevel n)).symm
    (Additive.ofMul ⟨χ'', hχ''c⟩), fun β hβ σ hσ ↦ ?_⟩
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow hm] at hβ
    exact (show ((a : coverGeomField f p n) : Ω F) ≠ 0 by simp) hβ.symm
  have hval : stabValue s χ hD hρ hχ H hq (inr_mem_gammaLevel n) m
      ((levelShapiro p s χ H m hρ hχ hq (inr_mem_gammaLevel n)).symm
        (Additive.ofMul ⟨χ'', hχ''c⟩)) σ hσ = Multiplicative.toAdd (ψ ⟨σ, hσ⟩) := by
    unfold stabValue
    rw [AddEquiv.apply_symm_apply, toMul_ofMul]
    change Multiplicative.toAdd (χ'' (j (geomPreimageProj V ⟨σ, hσ⟩))) = _
    rw [hχ''j, ← MonoidHom.comp_apply, hχ']
  rw [hval, ← coe_zpowHom (ζ m) hζ.pow_eq_one, hψ ⟨σ, hσ⟩ hβ, div_mul_cancel₀ _ hβ0]

end Shapiro

end SectionConjecture
