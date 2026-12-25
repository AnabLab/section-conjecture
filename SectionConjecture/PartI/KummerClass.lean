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
  Kummer character `ζ_m^{Sh(v)}` for some `v ∈ V(T/p^n, m)`: the level `T/p^n` of
  `exists_hasShapiroKummer_of_inertia_fixes`, as the inertia kernel fixes the `p^m`-th roots of
  `a` (`inertia_fixes_of_mem_divisibleUnits`). Converse of `exists_hasShapiroKummer`.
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
  exact Standard.KummerCharacters.inertia_fixes_of_dvd_ord (coverField f p n)
    coverGeomField_eq_adjoin (ConstantExtension.curve hE _) (fun τ hτ x hx ↦
      inertia_apply_coverField (Subgroup.le_topologicalClosure _
        (Subgroup.subset_normalClosure hτ)) hx) a hα
    ((Standard.mem_divisibleUnits_iff_forall_dvd_ord _).mp ha)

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

Proof. This is the level `T/p^n` of `exists_hasShapiroKummer_of_inertia_fixes`: `K̄ · F_n` is
`L_{Δ_n}` (`levelField_geomTateLevel`), and the inertia kernel fixes the `p^m`-th roots of `a`,
as `p^m` divides `div a` (`inertia_fixes_of_mem_divisibleUnits`). -/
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
  have hm : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have : NeZero (p ^ m) := ⟨hm⟩
  have hVeq : levelField (geomStab s (gammaLevel ρ (p ^ n))) = coverGeomFieldF f p n := by
    rw [geomStab_gammaLevel s n, levelField_geomTateLevel p hF f hcont hres n hab,
      coverGeomFieldF_eq]
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq ((a : coverGeomField f p n) : Ω F)
    (Nat.pos_of_ne_zero hm)
  exact exists_hasShapiroKummer_of_inertia_fixes s χ hD hρ hχ _ hq (inr_mem_gammaLevel n) hF hg
    ζ hζ (Units.map (coverLevelEquiv hVeq).toMonoidHom a) hα
    (inertia_fixes_of_mem_divisibleUnits hE a (fun R ↦ by
      rw [← hDa, AlgebraicGeometry.WeilDivisor.coeff_zsmul]
      exact dvd_mul_right _ _) hα)

end Shapiro

end SectionConjecture
