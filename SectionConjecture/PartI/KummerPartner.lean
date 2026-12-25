import SectionConjecture.PartI.KummerLevel
import SectionConjecture.PartI.KummerPairsPush
import SectionConjecture.Standard.KummerDivisors

/-!
# Global Kummer partners

Ingredients of `IsGlobalKummerPair.exists_partner` (draft §5, splitglobal.tex l.141–150: every
class of `V(T/p^n, m)` has a Kummer partner in `J_n[p^m](K̄)`, by "Shapiro on the geometric group
followed by Kummer theory").

* `Standard.KummerCharacters.dvd_ord_of_inertia_fixes`: if the inertia kernel fixes an `m`-th
  root of `b ∈ K̄ · E`, then `m` divides the order of `b` at every place of `K̄ · E`, for every
  intermediate field `E` of `Ω/F`. `KummerCharacters.dvd_of_inertia_fixes` is the case `E = F`.
* `mem_divisibleUnits_of_inertia_fixes`: the same for `K̄ · F_n` (`coverGeomField`), in the form
  `div a ∈ m · Div(K̄ · F_n)` (`Standard.divisibleUnits`).
* `abelSum_coverAbel_principal`: Abel's theorem on `C_{n,K̄}` for the values `coverAbel`
  (`JacobianData.abel_jacobi`).
* `stabValue_eq_zero_of_mem_towerKernel`, `HasShapiroKummer.apply_eq_of_mem_inertiaKernel`: the
  Shapiro character `Sh(v)` vanishes on `towerKernel`, so the inertia kernel fixes the roots of a
  function with the Kummer character `ζ_m^{Sh(v)}`.
* `exists_hasShapiroKummer`: Hilbert 90. The character `ζ_m^{Sh(v)}` of `Gal(Ω/K̄ · F_n)` is the
  Kummer character of some `a ∈ (K̄ · F_n)ˣ`: the level `T/p^n` of
  `exists_hasShapiroKummer_levelField`.
-/

noncomputable section

namespace SectionConjecture

open Standard.GeometricTower
open scoped Semidirect

namespace Standard.KummerCharacters

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] {m : ℕ} [NeZero m]

local notation "K₀" => IntermediateField.adjoin F (Kbar K F : Set (Ω F))

/-- **Unramified radicals have divisible divisor**, over `K̄ · E` for any intermediate field `E`
of `Ω/F`: if the inertia kernel fixes an `m`-th root `α` of `b ∈ K̄ · E`, then `m` divides the
order of `b` at every place of `K̄ · E`. `dvd_of_inertia_fixes` is the case `E = F`, with the same
proof: the inertia elements fix `K₀(α)`, so every valuation of `α` over a place of `F` is a
value of `K₀` (`Phase2.horizontal_index_of_inertia_pow_fixes`), and
`dvd_ord_of_ambient_geometric_value` turns this into divisibility at the places of `K̄ · E`. -/
theorem dvd_ord_of_inertia_fixes (hF : IsCurveFunctionField K F) (E : IntermediateField F (Ω F))
    {B : IntermediateField (Kbar K F) (Ω F)}
    (hBE : B = IntermediateField.adjoin (Kbar K F) (E : Set (Ω F)))
    (hB : IsCurveFunctionField (Kbar K F) B) (b : Bˣ) {α : Ω F}
    (hαm : α ^ m = ((b : B) : Ω F)) (hfix : ∀ τ ∈ inertiaKernel K F, τ α = α) :
    ∀ P : Place (Kbar K F) B, (m : ℤ) ∣ P.ord (b : B) := by
  subst hBE
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have : Algebra.IsAlgebraic K₀ (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) K₀
  let D : IntermediateField K₀ (Ω F) := IntermediateField.adjoin K₀ {α}
  have : FiniteDimensional K₀ D :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic α).isIntegral
  have hD : ∀ σ ∈ inertiaSet K F, ∀ x ∈ D, (σ ^ 1) x = x := by
    intro σ hσ x hx
    have hσK : σ ∈ inertiaKernel K F :=
      Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hσ)
    have hr : res K F σ = 1 := MonoidHom.mem_ker.mp (inertiaKernel_le_ker_res hσK)
    let E' : IntermediateField K₀ (Ω F) :=
      (σ.toRingHom.eqLocusField (RingHom.id _)).toIntermediateField
        fun a ↦ Phase2.apply_eq_of_mem_geometricBase hr a.property
    have hle : D ≤ E' := IntermediateField.adjoin_simple_le_iff.mpr (hfix σ hσK)
    rw [pow_one]
    exact hle hx
  refine dvd_ord_of_ambient_geometric_value hF E hm hB b fun P₀ W hW ↦ ?_
  obtain ⟨a, ha⟩ := Phase2.horizontal_index_of_inertia_pow_fixes hF hD P₀ W hW α
    (IntermediateField.mem_adjoin_simple_self K₀ α)
  refine ⟨a, le_sup_right (a := E) a.2, ?_⟩
  rw [pow_one] at ha
  change W.valuation ((b : IntermediateField.adjoin (Kbar K F) (E : Set (Ω F))) : Ω F) = _
  rw [← hαm, map_pow, ha]

end Standard.KummerCharacters

section Cover

variable {K F : Type} [Field K] [Field F] [Algebra K F] {f : GK K F → Pi1 K F} {p n : ℕ}

/-- `K̄ · F_n` is generated over the constants `K̄` by `F_n`. -/
theorem coverGeomField_eq_adjoin :
    coverGeomField f p n = IntermediateField.adjoin (Kbar K F) (coverField f p n : Set (Ω F)) := by
  change IntermediateField.adjoin (Kbar K F) (Set.range (coverEmb f p n)) = _
  congr 1
  ext x
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

variable [CharZero K]

/-- **Unramified radicals of `K̄ · F_n` have divisible divisor** (draft §5, splitglobal.tex
l.141–150): if the inertia kernel fixes an `m`-th root of `a ∈ (K̄ · F_n)ˣ`, then `m` divides the
order of `a` at every place of `K̄ · F_n`, i.e. `div a ∈ m · Div(K̄ · F_n)`
(`Standard.KummerCharacters.dvd_ord_of_inertia_fixes` for `E = F_n`). -/
theorem mem_divisibleUnits_of_inertia_fixes (hF : IsCurveFunctionField K F)
    (hE : IsCurveFunctionField K (coverField f p n)) {m : ℕ} [NeZero m]
    (a : (coverGeomField f p n)ˣ) {α : Ω F} (hα : α ^ m = ((a : coverGeomField f p n) : Ω F))
    (hfix : ∀ τ ∈ inertiaKernel K F, τ α = α) :
    a ∈ Standard.divisibleUnits (isFunctionField_coverGeomField hE) m := by
  have := isFractionRing_coverGeomField hE
  have : CharZero (Kbar K F) :=
    charZero_of_injective_algebraMap (algebraMap K (Kbar K F)).injective
  exact (Standard.mem_divisibleUnits_iff_forall_dvd_ord _).mpr
    (Standard.KummerCharacters.dvd_ord_of_inertia_fixes hF (coverField f p n)
      coverGeomField_eq_adjoin (ConstantExtension.curve hE _) a hα hfix)

end Cover

section Abel

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] {f : GK K F → Pi1 K F}
  {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p) (ι : Kbar K F ≃ₐ[K] AlgebraicClosure K)
  (hE : ∀ n, IsCurveFunctionField K (coverField f p n))

/-- **Abel's theorem on `C_{n,K̄}`**: the Abel–Jacobi sum `Σ D` (`coverAbel`) of a principal
divisor `D = div a` of `K̄ · F_n` vanishes in `J_n(K̄)` (`JacobianData.abel_jacobi`). -/
theorem abelSum_coverAbel_principal (n : ℕ) (a : (coverGeomField f p n)ˣ) :
    AbelKummer.abelSum (coverAbel 𝒞 ι hE n)
      (TauCeti.Divisor.principal (isFunctionField_coverGeomField (hE n)) a) = 0 := by
  have := isFractionRing_coverGeomField (hE n)
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  exact ((𝒞.𝒥 n).toJacobianData.abel_jacobi (𝒞.ηC n) (𝒞.flat_ηC n) (𝒞.mono_ηC n)
    (isFunctionField_coverGeomField (hE n))
    (SmoothProjCurve.extendPoint ι.symm.toAlgHom (𝒞.c₀ n))).1 a

end Abel

section Shapiro

open TauCeti

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] {p : ℕ} [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p)) (hρ : Continuous ρ) (hχ : Continuous χ)
  (H : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ H)] (hH : IsOpen (H : Set (Gamma ρ)))
  (hHG : ∀ g : tateImage ρ, SemidirectProduct.inr g ∈ H)

/-- **`Sh(v)` vanishes on `towerKernel`**: an element of `Gal(Ω/L_{Δ_H})` that fixes the
geometric pro-`p` tower has trivial image `σ̄ = 1` in `Δ_H`. -/
theorem stabValue_eq_zero_of_mem_towerKernel (m : ℕ)
    (v : (levelEdgeCoeffs p s χ H m hρ hχ hH).V) {σ : Gal(Ω F/F)}
    (hσ : σ ∈ geomPreimage K F p (geomStab s H)) (hσT : σ ∈ towerKernel K F p) :
    stabValue s χ hD hρ hχ H hH hHG m v σ hσ = 0 := by
  have h1 : project K F p ⟨σ, geomPreimage_le_ker_res _ hσ⟩ = 1 :=
    (mem_towerKernel K F p _).mp hσT
  have h2 : (⟨inclK (project K F p ⟨σ, geomPreimage_le_ker_res _ hσ⟩),
      project_mem_of_mem_geomPreimage _ hσ⟩ : levelStab s H) = 1 :=
    Subtype.ext ((congrArg inclK h1).trans (map_one _))
  simp only [stabValue, h2, map_one, toAdd_one]

/-- **The inertia kernel fixes the roots** of a function with the Kummer character
`ζ_m^{Sh(v)}` on `Gal(Ω/L_{Δ_H})` (`HasShapiroKummer`): it lies in `towerKernel`
(`inertia_le_towerKernel`), where `Sh(v)` vanishes. -/
theorem HasShapiroKummer.apply_eq_of_mem_inertiaKernel (ζ : ℕ → Ω F) (m : ℕ)
    (v : (levelEdgeCoeffs p s χ H m hρ hχ hH).V) {a : Ω F}
    (ha : HasShapiroKummer s χ hD hρ hχ H hH hHG ζ m v a) {α : Ω F} (hα : α ^ (p ^ m) = a)
    {τ : Gal(Ω F/F)} (hτ : τ ∈ inertiaKernel K F) : τ α = α := by
  have hτV := inertiaKernel_le_geomPreimage (geomStab s H) hτ
  rw [ha α hα τ hτV, stabValue_eq_zero_of_mem_towerKernel s χ hD hρ hχ H hH hHG m v hτV
    (inertia_le_towerKernel p hτ), ZMod.val_zero, pow_zero, one_mul]

end Shapiro

section Hilbert90

open TauCeti

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)

/-- **Hilbert 90 for the Shapiro characters** (draft §5, splitglobal.tex l.141–150). For
`v ∈ V(T/p^n, m)` and `ζ_m^{p^m} = 1`, there is `a ∈ (K̄ · F_n)ˣ` with the Kummer character
`ζ_m^{Sh(v)}` on `Gal(Ω/K̄ · F_n)` (`HasShapiroKummer`). This is the level `T/p^n` of
`exists_hasShapiroKummer_levelField`: the stabilizer of the level is `Δ_n`
(`geomStab_gammaLevel`), whose fixed field `L_{Δ_n}` is `K̄ · F_n` (`levelField_geomTateLevel`,
`coverGeomFieldF_eq`). -/
theorem exists_hasShapiroKummer (hF : IsCurveFunctionField K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g) {n : ℕ}
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p)) (hρ : Continuous ρ)
    (hχ : Continuous χ) [Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]
    (hq : IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (ζ : ℕ → Ω F) {m : ℕ}
    (hζ : ζ m ^ p ^ m = 1) (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq).V) :
    ∃ a : (coverGeomField f p n)ˣ, HasShapiroKummer s χ hD hρ hχ _ hq (inr_mem_gammaLevel n)
      ζ m v ((a : coverGeomField f p n) : Ω F) := by
  have hVeq : levelField (geomStab s (gammaLevel ρ (p ^ n))) = coverGeomFieldF f p n := by
    rw [geomStab_gammaLevel s n, levelField_geomTateLevel p hF f hcont hres n hab,
      coverGeomFieldF_eq]
  obtain ⟨a, ha⟩ := exists_hasShapiroKummer_levelField s χ hD hρ hχ _ hq (inr_mem_gammaLevel n) ζ
    hζ v
  exact ⟨Units.map (coverLevelEquiv hVeq).symm.toMonoidHom a, ha⟩

end Hilbert90

end SectionConjecture
