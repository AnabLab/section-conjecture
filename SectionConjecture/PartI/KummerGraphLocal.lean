import SectionConjecture.PartI.MetroComparison
import SectionConjecture.PartI.RetainedComparison
import SectionConjecture.PartI.MetroComparisonLocal
import SectionConjecture.Foundations.AbelJacobiBaseChange
import SectionConjecture.Foundations.AbVarBaseChange
import SectionConjecture.Foundations.HochschildSerreRestriction
import SectionConjecture.PartI.KummerClass
import SectionConjecture.PartI.KummerGraphGeom
import SectionConjecture.PartI.KummerPairs
import SectionConjecture.PartI.KummerPairsPush

/-!
# The local Kummer pairs are a graph

Draft §5, splitglobal.tex l.174–183; splitlocal.tex l.21–74. This file splits
`exists_localKummerGraph` into Kummer theory on the function field `B_H` of `C_{n,K̄}/A`
(`levelCoverField`) and the geometry of `Z_n`.

* `exists_eq_pow_of_forall_fixed`: a function of `B_H` whose `N`-th roots are fixed by
  `Gal(Ω/B_H)` is an `N`-th power in `B_H`.
* `eq_of_forall_stabValue_eq`: `u ∈ V(H, m)` is determined by its Shapiro values (`levelShapiro` is
  an isomorphism).
* `exists_localKummerWitness`: every `u` has a witness `(a, D)` (Hilbert 90 at the level `H`,
  `exists_hasShapiroKummer_levelField`).
* `exists_hasShapiroKummer_of_dvd`: every `a ∈ B_Hˣ` with `div a ∈ p^m Div` has the Kummer
  character of some `u` (`exists_hasShapiroKummer_of_inertia_fixes`).
* `exists_equiv_isLocalKummerPair`: if `g : J_n(K̄) → M` turns the divisors `D` of `K̄ · F_n` into
  `Pic⁰(B_H) → M` along the norm `N`, injectively and bijectively on `p^m`-torsion, then the local
  Kummer pairs along `g` are the graph of a bijection `V(H, m) ≃ M[p^m]`.
* `localKummerMap_map`: the map `g : J_n(K̄) → J'_n(k̄)` of `exists_localKummerGraph` is
  `G_k`-equivariant.
* `exists_localKummerGraph_geom`: for the right `θ` and `φ_n`, `g` has these properties, and the
  local Kummer pairs along it are stable under `Π_v` and under `N_W ↦ |W| − smallE`, from the
  lemmas of `KummerGraphGeom.lean`.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory AlgebraicGeometry SAV TauCeti TauCeti.ContCohomology SplitLocal LocalCover
  Standard.GeometricTower
open scoped Semidirect

local notation "k̄" => AlgebraicClosure

section Fixed

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] {n : ℕ} {U : Subgroup (GeomProP K F p)}

/-- **A function with trivial Kummer character is a power**: for `U ⊇ Δ_n`, if every `N`-th root
of `a ∈ B_Uˣ` is fixed by `Gal(Ω/B_U) = geomPreimage U`, then `a = c^N` with `c ∈ B_Uˣ`, since the
roots lie in the fixed field `L_U ⊆ K̄ · F_n` (`levelField_le_coverGeomFieldF`). -/
theorem exists_eq_pow_of_forall_fixed (hF : IsCurveFunctionField K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (hU : geomTateLevel K F p n ≤ U) {N : ℕ} (hN : 0 < N) (a : (levelCoverField f p n U)ˣ)
    (h : ∀ β : Ω F, β ^ N = ((a : levelCoverField f p n U) : Ω F) →
      ∀ σ ∈ geomPreimage K F p U, σ β = β) :
    ∃ c : (levelCoverField f p n U)ˣ, a = c ^ N := by
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq ((a : levelCoverField f p n U) : Ω F) hN
  have hβL : β ∈ levelField U := (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ ↦ h β hβ σ
    hσ
  have hβB : β ∈ levelCoverField f p n U :=
    IntermediateField.mem_inf.mpr ⟨hβL,
      (mem_coverGeomFieldF f p n).mp (levelField_le_coverGeomFieldF hF hcont hres hab hU hβL)⟩
  have ha : ((a : levelCoverField f p n U) : Ω F) ≠ 0 := by simp
  have hβ0 : (⟨β, hβB⟩ : levelCoverField f p n U) ≠ 0 := fun h0 ↦
    ha (by rw [← hβ, show β = 0 from congrArg Subtype.val h0, zero_pow hN.ne'])
  refine ⟨Units.mk0 _ hβ0, Units.ext (Subtype.ext ?_)⟩
  simp [hβ]

end Fixed

section Shapiro

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] {p : ℕ} [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p)) (hρ : Continuous ρ) (hχ : Continuous χ)
  (H : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ H)] (hH : IsOpen (H : Set (Gamma ρ)))
  (hHG : ∀ g : tateImage ρ, SemidirectProduct.inr g ∈ H)

/-- **A class is determined by its Shapiro values** (`levelShapiro` is an isomorphism): every
element of `Δ_H` is the image `σ̄` of some `σ ∈ Gal(Ω/L_{Δ_H})`. -/
theorem eq_of_forall_stabValue_eq {m : ℕ} {v v' : (levelEdgeCoeffs p s χ H m hρ hχ hH).V}
    (h : ∀ (σ : Gal(Ω F/F)) (hσ : σ ∈ geomPreimage K F p (geomStab s H)),
      stabValue s χ hD hρ hχ H hH hHG m v σ hσ = stabValue s χ hD hρ hχ H hH hHG m v' σ hσ) :
    v = v' := by
  have := totallyDisconnectedSpace_geomKernel ρ hD
  apply (levelShapiro p s χ H m hρ hχ hH hHG).injective
  apply Additive.toMul.injective
  ext ⟨⟨_, d, rfl⟩, hδ⟩
  obtain ⟨g, hg⟩ := project_surjective K F p d
  have hσ : g.1 ∈ geomPreimage K F p (geomStab s H) :=
    (mem_geomPreimage _).mpr ⟨g.2, by rw [hg]; exact hδ⟩
  have hpd : project K F p ⟨g.1, geomPreimage_le_ker_res _ hσ⟩ = d := hg
  have hx : (⟨inclK (project K F p ⟨g.1, geomPreimage_le_ker_res _ hσ⟩),
      project_mem_of_mem_geomPreimage _ hσ⟩ : levelStab s H) = ⟨⟨_, d, rfl⟩, hδ⟩ :=
    Subtype.ext (Subtype.ext (congrArg (OuterPullback.incl ρ) hpd))
  have := h g.1 hσ
  unfold stabValue at this
  rw [hx] at this
  exact Multiplicative.toAdd.injective this

end Shapiro

section Pairs

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p)) (hρ : Continuous ρ) (hχ : Continuous χ)
  (ι : Kbar K F ≃ₐ[K] AlgebraicClosure K) (hE : ∀ n, IsCurveFunctionField K (coverField f p n))
  {k : Type} [Field k] (ιG : Field.absoluteGaloisGroup k →* G) (hιc : Continuous ιG)
  {L : Subgroup (TopologicalAbelianization (GeomProP K F p))} (hL : IsImageStable (ρ.comp ιG) L)
  (b : ℕ) (ζ : ℕ → Ω F) (n : ℕ)
  [Finite (Gamma (ρ.comp ιG) ⧸ localLevel (ρ.comp ιG) p hL b n)]
  (hH : IsOpen (localLevel (ρ.comp ιG) p hL b n : Set (Gamma (ρ.comp ιG))))

-- The statement keeps the section's `[IsTopologicalGroup G]`, although the proof does not use it.
set_option linter.unusedSectionVars false in
/-- **Every class has a local Kummer witness** (draft §5, splitglobal.tex l.174–178), the local
form of `IsGlobalKummerPair.exists_partner`: for a primitive `p^m`-th root of unity `ζ_m` and
`u ∈ V(T_{b,n}, m)` there are `a ∈ B_Hˣ` with the Kummer character `ζ_m^{Sh(u)}` on `Gal(Ω/B_H)`
and a divisor `D` of `K̄ · F_n` with `p^m N(D) = div a` for the norm `N` to `B_H`
(`divisorRestrict`).

Proof sketch. `B_H = L_{Δ_H}` (`levelField_le_coverGeomFieldF`), so `Gal(Ω/B_H) = geomPreimage Δ_H`
(`fixingSubgroup_levelField`). The character `σ ↦ ζ_m^{Sh(u)(σ̄)}` is continuous, so by Hilbert
90 (`Standard.KummerFixing.exists_kummerChar_eq`) it is the Kummer character of some
`a ∈ B_Hˣ`. It is trivial on `towerKernel`, which contains the inertia groups, so `p^m` divides
the order of `a` at every place of `B_H` (J. S. Milne, *Étale cohomology*, Princeton, 1980,
III.4.11). Every place of `B_H` lies under a place of `K̄ · F_n`
(`TauCeti.Place.restrict_surjective_of_finiteDimensional`), so `div a / p^m = N(D)` for some
`D`. The case `H = gammaLevel ρ (p^n)`, where `B_H = K̄ · F_n`, is
`IsGlobalKummerPair.exists_partner`.

Proof: from `exists_hasShapiroKummer_levelField`,
`Standard.KummerCharacters.dvd_ord_of_inertia_fixes` and
`TauCeti.Place.restrict_surjective_of_finiteDimensional`. -/
theorem exists_localKummerWitness (hF : IsCurveFunctionField K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n) {m : ℕ}
    (hζ : IsPrimitiveRoot (ζ m) (p ^ m))
    (u : (levelEdgeCoeffs p (s.comap ιG hιc) (χ.comp ιG) (localLevel (ρ.comp ιG) p hL b n) m
      (hρ.comp hιc) (hχ.comp hιc) hH).V) :
    ∃ (a : (levelCoverField f p n
        (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)))ˣ)
      (D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n)),
      ((p ^ m : ℕ) : ℤ) • divisorRestrict f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG)
        p hL b n)) D =
        TauCeti.Divisor.principal (isFunctionField_levelCoverField (geomStab (s.comap ιG hιc)
          (localLevel (ρ.comp ιG) p hL b n)) (hE n)) a ∧
      HasShapiroKummer (s.comap ιG hιc) (χ.comp ιG) hD (hρ.comp hιc) (hχ.comp hιc) _ hH
        (fun t ↦ gammaLevel_le_localLevel hL b n (inr_mem_gammaLevel n t)) ζ m u (a.1 : Ω F) := by
  have hm : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have : NeZero (p ^ m) := ⟨hm⟩
  have hUc := levelField_le_coverGeomFieldF hF hcont hres hab
    (geomTateLevel_le_geomStab (s.comap ιG hιc) (gammaLevel_le_localLevel hL b n))
  -- Hilbert 90: `a` with the Kummer character `ζ_m^{Sh(u)}` on `Gal(Ω/B_H)`
  obtain ⟨a, ha⟩ := exists_hasShapiroKummer_levelField (s.comap ιG hιc) (χ.comp ιG) hD
    (hρ.comp hιc) (hχ.comp hιc) _ hH (fun t ↦ gammaLevel_le_localLevel hL b n
      (inr_mem_gammaLevel n t)) ζ hζ.pow_eq_one u
  let a' := Units.map (levelCoverFieldEquiv hUc).symm.toMonoidHom a
  -- the inertia kernel fixes the `p^m`-th roots of `a`, so `div a = p^m D'`
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq ((a.1 : _) : Ω F) (Nat.pos_of_ne_zero hm)
  have hdiv : a' ∈ Standard.divisibleUnits (isFunctionField_levelCoverField _ (hE n)) (p ^ m) :=
    (Standard.mem_divisibleUnits_iff_forall_dvd_ord _).mpr
      (Standard.KummerCharacters.dvd_ord_of_inertia_fixes hF _ (levelCoverField_eq_adjoin f p n _)
        (isCurveFunctionField_levelCoverField _ (hE n)) a' hα fun τ hτ ↦
          HasShapiroKummer.apply_eq_of_mem_inertiaKernel (s.comap ιG hιc) (χ.comp ιG) hD
            (hρ.comp hιc) (hχ.comp hιc) _ hH _ ζ m u ha hα hτ)
  -- `D' = N(D)`, as every place of `B_H` lies under a place of `K̄ · F_n`
  have := finiteDimensional_levelCoverField
    (U := geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)) (hE n)
  obtain ⟨D, hND⟩ := Finsupp.mapDomain_surjective
    (TauCeti.Place.restrict_surjective_of_finiteDimensional
      (isFunctionField_levelCoverField _ (hE n)) (isFunctionField_coverGeomField (hE n)))
    (Standard.divisorQuot (⟨a', hdiv⟩ : Standard.divisibleUnits _ (p ^ m)))
  exact ⟨a', D, by rw [divisorRestrict, hND]; exact Standard.zsmul_divisorQuot _, ha⟩

-- The statement keeps the section's `[IsTopologicalGroup G]`, although the proof does not use it.
set_option linter.unusedSectionVars false in
/-- **Every function with `p^m`-divisible divisor has a Shapiro–Kummer character** (draft §5,
splitglobal.tex l.174–178): for a primitive `p^m`-th root of unity `ζ_m` and `a ∈ B_Hˣ` with
`div a = p^m D'` there is `u ∈ V(T_{b,n}, m)` such that `a` has the Kummer character
`ζ_m^{Sh(u)}` on `Gal(Ω/B_H)`.

Proof sketch. Let `α^{p^m} = a`. Since `p^m` divides `div a`, `B_H(α)/B_H` is unramified
(J. S. Milne, *Étale cohomology*, Princeton, 1980, III.4.11), and so is `B_H/K̄ · F`, since
`Gal(Ω/B_H) ⊇ inertiaKernel`. The Galois closure over `K̄ · F` of `B_H(α)` is the Kummer
extension of the Galois closure of `B_H`, a finite unramified `p`-extension, generated by the
conjugates of `α`. It is a finite unramified `p`-extension of `K̄ · F`, so `towerKernel` fixes
`α`, and the Kummer character `σ ↦ σα/α` of `a` factors through `Gal(Ω/B_H) → Δ_H`
(`geomPreimageProj`, `exists_comp_geomPreimageProj`). With `ζ_m` it is a continuous
homomorphism `Δ_H → ℤ/p^m`. As `2 ≤ genus K F`, the centre of `Δ` is trivial
(`center_geomProP_eq_bot`), so `incl : Δ → OuterPullback ρ` is injective
(`OuterPullback.incl_injective`) and `Δ_H ≅ levelStab`. So the character is `Sh(u)` for some
`u`, since `levelShapiro` is an isomorphism.

Proof: from `exists_hasShapiroKummer_of_inertia_fixes` and
`Standard.KummerCharacters.inertia_fixes_of_dvd_ord`. -/
theorem exists_hasShapiroKummer_of_dvd (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n) {m : ℕ}
    (hζ : IsPrimitiveRoot (ζ m) (p ^ m))
    (a : (levelCoverField f p n
      (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)))ˣ)
    (D' : TauCeti.Divisor (Kbar K F)
      (levelCoverField f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n))))
    (hD' : ((p ^ m : ℕ) : ℤ) • D' =
      TauCeti.Divisor.principal (isFunctionField_levelCoverField (geomStab (s.comap ιG hιc)
        (localLevel (ρ.comp ιG) p hL b n)) (hE n)) a) :
    ∃ u : (levelEdgeCoeffs p (s.comap ιG hιc) (χ.comp ιG) (localLevel (ρ.comp ιG) p hL b n) m
      (hρ.comp hιc) (hχ.comp hιc) hH).V,
      HasShapiroKummer (s.comap ιG hιc) (χ.comp ιG) hD (hρ.comp hιc) (hχ.comp hιc) _ hH
        (fun t ↦ gammaLevel_le_localLevel hL b n (inr_mem_gammaLevel n t)) ζ m u (a.1 : Ω F) := by
  have hm : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have : NeZero (p ^ m) := ⟨hm⟩
  have hUc := levelField_le_coverGeomFieldF hF hcont hres hab
    (geomTateLevel_le_geomStab (s.comap ιG hιc) (gammaLevel_le_localLevel hL b n))
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (a.1 : Ω F) (Nat.pos_of_ne_zero hm)
  -- the inertia kernel fixes `α`, as `p^m` divides `div a` and inertia fixes `B_H ⊆ L_{Δ_H}`
  refine exists_hasShapiroKummer_of_inertia_fixes (s.comap ιG hιc) (χ.comp ιG) hD (hρ.comp hιc)
    (hχ.comp hιc) _ hH _ hF hg ζ hζ (Units.map (levelCoverFieldEquiv hUc).toMonoidHom a) hα
    (Standard.KummerCharacters.inertia_fixes_of_dvd_ord _ (levelCoverField_eq_adjoin f p n _)
      (isCurveFunctionField_levelCoverField _ (hE n)) (fun τ hτ x hx ↦ ?_) a hα
      ((Standard.mem_divisibleUnits_iff_forall_dvd_ord (a := a)
        (isFunctionField_levelCoverField _ (hE n))).mp fun R ↦ ?_))
  · exact (IntermediateField.mem_fixedField_iff _ _).mp (IntermediateField.mem_inf.mp hx).1 τ
      (inertiaKernel_le_geomPreimage _ (Subgroup.le_topologicalClosure _
        (Subgroup.subset_normalClosure hτ)))
  · rw [← hD', AlgebraicGeometry.WeilDivisor.coeff_zsmul]
    exact dvd_mul_right _ _

/-- **The local Kummer pairs along `g` are the graph of a bijection** (draft §5, splitglobal.tex
l.174–178, "Shapiro followed by Kummer theory"), for a primitive `p^m`-th root of unity `ζ_m` and
`g : J_n(K̄) → M` such that `D ↦ g(ι(Σ D))` on divisors `D` of `K̄ · F_n` factors through the norm
`N` to `B_H` and the classes of `B_H`: `g(ι(Σ D)) = 0` when `N(D)` is principal (`h₁`), only then
when `N(D)` is torsion (`h₂`), and every `x ∈ M[p^m]` is `g(ι(Σ D))` with `p^m N(D)` principal
(`h₃`). Then `x` is the partner of `u` exactly when `e u = x`, for a bijection
`e : V(T_{b,n}, m) ≃ M[p^m]`.

Proof. Every `u` has a witness (`exists_localKummerWitness`), whose `x` is `p^m`-torsion by `h₁`.
Two witnesses for `u` differ by a function whose roots are fixed by `Gal(Ω/B_H)`, a `p^m`-th power
(`exists_eq_pow_of_forall_fixed`), so their `N(D)` differ by a principal divisor: partners are
unique by `h₁`. If `u` and `u'` have the same partner, `h₂` makes `a'/a` a `p^m`-th power times
a constant, so `Sh(u) = Sh(u')` and `u = u'` (`eq_of_forall_stabValue_eq`). Every `x` has a
partner by `h₃` and `exists_hasShapiroKummer_of_dvd`. -/
theorem exists_equiv_isLocalKummerPair (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n) {m : ℕ}
    (hζ : IsPrimitiveRoot (ζ m) (p ^ m))
    {M : Type} [AddCommGroup M] (g : (ofTC (𝒞.𝒥 n).J).Point (AlgebraicClosure K) →+ M)
    (h₁ : ∀ (D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n))
      (c : (levelCoverField f p n
        (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)))ˣ),
      divisorRestrict f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)) D =
        TauCeti.Divisor.principal (isFunctionField_levelCoverField (geomStab (s.comap ιG hιc)
          (localLevel (ρ.comp ιG) p hL b n)) (hE n)) c →
      g ((ofTC (𝒞.𝒥 n).J).map ι.toAlgHom (AbelKummer.abelSum (coverAbel 𝒞 ι hE n) D)) = 0)
    (h₂ : ∀ (D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n)) (j : ℕ)
      (a : (levelCoverField f p n
        (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)))ˣ),
      ((p ^ j : ℕ) : ℤ) • divisorRestrict f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG)
        p hL b n)) D =
        TauCeti.Divisor.principal (isFunctionField_levelCoverField (geomStab (s.comap ιG hιc)
          (localLevel (ρ.comp ιG) p hL b n)) (hE n)) a →
      g ((ofTC (𝒞.𝒥 n).J).map ι.toAlgHom (AbelKummer.abelSum (coverAbel 𝒞 ι hE n) D)) = 0 →
      ∃ c : (levelCoverField f p n
        (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)))ˣ,
        divisorRestrict f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)) D =
          TauCeti.Divisor.principal (isFunctionField_levelCoverField (geomStab (s.comap ιG hιc)
            (localLevel (ρ.comp ιG) p hL b n)) (hE n)) c)
    (h₃ : ∀ x : TateModuleLevel p M m, ∃ (D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n))
      (a : (levelCoverField f p n
        (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)))ˣ),
      ((p ^ m : ℕ) : ℤ) • divisorRestrict f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG)
        p hL b n)) D =
        TauCeti.Divisor.principal (isFunctionField_levelCoverField (geomStab (s.comap ιG hιc)
          (localLevel (ρ.comp ιG) p hL b n)) (hE n)) a ∧
      g ((ofTC (𝒞.𝒥 n).J).map ι.toAlgHom (AbelKummer.abelSum (coverAbel 𝒞 ι hE n) D)) =
        (x : M)) :
    ∃ e : (levelEdgeCoeffs p (s.comap ιG hιc) (χ.comp ιG) (localLevel (ρ.comp ιG) p hL b n) m
        (hρ.comp hιc) (hχ.comp hιc) hH).V ≃ TateModuleLevel p M m,
      ∀ u x, IsLocalKummerPair 𝒞 s χ hD hρ hχ ι hE ιG hιc hL b ζ n m hH g u x ↔ e u = x := by
  have hpm : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have : NeZero (p ^ m) := ⟨hpm.ne'⟩
  have hU : geomTateLevel K F p n ≤
      geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n) :=
    geomTateLevel_le_geomStab _ (gammaLevel_le_localLevel hL b n)
  have hfix : ∀ (c : levelCoverField f p n
      (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n))) (σ : Gal(Ω F/F)),
      σ ∈ geomPreimage K F p (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)) →
      σ (c : Ω F) = c := fun c σ hσ ↦
    (IntermediateField.mem_fixedField_iff _ _).mp (IntermediateField.mem_inf.mp c.2).1 σ hσ
  have hsub : ∀ D D' : TauCeti.Divisor (Kbar K F) (coverGeomField f p n),
      divisorRestrict f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n))
          (D' - D) =
        divisorRestrict f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)) D' -
          divisorRestrict f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)) D :=
    fun D D' ↦ Finsupp.mapDomain_sub
  have hcancel : ∀ X Y : TauCeti.Divisor (Kbar K F)
      (levelCoverField f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n))),
      ((p ^ m : ℕ) : ℤ) • X = ((p ^ m : ℕ) : ℤ) • Y → X = Y := fun X Y h ↦
    smul_right_injective _ (by exact_mod_cast hpm.ne') h
  -- every class has a partner
  have hex : ∀ u, ∃ x, IsLocalKummerPair 𝒞 s χ hD hρ hχ ι hE ιG hιc hL b ζ n m hH g u x := by
    intro u
    obtain ⟨a, D, hD₁, hD₃⟩ := exists_localKummerWitness s χ hD hρ hχ hE ιG hιc hL b ζ n hH hF
      hcont hres hab hζ u
    have h0 := h₁ (((p ^ m : ℕ) : ℤ) • D) a (by rw [divisorRestrict, Finsupp.mapDomain_smul]; exact
      hD₁)
    rw [map_zsmul, map_zsmul, map_zsmul] at h0
    exact ⟨⟨_, h0⟩, a, D, hD₁, rfl, hD₃⟩
  -- partners are unique
  have huniq : ∀ u x x', IsLocalKummerPair 𝒞 s χ hD hρ hχ ι hE ιG hιc hL b ζ n m hH g u x →
      IsLocalKummerPair 𝒞 s χ hD hρ hχ ι hE ιG hιc hL b ζ n m hH g u x' → x = x' := by
    rintro u x x' ⟨a, D, hD₁, hD₂, hD₃⟩ ⟨a', D', hD₁', hD₂', hD₃'⟩
    obtain ⟨c, hc⟩ := exists_eq_pow_of_forall_fixed hF hcont hres hab hU hpm (a' * a⁻¹)
      (fun β hβ σ hσ ↦ by
        obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq ((a.1 : _) : Ω F) hpm
        have ha : ((a.1 : _) : Ω F) ≠ 0 := by simp
        have hα0 : α ≠ 0 := fun h0 ↦ ha (by rw [← hα, h0, zero_pow hpm.ne'])
        have hαβ : (α * β) ^ p ^ m = ((a'.1 : _) : Ω F) := by
          rw [mul_pow, hα, hβ]
          simp only [Units.val_mul, Units.val_inv_eq_inv_val, IntermediateField.coe_mul,
            IntermediateField.coe_inv]
          field_simp
        have e1 := hD₃' (α * β) hαβ σ hσ
        rw [map_mul, hD₃ α hα σ hσ] at e1
        have hz : ζ m ^ (stabValue (s.comap ιG hιc) (χ.comp ιG) hD (hρ.comp hιc) (hχ.comp hιc) _
            hH (fun t ↦ gammaLevel_le_localLevel hL b n (inr_mem_gammaLevel n t)) m u σ hσ).val ≠
              0 := pow_ne_zero _ (hζ.ne_zero (pow_pos (Fact.out : p.Prime).pos m).ne')
        exact mul_left_cancel₀ (mul_ne_zero hz hα0) (by rw [e1]; ring))
    have hN : divisorRestrict f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n))
      (D' - D) =
        TauCeti.Divisor.principal (isFunctionField_levelCoverField (geomStab (s.comap ιG hιc)
          (localLevel (ρ.comp ιG) p hL b n)) (hE n)) c := by
      apply hcancel
      rw [hsub, smul_sub, hD₁, hD₁', ← TauCeti.Divisor.principal_div, div_eq_mul_inv, hc,
        ← zpow_natCast, TauCeti.Divisor.principal_zpow]
    have h0 := h₁ _ c hN
    rw [map_sub, map_sub, map_sub, hD₂, hD₂', sub_eq_zero] at h0
    exact Subtype.ext h0.symm
  -- a partner determines its class
  have hinj : ∀ u u' x, IsLocalKummerPair 𝒞 s χ hD hρ hχ ι hE ιG hιc hL b ζ n m hH g u x →
      IsLocalKummerPair 𝒞 s χ hD hρ hχ ι hE ιG hιc hL b ζ n m hH g u' x → u = u' := by
    rintro u u' x ⟨a, D, hD₁, hD₂, hD₃⟩ ⟨a', D', hD₁', hD₂', hD₃'⟩
    have hN : ((p ^ m : ℕ) : ℤ) • divisorRestrict f p n (geomStab (s.comap ιG hιc) (localLevel
      (ρ.comp ιG) p hL b n)) (D' - D) =
        TauCeti.Divisor.principal (isFunctionField_levelCoverField (geomStab (s.comap ιG hιc)
          (localLevel (ρ.comp ιG) p hL b n)) (hE n))
          (a' * a⁻¹) := by
      rw [hsub, smul_sub, hD₁, hD₁', ← TauCeti.Divisor.principal_div, div_eq_mul_inv]
    obtain ⟨c, hc⟩ := h₂ (D' - D) m _ hN (by
      rw [map_sub, map_sub, map_sub, hD₂, hD₂', sub_self])
    have hlam : TauCeti.Divisor.principal (isFunctionField_levelCoverField (geomStab (s.comap ιG
      hιc) (localLevel (ρ.comp ιG) p hL b n)) (hE n))
        (a' * a⁻¹ * (c ^ p ^ m)⁻¹) = 0 := by
      rw [TauCeti.Divisor.principal_mul, TauCeti.Divisor.principal_inv, ← hN, hc,
        ← zpow_natCast, TauCeti.Divisor.principal_zpow]
      exact add_neg_cancel _
    have hlamK : IsAlgebraic K ((((a' * a⁻¹ * (c ^ p ^ m)⁻¹ : (levelCoverField f p n
        (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)))ˣ) :
          levelCoverField f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n))) : Ω
            F)) :=
      ((mem_algebraicClosure_iff.mp ((TauCeti.Divisor.principal_eq_zero_iff_mem_algebraicClosure
        _ _).mp hlam)).algHom (IntermediateField.val _)).restrictScalars K
    apply eq_of_forall_stabValue_eq (s.comap ιG hιc) (χ.comp ιG) hD (hρ.comp hιc) (hχ.comp hιc) _
      hH (fun t ↦ gammaLevel_le_localLevel hL b n (inr_mem_gammaLevel n t))
    intro σ hσ
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq ((a.1 : _) : Ω F) hpm
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (((a' * a⁻¹ * (c ^ p ^ m)⁻¹ :
      (levelCoverField f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)))ˣ) :
        levelCoverField f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n))) : Ω F)
        hpm
    have hσμ : σ μ = μ := (Standard.mem_ker_res_iff K F σ).mp (geomPreimage_le_ker_res _ hσ) μ
      (IsAlgebraic.of_pow hpm (by rw [hμ]; exact hlamK))
    have ha : ((a.1 : _) : Ω F) ≠ 0 := by simp
    have hc0 : ((c.1 : _) : Ω F) ≠ 0 := by simp
    have hα0 : α ≠ 0 := fun h0 ↦ ha (by rw [← hα, h0, zero_pow hpm.ne'])
    have hμ0 : μ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow hpm.ne'] at hμ
      exact (Units.ne_zero _) (Subtype.ext hμ.symm)
    have hα' : (α * (c.1 : Ω F) * μ) ^ p ^ m = ((a'.1 : _) : Ω F) := by
      rw [mul_pow, mul_pow, hα, hμ]
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
        IntermediateField.coe_mul, IntermediateField.coe_inv, IntermediateField.coe_pow]
      field_simp
    have e1 := hD₃' _ hα' σ hσ
    rw [map_mul, map_mul, hD₃ α hα σ hσ, hfix c σ hσ, hσμ] at e1
    have hpow : ζ m ^ (stabValue (s.comap ιG hιc) (χ.comp ιG) hD (hρ.comp hιc) (hχ.comp hιc) _
        hH (fun t ↦ gammaLevel_le_localLevel hL b n (inr_mem_gammaLevel n t)) m u σ hσ).val =
        ζ m ^ (stabValue (s.comap ιG hιc) (χ.comp ιG) hD (hρ.comp hιc) (hχ.comp hιc) _
        hH (fun t ↦ gammaLevel_le_localLevel hL b n (inr_mem_gammaLevel n t)) m u' σ hσ).val :=
      mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hα0 hc0) hμ0) (by rw [← e1]; ring)
    exact ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hpow)
  -- every point is a partner
  have hsurj : ∀ x, ∃ u, IsLocalKummerPair 𝒞 s χ hD hρ hχ ι hE ιG hιc hL b ζ n m hH g u x := by
    intro x
    obtain ⟨D, a, hD₁, hD₂⟩ := h₃ x
    obtain ⟨u, hu⟩ := exists_hasShapiroKummer_of_dvd s χ hD hρ hχ hE ιG hιc hL b ζ n hH hF hg
      hcont hres hab hζ a _ hD₁
    exact ⟨u, a, D, hD₁, hD₂, hu⟩
  choose e he using hex
  refine ⟨Equiv.ofBijective e ⟨fun u u' h ↦ hinj u u' (e u) (he u) (by rw [h]; exact he u'),
    fun x ↦ (hsurj x).imp fun u hu ↦ huniq u _ _ (he u) hu⟩, fun u x ↦
      ⟨fun h ↦ huniq u _ _ (he u) h, fun h ↦ h ▸ he u⟩⟩

end Pairs

section Geometry

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)

/-- **The map `g : J_n(K̄) → J'_n(k̄)` of `exists_localKummerGraph`**: `J_n(K̄) → J_n(k̄)` along
`ι_K : K̄ → k̄`, `J_n(k̄) = J_{n,k}(k̄)`, the norm `J_{n,k} → J_{C_n}` along `φ_n` and the norm
`J_{C_n} → J'_n` along `π_n : C_n → Z_n`. -/
abbrev localKummerMap {k : Type} [Field k] [CharZero k] [Algebra K k] (ιK : k̄ K →ₐ[K] k̄ k)
    (n : ℕ) {C Z : SmoothProjCurve k} (φ : ((𝒞.C n).baseChangeCurve k).toOver ≅ C.toOver)
    (𝒥C : C.AbelJacobiSystem) (𝒥Z : Z.AbelJacobiSystem) (π : C.toOver ⟶ Z.toOver) :
    (ofTC (𝒞.𝒥 n).J).Point (k̄ K) →+ (ofTC 𝒥Z.J).Point (k̄ k) :=
  (AbelianVariety.pointHom (𝒥C.pushforward 𝒥Z π) (k̄ k)).comp
    ((AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom) (k̄ k)).comp
      ((AV.toBaseChange (k := k) (L := k̄ k) (ofTC (𝒞.𝒥 n).J)).comp ((ofTC (𝒞.𝒥 n).J).map ιK)))

omit [CharZero K] [CharZero F] in
/-- **`localKummerMap` is `G_k`-equivariant**: `σ ∈ G_k` acts on `J_n(K̄)` through
`ι ∘ decompHom ι_v σ ∘ ι⁻¹`, and `ι_K = ι_v ∘ ι⁻¹` intertwines that with `σ`
(`Standard.decompHom_spec`); the base change of points and the norms are defined over `k`. -/
theorem localKummerMap_map {k : Type} [Field k] [CharZero k] [Algebra K k]
    (ι : Kbar K F ≃ₐ[K] k̄ K) (ιv : Kbar K F →ₐ[K] k̄ k) (n : ℕ) {C Z : SmoothProjCurve k}
    (φ : ((𝒞.C n).baseChangeCurve k).toOver ≅ C.toOver) (𝒥C : C.AbelJacobiSystem)
    (𝒥Z : Z.AbelJacobiSystem) (π : C.toOver ⟶ Z.toOver) (σ : Field.absoluteGaloisGroup k)
    (P : (ofTC (𝒞.𝒥 n).J).Point (k̄ K)) :
    localKummerMap 𝒞 (ιv.comp ι.symm.toAlgHom) n φ 𝒥C 𝒥Z π
        ((ofTC (𝒞.𝒥 n).J).map (ι.autCongr (Standard.decompHom ιv σ)).toAlgHom P) =
      (ofTC 𝒥Z.J).map σ.toAlgHom (localKummerMap 𝒞 (ιv.comp ι.symm.toAlgHom) n φ 𝒥C 𝒥Z π P) := by
  have h : (ιv.comp ι.symm.toAlgHom).comp (ι.autCongr (Standard.decompHom ιv σ)).toAlgHom =
      (σ.toAlgHom.restrictScalars K).comp (ιv.comp ι.symm.toAlgHom) := AlgHom.ext fun x ↦ by
    simp [AlgEquiv.autCongr_apply, Standard.decompHom_spec]
    rfl
  refine Eq.trans ?_ (AbelianVariety.pointHom_map _ σ.toAlgHom _)
  refine congrArg (AbelianVariety.pointHom (𝒥C.pushforward 𝒥Z π) (k̄ k)) ?_
  refine Eq.trans ?_ (AbelianVariety.pointHom_map _ σ.toAlgHom _)
  refine congrArg (AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom) (k̄ k)) ?_
  refine Eq.trans ?_ (AV.map_toBaseChange (ofTC (𝒞.𝒥 n).J) σ.toAlgHom _).symm
  change AV.toBaseChange (ofTC (𝒞.𝒥 n).J) ((ofTC (𝒞.𝒥 n).J).map (ιv.comp ι.symm.toAlgHom)
      ((ofTC (𝒞.𝒥 n).J).map (ι.autCongr (Standard.decompHom ιv σ)).toAlgHom P)) = _
  rw [← SAV.AbVar.map_comp, ← SAV.AbVar.map_comp, h]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]

-- The statement keeps the section's `[∀ n, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]`, although
-- the proof does not use it.
set_option linter.unusedSectionVars false in
/-- **Under `θ` and `φ_n`, `B_H ⊗_{K̄} k̄` is the function field of `Z_{n,k̄}`** (draft §5,
splitglobal.tex l.174–183; splitlocal.tex l.21–74), in the setting of `exists_localKummerGraph`:
there is `θ : T = Δ^ab ≃ T_pJ(Ω)` such that `L = θ⁻¹(L')` and `W = θ⁻¹(W')` are stable under
`Γ_v`, and, for every `b` and all choices of `Z_n`, `C_n` and of the Jacobians, isomorphisms
`φ_n : C_{n,k} ≅ C_n` such that the map `g : J_n(K̄) → J'_n(k̄)` (`localKummerMap`) is the norm `N`
of divisors to `B_H` (`divisorRestrict`) followed by `Pic⁰(B_H) → Pic⁰(Z_{n,k̄}) = J'_n(k̄)`:
* `g(ι(Σ D)) = 0` when `N(D)` is principal;
* if `N(D)` is torsion and `g(ι(Σ D)) = 0`, then `N(D)` is principal;
* every `x ∈ J'_n[p^m](k̄)` is `g(ι(Σ D))` for some `D` with `p^m N(D)` principal;

and the local Kummer pairs `(u, x)` along `g` (`IsLocalKummerPair`) are stable under `Π_v`, and
under `N_W = Σ_{w ∈ W} [p^{b-1} w]` on `u` and `|W| − smallE` on `x`.

With `exists_equiv_isLocalKummerPair` this gives `exists_localKummerGraph`.

Proof sketch (draft, l.174–183). `θ` is `θT : Δ^ab ⊗ ℤ_p ≅ T_pJ_X` (S. Lang, *Abelian
varieties*, Interscience, 1959, Chapter VI, Theorem 3) followed by `T_pJ_X(K̄) → T_pJ_{X_k}(Ω)`
along `ι_K` and an embedding `k̄ → Ω`; it is `G_k`-equivariant, so `L` and `W` are `Γ_v`-stable
since `L'` and `W'` are Galois stable. `φ_n` comes from `CoverTower.existsUnique_localCoverIso`
and `isoC n`. Under `θ`, the deck action of `T/p^n` on `C_{n,k̄}` through `φ_n` is the action of
`J[p^n](Ω)` on the local cover, so the stabilizer `Δ_H` of the origin of `T_{b,n}` is the
geometric fundamental group of `Z_n`, and `ι_K` extends to `B_H ⊗_{K̄} k̄ ≅ k̄(Z_n)` over the
inclusion `B_H ⊆ K̄ · F_n` and `π_n`. Then `N` is the pushforward of divisors along `π_n`, which
on `Pic⁰` is the Jacobian norm (`AbelJacobiSystem.pushforward`). `Pic⁰(B_H) → J'_n(k̄)` is
injective, and bijective on torsion, since torsion points of an abelian variety do not change
under extension of algebraically closed fields of characteristic zero. Equivariance is the
naturality of Shapiro and Kummer theory. For `N_W`, the translations of `T_{b,n}` act through the
deck transformations of `Z_n` (up to inversion, which does not change the sum over `W`), so
`N_W = |W| − |W| E`, and `|W| E` is the base change of `smallE` since `L'` and `W'` are Galois
stable (`exists_smallE_descent`).

Proof: from `CoverTower.exists_isDeckLevel`, `CoverTower.exists_galoisTate_localTate`,
`CoverTower.exists_iso_localCover`, `CoverTower.abelSum_divisorRestrict_zQuotient`,
`IsLocalKummerPair.galois`, `IsLocalKummerPair.pushPull` and `exists_smallE_descent`. -/
theorem exists_localKummerGraph_geom (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (π : GK K F →* G) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hs : ∀ g, s.toHom (toDescended ρ (π.comp (pi1Res K F)) hπ (f g)) =
      SemidirectProduct.inr (π g))
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n))
    {k : Type} [Field k] [CharZero k] [Algebra K k] (ιv : Kbar K F →ₐ[K] k̄ k)
    (ιG : Field.absoluteGaloisGroup k →* G)
    (hιG : ιG = π.comp (Standard.decompHom ιv).toMonoidHom) (hιc : Continuous ιG)
    {z : (𝒞.X.baseChangeCurve k).Point k}
    (hz : ∀ n, ∃ z' : ((𝒞.C n).baseChangeCurve k).Point k,
      z' ≫ (baseChangeOver k k).map ((baseChangeOver K k).map (𝒞.π n)) = z)
    {O : ValuationSubring k} (𝒢 : GoodModels (𝒞.𝒥X.baseChange k) z O)
    {Ωv : Type} [Field Ωv] [IsAlgClosed Ωv] [Algebra k Ωv] {V : ValuationSubring Ωv}
    (hV : V.comap (algebraMap k Ωv) = O)
    (W' : Submodule ℤ_[p] (tate (𝒞.𝒥X.baseChange k) Ωv p))
    (hW'L : W' ≤ connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p)
    (hL' : ∀ σ : Ωv ≃ₐ[k] Ωv, ∀ t ∈ connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p,
      galoisTate (𝒞.𝒥X.baseChange k) p σ t ∈ connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p)
    (hW' : ∀ σ : Ωv ≃ₐ[k] Ωv, ∀ w ∈ W', galoisTate (𝒞.𝒥X.baseChange k) p σ w ∈ W')
    (ζ : ℕ → Ω F) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m)) (hζp : ∀ m, ζ (m + 1) ^ p = ζ m) :
    ∃ θ : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+
        tate (𝒞.𝒥X.baseChange k) Ωv p,
      ∀ (L W : Subgroup (TopologicalAbelianization (GeomProP K F p)))
        (_ : ∀ t, t ∈ L ↔ θ (Additive.ofMul t) ∈ connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p)
        (_ : ∀ t, t ∈ W ↔ θ (Additive.ofMul t) ∈ W'),
      ∃ (hL : IsImageStable (ρ.comp ιG) L) (hW : IsImageStable (ρ.comp ιG) W),
      ∀ (b : ℕ) (qZ : ∀ n : ℕ, ZQuotient (𝒞.𝒥X.baseChange k) z 𝒢 Ωv hV p b n)
        (𝒥Z : ∀ n : ℕ, (qZ n).curve.AbelJacobiSystem) (Cn : ℕ → SmoothProjCurve k)
        (isoC : ∀ n : ℕ, (Cn n).toOver ≅ cover (𝒞.𝒥X.baseChange k) z (p ^ n))
        (𝒥C : ∀ n : ℕ, (Cn n).AbelJacobiSystem)
        [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ localLevel (ρ.comp ιG) p hL b n)]
        [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ gammaSubgroup (ρ.comp ιG)
          (bnwSubgroup p L W b n) (isImageStable_bnwSubgroup hL hW b n))]
        (hH : ∀ n : ℕ, IsOpen (localLevel (ρ.comp ιG) p hL b n : Set (Gamma (ρ.comp ιG)))),
        ∃ φ : ∀ n : ℕ, ((𝒞.C n).baseChangeCurve k).toOver ≅ (Cn n).toOver,
          ∀ n : ℕ,
          (∀ (D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n))
            (c : (levelCoverField f p n
              (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)))ˣ),
            divisorRestrict f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)) D =
              TauCeti.Divisor.principal (isFunctionField_levelCoverField (geomStab (s.comap ιG hιc)
                (localLevel (ρ.comp ιG) p hL b n)) (hE n)) c →
            localKummerMap 𝒞 (ιv.comp ι.symm.toAlgHom) n (φ n) (𝒥C n) (𝒥Z n)
              ((isoC n).hom ≫ (qZ n).π)
              ((ofTC (𝒞.𝒥 n).J).map ι.toAlgHom (AbelKummer.abelSum (coverAbel 𝒞 ι hE n) D)) =
              0) ∧
          (∀ (D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n)) (j : ℕ)
            (a : (levelCoverField f p n
              (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)))ˣ),
            ((p ^ j : ℕ) : ℤ) • divisorRestrict f p n (geomStab (s.comap ιG hιc) (localLevel
              (ρ.comp ιG) p hL b n)) D =
              TauCeti.Divisor.principal (isFunctionField_levelCoverField (geomStab (s.comap ιG hιc)
                (localLevel (ρ.comp ιG) p hL b n)) (hE n)) a →
            localKummerMap 𝒞 (ιv.comp ι.symm.toAlgHom) n (φ n) (𝒥C n) (𝒥Z n)
              ((isoC n).hom ≫ (qZ n).π)
              ((ofTC (𝒞.𝒥 n).J).map ι.toAlgHom (AbelKummer.abelSum (coverAbel 𝒞 ι hE n) D)) =
              0 →
            ∃ c : (levelCoverField f p n
              (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)))ˣ,
              divisorRestrict f p n (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)) D
                =
                TauCeti.Divisor.principal (isFunctionField_levelCoverField (geomStab (s.comap ιG
                  hιc) (localLevel (ρ.comp ιG) p hL b n)) (hE n)) c) ∧
          (∀ (m : ℕ) (x : TateModuleLevel p ((ofTC (𝒥Z n).J).Point (k̄ k)) m),
            ∃ (D : TauCeti.Divisor (Kbar K F) (coverGeomField f p n))
              (a : (levelCoverField f p n
                (geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n)))ˣ),
              ((p ^ m : ℕ) : ℤ) • divisorRestrict f p n (geomStab (s.comap ιG hιc) (localLevel
                (ρ.comp ιG) p hL b n)) D =
                TauCeti.Divisor.principal (isFunctionField_levelCoverField (geomStab (s.comap ιG
                  hιc) (localLevel (ρ.comp ιG) p hL b n)) (hE n)) a ∧
              localKummerMap 𝒞 (ιv.comp ι.symm.toAlgHom) n (φ n) (𝒥C n) (𝒥Z n)
                ((isoC n).hom ≫ (qZ n).π)
                ((ofTC (𝒞.𝒥 n).J).map ι.toAlgHom (AbelKummer.abelSum (coverAbel 𝒞 ι hE n) D)) =
                (x : (ofTC (𝒥Z n).J).Point (k̄ k))) ∧
          (∀ (m : ℕ) (y : OuterPullback (ρ.comp ιG))
            (u : (levelEdgeCoeffs p (s.comap ιG hιc) (χ.comp ιG)
              (localLevel (ρ.comp ιG) p hL b n) m (hρ.comp hιc) (hχ.comp hιc) (hH n)).V)
            (x : TateModuleLevel p ((ofTC (𝒥Z n).J).Point (k̄ k)) m),
            IsLocalKummerPair 𝒞 s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ ι
              hE ιG hιc hL b ζ n m (hH n)
              (localKummerMap 𝒞 (ιv.comp ι.symm.toAlgHom) n (φ n) (𝒥C n) (𝒥Z n)
                ((isoC n).hom ≫ (qZ n).π)) u x →
            IsLocalKummerPair 𝒞 s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ ι
              hE ιG hιc hL b ζ n m (hH n)
              (localKummerMap 𝒞 (ιv.comp ι.symm.toAlgHom) n (φ n) (𝒥C n) (𝒥Z n)
                ((isoC n).hom ≫ (qZ n).π))
              ((QuotientGroup.mk y : OuterPullback (ρ.comp ιG) ⧸ geomKernel (ρ.comp ιG)) • u)
              (TateModule.levelMap
                ((ofTC (𝒥Z n).J).map (OuterPullback.proj (ρ.comp ιG) y).toAlgHom) m x)) ∧
          (∀ (m : ℕ)
            (u : (levelEdgeCoeffs p (s.comap ιG hιc) (χ.comp ιG)
              (localLevel (ρ.comp ιG) p hL b n) m (hρ.comp hιc) (hχ.comp hιc) (hH n)).V)
            (x : TateModuleLevel p ((ofTC (𝒥Z n).J).Point (k̄ k)) m),
            IsLocalKummerPair 𝒞 s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ ι
              hE ιG hιc hL b ζ n m (hH n)
              (localKummerMap 𝒞 (ιv.comp ι.symm.toAlgHom) n (φ n) (𝒥C n) (𝒥Z n)
                ((isoC n).hom ≫ (qZ n).π)) u x →
            IsLocalKummerPair 𝒞 s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ ι
              hE ιG hιc hL b ζ n m (hH n)
              (localKummerMap 𝒞 (ιv.comp ι.symm.toAlgHom) n (φ n) (𝒥C n) (𝒥Z n)
                ((isoC n).hom ≫ (qZ n).π))
              ((levelEdgeCoeffsPushPull p (s.comap ιG hιc) (χ.comp ιG) m
                (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
                  (bnSubgroup_le_bnwSubgroup L W b n)) (hρ.comp hιc) (hχ.comp hιc) (hH n)).u u)
              (TateModule.levelMap (AbelianVariety.pointHom
                (AlgebraicGeometry.AbelianVariety.End.toHom
                  ((Nat.card (wImage 𝒢 hV p b n W') : ℤ) • 1 - smallE (qZ n) (𝒥Z n) W')) (k̄ k))
                m x)) := by
  obtain ⟨θT, θ, hθT, hθ⟩ := 𝒞.exists_isDeckLevel hF hcont hres hab ι
  let j : k̄ k →ₐ[k] Ωv := IsAlgClosed.lift
  have hθG (g : Field.absoluteGaloisGroup k) := 𝒞.exists_galoisTate_localTate s hF hcont hres hab
    π hπ hθT hθ ιv hιG j g
  refine ⟨θT.trans (𝒞.localTate (ιv.comp ι.symm.toAlgHom) j), fun L W hLθ hWθ ↦ ?_⟩
  have hL : IsImageStable (ρ.comp ιG) L :=
    isImageStable_of_equivariant (θT.trans (𝒞.localTate (ιv.comp ι.symm.toAlgHom) j))
      (S := (connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p : Set _))
      (fun g ↦ let ⟨σ, hσ⟩ := hθG g; ⟨galoisTate _ p σ, hL' σ, hσ⟩) hLθ
  have hW : IsImageStable (ρ.comp ιG) W :=
    isImageStable_of_equivariant (θT.trans (𝒞.localTate (ιv.comp ι.symm.toAlgHom) j))
      (S := (W' : Set _))
      (fun g ↦ let ⟨σ, hσ⟩ := hθG g; ⟨galoisTate _ p σ, hW' σ, hσ⟩) hWθ
  refine ⟨hL, hW, fun b qZ 𝒥Z Cn isoC 𝒥C _ _ hH ↦ ?_⟩
  choose ψ hψ using fun n ↦ 𝒞.exists_iso_localCover hF hcont hres hab (hz n)
  refine ⟨fun n ↦ ψ n ≪≫ (isoC n).symm, fun n ↦ ?_⟩
  have hφ : (ψ n ≪≫ (isoC n).symm).hom ≫ (isoC n).hom ≫
      toCurve (𝒞.𝒥X.baseChange k) z (p ^ n) ≫ (curveSelfIso (X := 𝒞.X.baseChangeCurve k)).hom =
        (baseChangeOver K k).map (𝒞.π n) := by
    simpa using hψ n
  obtain ⟨h₁, h₂, h₃⟩ := 𝒞.abelSum_divisorRestrict_zQuotient s hF hg hcont hres hab ι hE hθT hθ
    ιv ιG hιc 𝒢 hV j hLθ hL b n (qZ n) (𝒥Z n) (isoC n) (𝒥C n) _ hφ
  refine ⟨h₁, h₂, h₃, fun m y u x h ↦ ?_, fun m u x h ↦ ?_⟩
  · exact IsLocalKummerPair.galois 𝒞 s χ hres π hπ hs hcyc _ hρ hχ ι hE ιv ιG hιG hιc hL b ζ
      (hζ m).pow_eq_one (hH n) _ (localKummerMap_map 𝒞 ι ιv n _ _ _ _) y h
  · obtain ⟨e, he⟩ := exists_smallE_descent (qZ n) (𝒥Z n) W' hL' hW'
    refine IsLocalKummerPair.pushPull 𝒞 s χ hF hg hcont hres hab _ hρ hχ ι hE hθT hθ ιv ιG hιc 𝒢
      hV j hLθ hL W' hWθ hW b n (qZ n) (𝒥Z n) (isoC n) (𝒥C n) _ hφ ζ hζ (hH n) _ ?_ h
    rw [map_sub, map_zsmul, _root_.map_one, baseChange_smallE _ _ _ ⟨e, he⟩, projectorNum,
      sub_sub_cancel]

end Geometry

end SectionConjecture

end
