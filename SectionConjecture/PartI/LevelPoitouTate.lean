import SectionConjecture.PartI.LocalLevelEdge
import SectionConjecture.PartI.OuterPullbackFinite
import SectionConjecture.PartI.SplitFactor
import SectionConjecture.PartI.LevelDuality
import SectionConjecture.PartI.LevelPoitouTateGalois

/-!
# Poitou–Tate on the middle graded piece, at the finite levels

Draft §5, splitglobal.tex l.333–372. Let `Π_v = OuterPullback (ρ.comp ιv)` be the local group
of `Π` along `ιv : H → G_{K,S}`, such as the decomposition map `G_k → G_{K,S}`. A compatible
system of local edge classes, each of which is the localization of a global class
(`localizeLevelEdge`), is the localization of the edge system of one integral global class of
geometric degree zero.

* `levelEdgeCast_refl`, `levelEdgeCast_comp`: the transitions of the edge classes form an inverse
  system.
* `finite_levelEdgeH`: the targets `H¹(Π ⧸ incl(Δ), H¹(incl(Δ), ℤ/p^m[Γ/P](1)))` are finite.
* `exists_localizeLevelEdge_levelEdgeMod_eq`: the compactness argument of l.369–372.
* `exists_localizeLevelEdge_eq_edge_of_forall_levelDot_cup_eq_zero` (`sorry`): Poitou–Tate at
  one finite level, at the decomposition map `G_k → G_{K,S}`.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Foundations.HochschildSerre

open scoped Semidirect

section Cast

open TauCeti.ContCohomology

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (P : Subgroup (Gamma ρ))
  [Finite (Gamma ρ ⧸ P)] (hρ : Continuous ρ) (hχ : Continuous χ)
  (hP : IsOpen (P : Set (Gamma ρ)))

/-- The transition `V_m → V_m` of the edge coefficients is the identity. -/
theorem levelEdgeCoeffsCast_u_refl (m : ℕ) (v : (levelEdgeCoeffs p s χ P m hρ hχ hP).V) :
    (levelEdgeCoeffsCast p s χ P hρ hχ hP (le_refl m)).u v = v := by
  induction v using QuotientAddGroup.induction_on with
  | H c =>
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun n ↦ funext fun x ↦ ?_))
    exact DFunLike.congr_fun ZMod.castHom_self _

/-- The transitions of the edge coefficients compose. -/
theorem levelEdgeCoeffsCast_u_comp {m m' m'' : ℕ} (h : m ≤ m') (h' : m' ≤ m'')
    (v : (levelEdgeCoeffs p s χ P m'' hρ hχ hP).V) :
    (levelEdgeCoeffsCast p s χ P hρ hχ hP h).u ((levelEdgeCoeffsCast p s χ P hρ hχ hP h').u v) =
      (levelEdgeCoeffsCast p s χ P hρ hχ hP (h.trans h')).u v := by
  induction v using QuotientAddGroup.induction_on with
  | H c =>
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun n ↦ funext fun x ↦ ?_))
    exact DFunLike.congr_fun (ZMod.castHom_comp (pow_dvd_pow p h) (pow_dvd_pow p h')) _

/-- `levelEdgeCast` from level `m` to itself is the identity. -/
theorem levelEdgeCast_refl (m : ℕ) (y : LevelEdgeH p s χ P hρ hχ hP m) :
    levelEdgeCast p s χ P hρ hχ hP (le_refl m) y = y := by
  change TauCeti.ContinuousCohomology.coeffMap _ 1 y = y
  have h : (ofDiscreteModuleMap (levelEdgeCoeffsCast p s χ P hρ hχ hP (le_refl m)).u.toIntLinearMap
      fun g v ↦ (levelEdgeCoeffsCast p s χ P hρ hχ hP (le_refl m)).u_smul g v) = 𝟙 _ :=
    TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun v ↦
      levelEdgeCoeffsCast_u_refl p s χ P hρ hχ hP m v))
  rw [h, TauCeti.ContinuousCohomology.coeffMap_id]
  rfl

/-- The transitions `levelEdgeCast` compose. -/
theorem levelEdgeCast_comp {m m' m'' : ℕ} (h : m ≤ m') (h' : m' ≤ m'')
    (y : LevelEdgeH p s χ P hρ hχ hP m'') :
    levelEdgeCast p s χ P hρ hχ hP h (levelEdgeCast p s χ P hρ hχ hP h' y) =
      levelEdgeCast p s χ P hρ hχ hP (h.trans h') y := by
  change TauCeti.ContinuousCohomology.coeffMap _ 1 (TauCeti.ContinuousCohomology.coeffMap _ 1 y) =
    TauCeti.ContinuousCohomology.coeffMap _ 1 y
  have hc : (ofDiscreteModuleMap (levelEdgeCoeffsCast p s χ P hρ hχ hP h').u.toIntLinearMap
        fun g v ↦ (levelEdgeCoeffsCast p s χ P hρ hχ hP h').u_smul g v) ≫
      (ofDiscreteModuleMap (levelEdgeCoeffsCast p s χ P hρ hχ hP h).u.toIntLinearMap
        fun g v ↦ (levelEdgeCoeffsCast p s χ P hρ hχ hP h).u_smul g v) =
      ofDiscreteModuleMap (levelEdgeCoeffsCast p s χ P hρ hχ hP (h.trans h')).u.toIntLinearMap
        fun g v ↦ (levelEdgeCoeffsCast p s χ P hρ hχ hP (h.trans h')).u_smul g v :=
    TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun v ↦
      levelEdgeCoeffsCast_u_comp p s χ P hρ hχ hP h h' v))
  rw [← CategoryTheory.comp_apply, ← TauCeti.ContinuousCohomology.coeffMap_comp, hc]

end Cast

section Finite

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {ρ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
  (s : AbelianSplitting ρ) (χ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ℤ_[p]ˣ)
  (P : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ P)] (hρ : Continuous ρ) (hχ : Continuous χ)
  (hP : IsOpen (P : Set (Gamma ρ)))

omit [NumberField K] in
/-- `H¹(incl(Δ), ℤ/p^m[Γ/P](1))` is killed by `p^m`. -/
theorem isPPrimaryTorsion_levelEdgeCoeffs (m : ℕ) :
    IsPPrimaryTorsion p (levelEdgeCoeffs p s χ P m hρ hχ hP).V := by
  rw [isPPrimaryTorsion_iff]
  intro v
  refine ⟨m, ?_⟩
  induction v using QuotientAddGroup.induction_on with
  | H c =>
    have hc : p ^ m • c = 0 := Subtype.ext (funext fun n ↦ funext fun x ↦ by
      change p ^ m • ((c : geomKernel ρ → LevelMod p s χ P m) n x) = 0
      rw [nsmul_eq_mul, Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul])
    exact (QuotientAddGroup.mk_nsmul _ c (p ^ m)).symm.trans
      ((congrArg QuotientAddGroup.mk hc).trans (QuotientAddGroup.mk_zero _))

omit [NumberField K] in
/-- `H¹(incl(Δ), ℤ/p^m[Γ/P](1))` is finite: `incl(Δ)` is topologically finitely generated. -/
theorem finite_levelEdgeCoeffs (hF : IsCurveFunctionField K F) (m : ℕ) :
    Finite (levelEdgeCoeffs p s χ P m hρ hχ hP).V := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap K F).injective).2 inferInstance
  have := LevelMod.continuousSMul p s χ P m hρ hχ hP
  have := LevelEdgeLim.finite_levelMod p s χ P m
  have hD : IsTopologicallyFinitelyGenerated (geomKernel ρ) :=
    (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF).of_surjective
      (f := (OuterPullback.incl ρ).rangeRestrict)
      ((OuterPullback.continuous_incl ρ).subtype_mk _)
      (OuterPullback.incl ρ).rangeRestrict_surjective
  exact hD.finite_H1 (M := LevelMod p s χ P m)

/-- **The targets of the edge classes are finite**: `H¹(Π ⧸ incl(Δ), H¹(incl(Δ),
ℤ/p^m[Γ/P](1)))`, as `Π ⧸ incl(Δ) ≅ G_{K,S}` and `p` is odd and in `S`
(`finite_continuousCohomology_quotient_geomKernel_galS`). -/
theorem finite_levelEdgeH [CompactSpace (OuterPullback ρ)] (hF : IsCurveFunctionField K F)
    (hp : Odd p) (hpS : p ∈ S) (m : ℕ) :
    Finite (LevelEdgeH p s χ P hρ hχ hP m) := by
  have := finite_levelEdgeCoeffs S p s χ P hρ hχ hP hF m
  exact finite_continuousCohomology_quotient_geomKernel_galS S p hp hpS _
    (isPPrimaryTorsion_levelEdgeCoeffs S p s χ P hρ hχ hP m) 1

end Finite

section Compactness

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {ρ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  (s : AbelianSplitting ρ) (χ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ℤ_[p]ˣ)
  (P : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ P)]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (ιv : H →* PartI.GalS K (Kbar K F) (S : Set ℕ)) (hιv : Continuous ιv)
  (hρ : Continuous ρ) (hχ : Continuous χ) (hP : IsOpen (P : Set (Gamma ρ)))
  (e : ∀ m, continuousCohomology 1
    (ofDiscreteModule ℤ (OuterPullback (ρ.comp ιv) ⧸ geomKernel (ρ.comp ιv))
      (localLevelEdgeCoeffs ιv p s χ P m hρ hχ hP hιv).V))

/-- The classes at level `m` whose localization is `e m`. -/
abbrev localizeFibre (m : ℕ) : Type :=
  {c : LevelEdgeH p s χ P hρ hχ hP m // localizeLevelEdge ιv hιv p s χ P m hρ hχ hP c = e m}

/-- For a compatible system `e` of local classes, the classes whose localizations are the `e m`
form an inverse system over `ℕ`. -/
def localizeFibreFunctor
    (he : ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'), localLevelEdgeCast ιv hιv p s χ P h hρ hχ hP (e m') = e m) :
    ℕᵒᵖ ⥤ Type where
  obj m := localizeFibre S p s χ P ιv hιv hρ hχ hP e m.unop
  map f := TypeCat.ofHom fun c ↦ ⟨levelEdgeCast p s χ P hρ hχ hP (leOfHom f.unop) c.1, by
    rw [localizeLevelEdge_levelEdgeCast, c.2]
    exact he (leOfHom f.unop)⟩
  map_id m := by
    ext c
    exact levelEdgeCast_refl p s χ P hρ hχ hP m.unop c.1
  map_comp f g := by
    ext c
    exact (levelEdgeCast_comp p s χ P hρ hχ hP (leOfHom g.unop) (leOfHom f.unop) c.1).symm

/-- A compatible system `e` of localizations is the localization of a compatible system of
global classes: the classes with localization `e m` form finite (`finite_levelEdgeH`) nonempty
sets, compatible in `m` (`localizeLevelEdge_levelEdgeCast`). -/
theorem exists_mem_levelEdgeSystem_localizeLevelEdge_eq (hF : IsCurveFunctionField K F)
    (hp : Odd p) (hpS : p ∈ S)
    (he : ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'), localLevelEdgeCast ιv hιv p s χ P h hρ hχ hP (e m') = e m)
    (hex : ∀ m, ∃ c, localizeLevelEdge ιv hιv p s χ P m hρ hχ hP c = e m) :
    ∃ y ∈ levelEdgeSystem p s χ P hρ hχ hP,
      ∀ m, localizeLevelEdge ιv hιv p s χ P m hρ hχ hP (y m) = e m := by
  obtain ⟨u, hu⟩ : (localizeFibreFunctor S p s χ P ιv hιv hρ hχ hP e he).sections.Nonempty := by
    have : ∀ j, Finite ((localizeFibreFunctor S p s χ P ιv hιv hρ hχ hP e he).obj j) := fun j ↦ by
      have := finite_levelEdgeH S p s χ P hρ hχ hP hF hp hpS j.unop
      exact Subtype.finite
    have : ∀ j, Nonempty ((localizeFibreFunctor S p s χ P ιv hιv hρ hχ hP e he).obj j) :=
      fun j ↦ by
        obtain ⟨c, hc⟩ := hex j.unop
        exact ⟨⟨c, hc⟩⟩
    exact nonempty_sections_of_finite_inverse_system _
  exact ⟨fun m ↦ (u (Opposite.op m)).1, fun m m' h ↦ congrArg Subtype.val (hu (homOfLE h).op),
    fun m ↦ (u (Opposite.op m)).2⟩

/-- **A compatible system of localizations comes from one integral class** (draft §5,
splitglobal.tex l.369–372, "these global classes form finite nonempty sets, compatible in `m`").
Let `e` be a compatible system of classes in `H¹(Π_v ⧸ incl(Δ), H¹(incl(Δ), ℤ/p^m[Γ/P](1)))`,
each of which is the localization of a class of `H¹(Π ⧸ incl(Δ), H¹(incl(Δ), ℤ/p^m[Γ/P](1)))`.
Then the `e m` are the localizations of the edge classes of one class of
`H²(Π, ℤ_p[Γ/P](1))` of geometric degree zero: a compatible system of global classes with
localizations `e m` exists (`exists_mem_levelEdgeSystem_localizeLevelEdge_eq`), and it is an
edge system (`exists_levelEdgeMod_eq`). -/
theorem exists_localizeLevelEdge_levelEdgeMod_eq (hF : IsCurveFunctionField K F) (hp : Odd p)
    (hpS : p ∈ S)
    (he : ∀ ⦃m m' : ℕ⦄ (h : m ≤ m'), localLevelEdgeCast ιv hιv p s χ P h hρ hχ hP (e m') = e m)
    (hex : ∀ m, ∃ c, localizeLevelEdge ιv hιv p s χ P m hρ hχ hP c = e m) :
    ∃ z : continuousCohomology 2 (twistPermRep p s χ P),
      ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z = 0 ∧
        ∀ m, localizeLevelEdge ιv hιv p s χ P m hρ hχ hP
          (levelEdgeMod p s χ P hρ hχ hP m z) = e m := by
  obtain ⟨y, hy, hye⟩ :=
    exists_mem_levelEdgeSystem_localizeLevelEdge_eq S p s χ P ιv hιv hρ hχ hP e hF hp hpS he hex
  -- passing `hy` as a function avoids a slow unification of the two memberships
  have hz := exists_levelEdgeMod_eq (Kbar K F) S p s χ P hF hp hpS hρ hχ hP y
    fun m m' h ↦ hy h
  exact hz.imp fun z hz ↦ ⟨hz.1, fun m ↦
    (congrArg (localizeLevelEdge ιv hιv p s χ P m hρ hχ hP) (hz.2 m)).trans (hye m)⟩

end Compactness

section PoitouTate

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {ρ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
  (k : Type) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra K k]
  (ι : Kbar K F →ₐ[K] AlgebraicClosure k)

/-- **Poitou–Tate on the middle graded piece, at one finite level** (draft §5, splitglobal.tex
l.333–346 and l.355–372). Let `Π_v = OuterPullback (ρ.comp ιv)` be the local group of `Π` along
the decomposition map `ιv : G_k → G_{K,S}` of `ι`, at a place over `p` (`k` is generated by `K`
over `ℚ_p`). Let `y ∈ H²(Π_v, ℤ/p^m[Γ/P](1))` have geometric degree zero and be orthogonal, for
the dot product at level `m` (`levelDotPairing`), to the localizations of all classes of
geometric degree zero in `H²(Π, ℤ/p^m[Γ/P](1))`. Then the edge class of `y` in
`H¹(Π_v ⧸ incl(Δ), H¹(incl(Δ), ℤ/p^m[Γ/P](1)))` is the localization (`localizeLevelEdge`) of a
class of `H¹(Π ⧸ incl(Δ), H¹(incl(Δ), ℤ/p^m[Γ/P](1)))`.

Proof sketch. Let `A_m = H¹(Δ, ℤ/p^m[Γ/P](1))`, a finite `G_{K,S}`-module
(`Π ⧸ incl(Δ) ≅ G_{K,S}`, `finite_levelEdgeCoeffs`). Poincaré duality of `Δ` and the dot
product make it self-dual into `μ_{p^m}` (by Shapiro, the sum of the Weil pairings on the
`J_n[p^m]` over the fields `L_j`). Every class of `H¹(G_{K,S}, A_m)` is the edge class of a class
of geometric degree zero (`levelEdge_surjective`, `p` odd), and edge classes are compatible with
localization (`Foundations.HochschildSerre.map_edge`). By the multiplicativity of the
Hochschild–Serre spectral sequence, the cup product of two classes of geometric degree zero on
`Π_v` is, up to sign, the local Tate pairing of their edge classes, since `H⁴(Π_v, ℤ/p^m(2))` is
the bidegree `(2, 2)` term (l.333, "Only bidegree `(2,2)` occurs"; G. Hochschild and J.-P. Serre,
*Cohomology of group extensions*, Trans. Amer. Math. Soc. 74 (1953), 110–134). So the edge class
of `y` is orthogonal to the localizations of `H¹(G_{K,S}, A_m)`. By Poitou–Tate for the finite
module `A_m` (J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
(8.6.10); J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., I.4.10), the family that is the
edge class of `y` at `v` and zero at the other places of `S` (l.369–372) is the localization of
a global class. Needs further decomposition. -/
theorem exists_localizeLevelEdge_eq_edge_of_forall_levelDot_cup_eq_zero
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hp : Odd p) (hpS : p ∈ S) (s : AbelianSplitting ρ)
    (χ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ℤ_[p]ˣ) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hπ : ρ.comp ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom.comp
      (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom g) =
      cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hk : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤)
    (P : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ P)] (hP : IsOpen (P : Set (Gamma ρ))) (m : ℕ)
    [CompactSpace (OuterPullback (ρ.comp
      ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom.comp
        (Standard.decompHom ι).toMonoidHom)))]
    [TotallyDisconnectedSpace (OuterPullback (ρ.comp
      ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom.comp
        (Standard.decompHom ι).toMonoidHom)))]
    (y : continuousCohomology 2 (TopRep.res (OuterPullback.comap ρ
      ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom.comp
        (Standard.decompHom ι).toMonoidHom)) (levelModRep p s χ P m)))
    (hy : ContinuousCohomology.map (OuterPullback.inclHom (ρ.comp
      ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom.comp
        (Standard.decompHom ι).toMonoidHom))) (𝟙 _) 2 y = 0)
    (horth : ∀ X' : continuousCohomology 2 (levelModRep p s χ P m),
      ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 X' = 0 →
      ((levelDotPairing p s χ P m).res (OuterPullback.comap ρ
        ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom.comp
          (Standard.decompHom ι).toMonoidHom))).cup 2 2 y
        (ContinuousCohomology.map (OuterPullback.comapHom ρ
          ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom.comp
            (Standard.decompHom ι).toMonoidHom)
          ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).continuous.comp
            (Standard.decompHom ι).continuous))
          (Y := TopRep.res (OuterPullback.comap ρ
            ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom.comp
              (Standard.decompHom ι).toMonoidHom)) (levelModRep p s χ P m)) (𝟙 _) 2 X') = 0) :
    ∃ c : LevelEdgeH p s χ P hρ hχ hP m,
      localizeLevelEdge ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom.comp
          (Standard.decompHom ι).toMonoidHom)
        ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).continuous.comp
          (Standard.decompHom ι).continuous) p s χ P m hρ hχ hP c =
        edge (localLevelEdgeCoeffs ((Standard.galSMk (K := K) (Kb := Kbar K F)
          (S : Set ℕ)).toMonoidHom.comp (Standard.decompHom ι).toMonoidHom) p s χ P m hρ hχ hP
          ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).continuous.comp
            (Standard.decompHom ι).continuous)) y := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap K F).injective).2 inferInstance
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated (K := K) (F := F) p hF
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  have : CompactSpace (OuterPullback ρ) := OuterPullback.compactSpace ρ hD hρ
  have : T2Space (OuterPullback ρ) := OuterPullback.t2Space ρ hD
  have : TotallyDisconnectedSpace (OuterPullback ρ) := OuterPullback.totallyDisconnectedSpace ρ hD
  have : T2Space (OuterPullback (ρ.comp
      ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom.comp
        (Standard.decompHom ι).toMonoidHom))) := OuterPullback.t2Space _ hD
  have := finite_levelEdgeCoeffs S p s χ P hρ hχ hP hF m
  refine (exists_geomTrace_levelDot_perfect S p hF hg s χ hρ hχ hπ (fun g ↦ hcyc g) P hP m).elim
    fun τ hτ ↦ ?_
  exact exists_localizeLevelEdge_eq_of_forall_cup_eq_zero S ι hp hpS s χ hρ hχ (fun g ↦ hcyc g) hk
    ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).toMonoidHom.comp
      (Standard.decompHom ι).toMonoidHom)
    ((Standard.galSMk (K := K) (Kb := Kbar K F) (S : Set ℕ)).continuous.comp
      (Standard.decompHom ι).continuous) rfl P hP m τ hτ.1 hτ.2 _
    fun c ↦ edgePairing_cup_localizeLevelEdge_eq_zero S p _ _ hF hg hp hpS s χ hρ hχ P hP m τ hτ.1
      y hy horth c

end PoitouTate

end SectionConjecture
