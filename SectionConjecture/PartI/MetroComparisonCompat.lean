import SectionConjecture.PartI.MetroComparison
import SectionConjecture.PartI.RetainedComparison
import SectionConjecture.PartI.MetroComparisonLocal
import SectionConjecture.Foundations.AbelJacobiBaseChange
import SectionConjecture.Foundations.AbVarBaseChange
import SectionConjecture.Foundations.HochschildSerreRestriction
import SectionConjecture.PartI.KummerPairsPush
import SectionConjecture.PartI.KummerGraph

/-!
# The local comparison restricts the global one

Draft §5, splitglobal.tex l.132–154 and l.174–183, for step G3 (#704). The global comparison
`LevelComparison` (`MetroComparison.lean`) identifies `H¹(Δ, ℤ/p^m[T/p^n](1))` with `J_n[p^m](K̄)`,
and the local comparison `LocalLevelComparison` (`MetroComparisonLocal.lean`) identifies the same
group, for the local group `Π_v`, with `J_{C_n}[p^m](k̄)`. "The same local calculation applies"
(l.174): both are Shapiro and Kummer theory for the same geometric group `Δ` and the same cover,
over `K̄` and over `k̄`, so when both are chosen together the local comparison is the restriction
of the global one. The proof of Theorem 5.1 needs this, to move the classes `c_{n,x}` to `k`
(l.562–563).

* `geomKernelComap`: `incl(Δ)` for `Π_v` maps to `incl(Δ)` for `Π`.
* `levelModRes`, `levelModRes_smul`: the restriction `ℤ/p^m[T/q](1) → ℤ/p^m[T/q](1)` from `Π` to
  `Π_v`, equivariant along `Π_v → Π`.
* `levelEdgeCoeffsRes`: the restriction of the edge coefficients `H¹(Δ, ℤ/p^m[T/q](1))` from `Π`
  to `Π_v` (TauCeti's `explicitMap1`).
* `LocalLevelComparison.IsCompatible ℒ 𝓛 ι_K`: for every `n`, there is an isomorphism
  `φ : C_{n,k} ≅ C_n` over `k` such that `eC` of `ℒ` after restriction is `e` of `𝓛` followed by
  `J_n(K̄) → J_n(k̄)` along `ι_K` and the norm along `φ`.
* `globalToLocalPoint`: `J_n(K̄) → J_{C_n}(k̄)` along `ι_K : K̄ → k̄` and the norm along `φ`.
* `levelEdgeCoeffsRes_bijective`, `levelEdgeCoeffsRes_cast`, `levelEdgeCoeffsRes_mk_smul`: the
  restriction is a bijection, compatible with the reductions and equivariant.
* `levelMap_globalToLocalPoint_bijective`, `globalToLocalPoint_map`:
  `J_n[p^m](K̄) → J_{C_n}[p^m](k̄)` is a bijection and Galois equivariant.
* `LocalLevelComparisonZ`: the fields of `LocalLevelComparison` at the levels `T_{b,n}`.
* `levelShapiro_levelEdgeCoeffsRes`: restriction to `Π_v` does not change Shapiro characters.
* `exists_deckComparison_localLevelComparisonZ`: a global comparison with the deck action
  (`DeckComparison`), `θ : T ≃ T_pJ(Ω)` and, for every `b` and all choices of the local curves,
  isomorphisms `φ_n : C_{n,k} ≅ C_n` and comparisons at the levels `T_{b,n}` for which `π_{n,*}` is
  the norm against the transport of `e`. It follows from three statements on Kummer pairs
  (`KummerPairs.lean`): `exists_deckComparison_isGlobalKummerPair` (`sorry`), the global
  comparison is Shapiro followed by Kummer theory; `exists_localLevelComparisonZ_isLocalKummerPair`
  (`sorry`), so is the local one; and `IsGlobalKummerPair.push`, the pairs push forward along the
  norm (`KummerPairsPush.lean`).
* `exists_deckComparison_localLevelComparison`: a global comparison with the deck action together
  with subgroups `W ≤ L` and, for every `b` and all choices of the local curves, a compatible local
  comparison, for the local data of a point `z ∈ X(k)` that lifts through the tower. Its `eC` is
  the transport of `e` along the restriction and `globalToLocalPoint`.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti TauCeti.ContCohomology Foundations.HochschildSerre SplitLocal
  LocalCover
open scoped Semidirect

local notation "k̄" => AlgebraicClosure

section Restriction

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (ι : H →* G) (hι : Continuous ι) (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ)
  (χ : G →* ℤ_[p]ˣ)

omit [CompactSpace D] [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- `Π_v → Π` maps `incl(Δ)` for `Π_v` into `incl(Δ)` for `Π`. -/
theorem comapHom_mem_geomKernel (x : geomKernel (ρ.comp ι)) :
    OuterPullback.comapHom ρ ι hι x ∈ geomKernel ρ := by
  obtain ⟨d, hd⟩ := x.2
  exact ⟨d, by rw [← hd, OuterPullback.comapHom_apply, OuterPullback.comap_incl]⟩

omit [CompactSpace D] in
/-- `incl(Δ)` for `Π_v = OuterPullback (ρ ∘ ι)` maps to `incl(Δ)` for `Π = OuterPullback ρ`. -/
def geomKernelComap : geomKernel (ρ.comp ι) →ₜ* geomKernel ρ where
  toMonoidHom := ((OuterPullback.comapHom ρ ι hι : OuterPullback (ρ.comp ι) →* OuterPullback ρ).comp
    (geomKernel (ρ.comp ι)).subtype).codRestrict (geomKernel ρ)
      (comapHom_mem_geomKernel ι hι)
  continuous_toFun :=
    ((OuterPullback.comapHom ρ ι hι).continuous.comp continuous_subtype_val).subtype_mk _

/-- **Restriction** `ℤ/p^m[T/q](1) → ℤ/p^m[T/q](1)` from `Π` to `Π_v`: a function on `T/q` for
`Γ` composed with the map from the cosets of `Γ_v`, which is a bijection of `T/q`. This is the
`ℤ/p^m` analogue of `resLevelPull` (`SplitFactor.lean`), which has coefficients `ℤ_p`. -/
def levelModRes (q m : ℕ) :
    LevelMod p s χ (gammaLevel ρ q) m →+
      LevelMod p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) m where
  toFun φ := LevelMod.mk _ _ _ _ m fun x ↦
    LevelMod.toFun p s χ (gammaLevel ρ q) m φ (gammaQuotMap ι q x)
  map_zero' := rfl
  map_add' _ _ := rfl

omit [CompactSpace D] [IsTopologicalGroup G] [IsTopologicalGroup H] in
/-- The restriction is equivariant along `Π_v → Π`. -/
theorem levelModRes_smul (q m : ℕ) (g : OuterPullback (ρ.comp ι))
    (φ : LevelMod p s χ (gammaLevel ρ q) m) :
    levelModRes ι hι p s χ q m (OuterPullback.comapHom ρ ι hι g • φ) =
      g • levelModRes ι hι p s χ q m φ := funext fun x ↦ by
  induction x using QuotientGroup.induction_on with
  | H γ =>
    change PadicInt.toZModPow m
          ((χ (OuterPullback.proj ρ (OuterPullback.comap ρ ι g)) : ℤ_[p]ˣ) : ℤ_[p]) *
        φ ((AbelianSplitting.toGammaHom ρ s (OuterPullback.comap ρ ι g))⁻¹ •
          (QuotientGroup.mk (gammaComap ρ ι γ) : Gamma ρ ⧸ gammaLevel ρ q)) =
      PadicInt.toZModPow m ((χ (ι (OuterPullback.proj _ g)) : ℤ_[p]ˣ) : ℤ_[p]) *
        φ (QuotientGroup.mk (gammaComap ρ ι
          ((AbelianSplitting.toGammaHom (ρ.comp ι) (s.comap ι hι) g)⁻¹ * γ)))
    rw [map_mul, map_inv, gammaComap_toGammaHom ι s hι, OuterPullback.proj_comap]
    rfl

omit [CompactSpace D] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H]
  [IsTopologicalGroup H] in
/-- `T/q` for `Γ_v` is `T/q` for `Γ`: `gammaQuotMap` is a bijection. -/
theorem gammaQuotMap_bijective (q : ℕ) : Function.Bijective (gammaQuotMap (ρ := ρ) ι q) := by
  constructor
  · intro a b hab
    induction a using QuotientGroup.induction_on with | H a =>
    induction b using QuotientGroup.induction_on with | H b =>
    rw [gammaQuotMap_mk, gammaQuotMap_mk, QuotientGroup.eq, ← map_inv, ← map_mul] at hab
    exact QuotientGroup.eq.mpr hab
  · intro x
    induction x using QuotientGroup.induction_on with | H γ =>
    refine ⟨QuotientGroup.mk (SemidirectProduct.inl γ.left), ?_⟩
    rw [gammaQuotMap_mk, QuotientGroup.eq]
    have h₁ : gammaComap ρ ι (SemidirectProduct.inl γ.left) = SemidirectProduct.inl γ.left := rfl
    have h₂ : (SemidirectProduct.inl γ.left : Gamma ρ)⁻¹ * γ = SemidirectProduct.inr γ.right := by
      rw [inv_mul_eq_iff_eq_mul, SemidirectProduct.inl_left_mul_inr_right]
    rw [h₁, h₂]
    exact one_mem (powSubgroup (TopologicalAbelianization D) q)

omit [CompactSpace D] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H]
  [IsTopologicalGroup H] in
theorem geomKernelComapInv_mem (x : geomKernel ρ) :
    (((x : OuterPullback ρ) : ContinuousAut D × G).1, (1 : H)) ∈ outerPullback (ρ.comp ι) := by
  obtain ⟨d, hd⟩ := x.2
  change ContinuousOut.mk ((x : OuterPullback ρ) : ContinuousAut D × G).1 = (ρ.comp ι) 1
  rw [_root_.map_one, ← hd]
  exact (OuterPullback.incl ρ d).2.trans (_root_.map_one ρ)

omit [CompactSpace D] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H]
  [IsTopologicalGroup H] in
theorem geomKernelComapInv_mem' (x : geomKernel ρ) :
    (⟨_, geomKernelComapInv_mem ι x⟩ : OuterPullback (ρ.comp ι)) ∈ geomKernel (ρ.comp ι) := by
  obtain ⟨d, hd⟩ := x.2
  exact ⟨d, Subtype.ext (Prod.ext
    (congrArg (fun y : OuterPullback ρ ↦ (y : ContinuousAut D × G).1) hd) rfl)⟩

omit [CompactSpace D] in
/-- `incl(Δ)` for `Π_v` and for `Π` are the same group: `geomKernelComap` is an isomorphism, with
inverse `(a, 1) ↦ (a, 1)`. -/
def geomKernelComapEquiv : geomKernel (ρ.comp ι) ≃ₜ* geomKernel ρ where
  toFun := geomKernelComap ι hι
  invFun x := ⟨_, geomKernelComapInv_mem' ι x⟩
  left_inv y := by
    obtain ⟨d, hd⟩ := y.2
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    change (1 : H) = ((y : OuterPullback (ρ.comp ι)) : ContinuousAut D × H).2
    exact congrArg (fun z : OuterPullback (ρ.comp ι) ↦ (z : ContinuousAut D × H).2) hd
  right_inv x := by
    obtain ⟨d, hd⟩ := x.2
    refine Subtype.ext (Subtype.ext (Prod.ext rfl ?_))
    change ι 1 = ((x : OuterPullback ρ) : ContinuousAut D × G).2
    rw [_root_.map_one]
    exact congrArg (fun z : OuterPullback ρ ↦ (z : ContinuousAut D × G).2) hd
  map_mul' := map_mul (geomKernelComap ι hι)
  continuous_toFun := (geomKernelComap ι hι).continuous
  continuous_invFun := ((((continuous_fst.comp (continuous_subtype_val.comp
    continuous_subtype_val)).prodMk continuous_const).subtype_mk _).subtype_mk _)

/-- `levelModRes` is an isomorphism, since `gammaQuotMap` is a bijection. -/
def levelModResEquiv (q m : ℕ) :
    LevelMod p s χ (gammaLevel ρ q) m ≃+
      LevelMod p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) m where
  toFun := levelModRes ι hι p s χ q m
  invFun φ := LevelMod.mk _ _ _ _ m fun x ↦
    LevelMod.toFun _ _ _ _ m φ ((Equiv.ofBijective _ (gammaQuotMap_bijective ι q)).symm x)
  left_inv φ := funext fun x ↦ by
    change φ (gammaQuotMap ι q ((Equiv.ofBijective _ (gammaQuotMap_bijective ι q)).symm x)) = φ x
    exact congrArg φ ((Equiv.ofBijective _ (gammaQuotMap_bijective ι q)).apply_symm_apply x)
  right_inv φ := funext fun x ↦ by
    change φ ((Equiv.ofBijective _ (gammaQuotMap_bijective ι q)).symm (gammaQuotMap ι q x)) = φ x
    exact congrArg φ ((Equiv.ofBijective _ (gammaQuotMap_bijective ι q)).symm_apply_apply x)
  map_add' := map_add (levelModRes ι hι p s χ q m)

variable (q m : ℕ) [Finite (Gamma ρ ⧸ gammaLevel ρ q)]
  [Finite (Gamma (ρ.comp ι) ⧸ gammaLevel (ρ.comp ι) q)]
  (hρ : Continuous ρ) (hχ : Continuous χ) (hq : IsOpen (gammaLevel ρ q : Set (Gamma ρ)))
  (hqv : IsOpen (gammaLevel (ρ.comp ι) q : Set (Gamma (ρ.comp ι))))

/-- **Restriction of the edge coefficients** `H¹(Δ, ℤ/p^m[T/q](1)) → H¹(Δ, ℤ/p^m[T/q](1))` from
`Π` to `Π_v`: the class of a cocycle `c` on `incl(Δ)` goes to the class of the restriction of
`c ∘ (incl(Δ)_v → incl(Δ))`. -/
def levelEdgeCoeffsRes :
    (levelEdgeCoeffs p s χ (gammaLevel ρ q) m hρ hχ hq).V →+
      (levelEdgeCoeffs p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) m (hρ.comp hι)
        (hχ.comp hι) hqv).V :=
  haveI := LevelMod.continuousSMul p s χ (gammaLevel ρ q) m hρ hχ hq
  haveI := LevelMod.continuousSMul p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) m
    (hρ.comp hι) (hχ.comp hι) hqv
  explicitMap1 (geomKernel ρ) (LevelMod p s χ (gammaLevel ρ q) m) (geomKernel (ρ.comp ι))
    (LevelMod p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) m) (geomKernelComap ι hι)
    (levelModRes ι hι p s χ q m) continuous_of_discreteTopology
    fun g φ ↦ levelModRes_smul ι hι p s χ q m g φ

/-- The restriction of the edge coefficients from `Π` to `Π_v` is a bijection: `incl(Δ)` and the
coefficients `ℤ/p^m[T/q](1)` are the same for both. -/
theorem levelEdgeCoeffsRes_bijective :
    Function.Bijective (levelEdgeCoeffsRes ι hι p s χ q m hρ hχ hq hqv) := by
  have := LevelMod.continuousSMul p s χ (gammaLevel ρ q) m hρ hχ hq
  have := LevelMod.continuousSMul p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) m
    (hρ.comp hι) (hχ.comp hι) hqv
  exact (explicitMap1Equiv (geomKernel ρ) (LevelMod p s χ (gammaLevel ρ q) m)
    (geomKernel (ρ.comp ι)) (LevelMod p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) m)
    (geomKernelComapEquiv ι hι) (levelModResEquiv ι hι p s χ q m) continuous_of_discreteTopology
    continuous_of_discreteTopology (fun g φ ↦ levelModRes_smul ι hι p s χ q m g φ)).bijective

/-- The restriction commutes with the reductions `ℤ/p^{m'} → ℤ/p^m`. -/
theorem levelEdgeCoeffsRes_cast {m m' : ℕ} (h : m ≤ m')
    (v : (levelEdgeCoeffs p s χ (gammaLevel ρ q) m' hρ hχ hq).V) :
    levelEdgeCoeffsRes ι hι p s χ q m hρ hχ hq hqv
        ((levelEdgeCoeffsCast p s χ (gammaLevel ρ q) hρ hχ hq h).u v) =
      (levelEdgeCoeffsCast p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) (hρ.comp hι)
        (hχ.comp hι) hqv h).u (levelEdgeCoeffsRes ι hι p s χ q m' hρ hχ hq hqv v) := by
  induction v using QuotientAddGroup.induction_on with
  | H c => rfl

/-- The restriction is equivariant along `Π_v → Π` for the actions of `Π_v/Δ` and `Π/Δ`. -/
theorem levelEdgeCoeffsRes_mk_smul (x : OuterPullback (ρ.comp ι))
    (v : (levelEdgeCoeffs p s χ (gammaLevel ρ q) m hρ hχ hq).V) :
    levelEdgeCoeffsRes ι hι p s χ q m hρ hχ hq hqv
        ((QuotientGroup.mk (OuterPullback.comapHom ρ ι hι x) : OuterPullback ρ ⧸ geomKernel ρ) •
          v) =
      (QuotientGroup.mk x : OuterPullback (ρ.comp ι) ⧸ geomKernel (ρ.comp ι)) •
        levelEdgeCoeffsRes ι hι p s χ q m hρ hχ hq hqv v := by
  have := LevelMod.continuousSMul p s χ (gammaLevel ρ q) m hρ hχ hq
  have := LevelMod.continuousSMul p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) m
    (hρ.comp hι) (hχ.comp hι) hqv
  exact explicitMap1_conj (OuterPullback.comapHom ρ ι hι) (geomKernelComap ι hι) (fun _ ↦ rfl)
    (levelModRes ι hι p s χ q m) (levelModRes_smul ι hι p s χ q m)
    (fun n z ↦ levelModRes_smul ι hι p s χ q m n z) x v

/-- **Restriction under Shapiro**: the Shapiro character (`levelShapiro`) of the restriction
`levelEdgeCoeffsRes v` to `Π_v` at `incl d` is that of `v` at `incl d`, since `incl(Δ)` for `Π_v`
maps to `incl(Δ)` for `Π` by `incl d ↦ incl d` (`OuterPullback.comap_incl`) and `T/q` for `Γ_v` is
`T/q` for `Γ` (`gammaQuotMap`). -/
theorem levelShapiro_levelEdgeCoeffsRes [TotallyDisconnectedSpace (geomKernel ρ)]
    [TotallyDisconnectedSpace (geomKernel (ρ.comp ι))]
    (hHG : ∀ g : tateImage ρ, SemidirectProduct.inr g ∈ gammaLevel ρ q)
    (hHGv : ∀ g : tateImage (ρ.comp ι), SemidirectProduct.inr g ∈ gammaLevel (ρ.comp ι) q)
    (v : (levelEdgeCoeffs p s χ (gammaLevel ρ q) m hρ hχ hq).V) (d : D)
    (hd : (OuterPullback.incl (ρ.comp ι)).rangeRestrict d ∈
      levelStab (s.comap ι hι) (gammaLevel (ρ.comp ι) q))
    (hd' : (OuterPullback.incl ρ).rangeRestrict d ∈ levelStab s (gammaLevel ρ q)) :
    Additive.toMul (levelShapiro p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) m
        (hρ.comp hι) (hχ.comp hι) hqv hHGv (levelEdgeCoeffsRes ι hι p s χ q m hρ hχ hq hqv v))
        ⟨_, hd⟩ =
      Additive.toMul (levelShapiro p s χ (gammaLevel ρ q) m hρ hχ hq hHG v) ⟨_, hd'⟩ := by
  have := LevelMod.continuousSMul p s χ (gammaLevel ρ q) m hρ hχ hq
  have := LevelMod.continuousSMul p (s.comap ι hι) (χ.comp ι) (gammaLevel (ρ.comp ι) q) m
    (hρ.comp hι) (hχ.comp hι) hqv
  induction v using QuotientAddGroup.induction_on with
  | H c =>
    refine Multiplicative.toAdd.injective ?_
    erw [explicitMap1_mk]
    rw [levelShapiro_mk, levelShapiro_mk]
    have hc : geomKernelComap ι hι ((OuterPullback.incl (ρ.comp ι)).rangeRestrict d) =
        (OuterPullback.incl ρ).rangeRestrict d :=
      Subtype.ext (OuterPullback.comap_incl ρ ι d)
    change LevelMod.toFun p s χ (gammaLevel ρ q) m
      ((c : geomKernel ρ → LevelMod p s χ (gammaLevel ρ q) m)
        (geomKernelComap ι hι ((OuterPullback.incl (ρ.comp ι)).rangeRestrict d)))
      (gammaQuotMap ι q ((1 : Gamma (ρ.comp ι)) : Gamma (ρ.comp ι) ⧸ _)) = _
    rw [hc, gammaQuotMap_mk, _root_.map_one]

end Restriction

section Compat

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] {𝒞 : CoverTower f p}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} {s : AbelianSplitting ρ} {χ : G →* ℤ_[p]ˣ}
  [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))] {hρ : Continuous ρ} {hχ : Continuous χ}
  {hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))}
  {r : Pi1 K F →* OuterPullback ρ} {ι : Kbar K F ≃ₐ[K] k̄ K}
  {k : Type} [Field k] [CharZero k] [Algebra K k] {ιG : Field.absoluteGaloisGroup k →* G}
  {hιc : Continuous ιG}
  {L W : Subgroup (TopologicalAbelianization (GeomProP K F p))}
  {hL : IsImageStable (ρ.comp ιG) L} {hW : IsImageStable (ρ.comp ιG) W} {b : ℕ}
  [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ gammaLevel (ρ.comp ιG) (p ^ n))]
  [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ localLevel (ρ.comp ιG) p hL b n)]
  [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ gammaSubgroup (ρ.comp ιG) (bnwSubgroup p L W b n)
    (isImageStable_bnwSubgroup hL hW b n))]
  {hqv : ∀ n : ℕ, IsOpen (gammaLevel (ρ.comp ιG) (p ^ n) : Set (Gamma (ρ.comp ιG)))}
  {hH : ∀ n : ℕ, IsOpen (localLevel (ρ.comp ιG) p hL b n : Set (Gamma (ρ.comp ιG)))}
  {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k} {O : ValuationSubring k}
  {𝒢 : GoodModels 𝒥 z O} {Ω : Type} [Field Ω] [Algebra k Ω] {V : ValuationSubring Ω}
  {hV : V.comap (algebraMap k Ω) = O} {W' : Submodule ℤ_[p] (tate 𝒥 Ω p)}
  {qZ : ∀ n : ℕ, ZQuotient 𝒥 z 𝒢 Ω hV p b n} {𝒥Z : ∀ n : ℕ, (qZ n).curve.AbelJacobiSystem}
  {Cn : ℕ → SmoothProjCurve k} {isoC : ∀ n : ℕ, (Cn n).toOver ≅ cover 𝒥 z (p ^ n)}
  {𝒥C : ∀ n : ℕ, (Cn n).AbelJacobiSystem}

variable (𝒞 k) in
/-- `J_n[p^m](K̄) → J_{C_n}[p^m](k̄)`: the points of `J_n` over `K̄` go to points over `k̄` along
`ι_K : K̄ → k̄`, then to points of `J_{n,k}`, then to `J_{C_n}` by the norm along an isomorphism
`φ : C_{n,k} ≅ C_n` over `k`. -/
def globalToLocalPoint (ιK : k̄ K →ₐ[K] k̄ k) (n : ℕ) {C : SmoothProjCurve k}
    (φ : ((𝒞.C n).baseChangeCurve k).toOver ≅ C.toOver) (𝒥C : C.AbelJacobiSystem) :
    (ofTC (𝒞.𝒥 n).J).Point (k̄ K) →+ (ofTC 𝒥C.J).Point (k̄ k) :=
  (AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom) (k̄ k)).comp
    ((AV.toBaseChange (k := k) (L := k̄ k) (ofTC (𝒞.𝒥 n).J)).comp ((ofTC (𝒞.𝒥 n).J).map ιK))

/-- **The local comparison restricts the global one** (draft §5, splitglobal.tex l.174–183):
for every `n` there is an isomorphism `φ : C_{n,k} ≅ C_n` over `k` such that, for
`v ∈ H¹(Δ, ℤ/p^m[T/p^n](1))` of `Π`, `eC n m` of `ℒ` at the restriction of `v` to `Π_v` is the
image of `e n m v ∈ J_n[p^m](K̄)` under `J_n(K̄) → J_n(k̄)` (along `ι_K : K̄ → k̄`),
`J_n(k̄) = J_{n,k}(k̄)` and the norm `J_{n,k} → J_{C_n}` along `φ`. -/
def LocalLevelComparison.IsCompatible
    (ℒ : LocalLevelComparison (s.comap ιG hιc) (χ.comp ιG) hW (hρ.comp hιc) (hχ.comp hιc) hqv
      hH W' qZ 𝒥Z isoC 𝒥C)
    (𝓛 : LevelComparison 𝒞 s χ hρ hχ hq r ι) (ιK : k̄ K →ₐ[K] k̄ k) : Prop :=
  ∀ n : ℕ, ∃ φ : ((𝒞.C n).baseChangeCurve k).toOver ≅ (Cn n).toOver, ∀ (m : ℕ)
    (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V),
    ℒ.eC n m (levelEdgeCoeffsRes ιG hιc p s χ (p ^ n) m hρ hχ (hq n) (hqv n) v) =
      TateModule.levelMap (globalToLocalPoint 𝒞 k ιK n φ (𝒥C n)) m (𝓛.e n m v)

end Compat

section Transport

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)
  {k : Type} [Field k] [CharZero k] [Algebra K k] (ιK : k̄ K →ₐ[K] k̄ k) (n : ℕ)
  {C : SmoothProjCurve k} (φ : ((𝒞.C n).baseChangeCurve k).toOver ≅ C.toOver)
  (𝒥C : C.AbelJacobiSystem)

omit [CharZero K] [CharZero k] in
/-- `A(L) → A_k(L)` is a bijection, with inverse `AV.baseChangePointEquiv`. -/
theorem AV.toBaseChange_baseChangePointEquiv (A : SAV.AbVar K)
    (L : Type) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower K k L]
    (y : (A.baseChange k).Point L) :
    AV.toBaseChange (k := k) A (AV.baseChangePointEquiv A L y) = y := by
  apply AV.baseChange_ext
  rw [AV.toBaseChange_fst, AV.baseChangePointEquiv_left]
  rfl

omit [CharZero K] in
/-- The norm along `φ⁻¹` inverts the norm along `φ`. -/
theorem pointHom_pushforward_inv_hom (x : (ofTC ((𝒞.𝒥 n).baseChange k).J).Point (k̄ k)) :
    AbelianVariety.pointHom (𝒥C.pushforward ((𝒞.𝒥 n).baseChange k) φ.inv) (k̄ k)
      (AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom) (k̄ k) x) = x := by
  rw [← AddMonoidHom.comp_apply, ← AbelianVariety.pointHom_comp,
    ← SmoothProjCurve.AbelJacobiSystem.pushforward_comp, φ.hom_inv_id,
    SmoothProjCurve.AbelJacobiSystem.pushforward_id, AbelianVariety.pointHom_id,
    AddMonoidHom.id_apply]

omit [CharZero K] in
/-- The norm along `φ` inverts the norm along `φ⁻¹`. -/
theorem pointHom_pushforward_hom_inv (y : (ofTC 𝒥C.J).Point (k̄ k)) :
    AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom) (k̄ k)
      (AbelianVariety.pointHom (𝒥C.pushforward ((𝒞.𝒥 n).baseChange k) φ.inv) (k̄ k) y) = y := by
  rw [← AddMonoidHom.comp_apply, ← AbelianVariety.pointHom_comp,
    ← SmoothProjCurve.AbelJacobiSystem.pushforward_comp, φ.inv_hom_id,
    SmoothProjCurve.AbelJacobiSystem.pushforward_id, AbelianVariety.pointHom_id,
    AddMonoidHom.id_apply]

omit [CharZero K] in
theorem globalToLocalPoint_apply (P : (ofTC (𝒞.𝒥 n).J).Point (k̄ K)) :
    globalToLocalPoint 𝒞 k ιK n φ 𝒥C P =
      AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom) (k̄ k)
        (AV.toBaseChange (ofTC (𝒞.𝒥 n).J) ((ofTC (𝒞.𝒥 n).J).map ιK P)) :=
  rfl

omit [CharZero K] in
theorem globalToLocalPoint_injective : Function.Injective (globalToLocalPoint 𝒞 k ιK n φ 𝒥C) := by
  intro P Q h
  rw [globalToLocalPoint_apply, globalToLocalPoint_apply] at h
  have h₁ := Function.LeftInverse.injective (pointHom_pushforward_inv_hom 𝒞 n φ 𝒥C) h
  have h₂ : SAV.specMap ιK ≫ Additive.toMul P = SAV.specMap ιK ≫ Additive.toMul Q :=
    congrArg Additive.toMul (AV.toBaseChange_injective (ofTC (𝒞.𝒥 n).J) h₁)
  exact Additive.toMul.injective (SAV.spec_injective ιK h₂)

/-- On `p^m`-torsion, `J_n[p^m](K̄) → J_{C_n}[p^m](k̄)` is a bijection: torsion does not grow
from `K̄` to `k̄` (`SAV.PowAPI.desc`), and the other two maps are isomorphisms. -/
theorem levelMap_globalToLocalPoint_bijective (m : ℕ) :
    Function.Bijective (TateModule.levelMap (p := p) (globalToLocalPoint 𝒞 k ιK n φ 𝒥C) m) := by
  refine ⟨fun x y h ↦ Subtype.ext (globalToLocalPoint_injective 𝒞 ιK n φ 𝒥C
    (congrArg Subtype.val h)), fun y ↦ ?_⟩
  let g : (ofTC 𝒥C.J).Point (k̄ k) →+ (ofTC (𝒞.𝒥 n).J).Point (k̄ k) :=
    (AV.baseChangePointEquiv (k := k) (ofTC (𝒞.𝒥 n).J) (k̄ k)).toAddMonoidHom.comp
      (AbelianVariety.pointHom (𝒥C.pushforward ((𝒞.𝒥 n).baseChange k) φ.inv) (k̄ k))
  have hy : (p ^ m) • (y : (ofTC 𝒥C.J).Point (k̄ k)) = 0 := AddSubgroup.torsionBy.nsmul_iff.mp y.2
  have hy₂ : (p ^ m) • g y = 0 := by
    rw [← map_nsmul, hy, _root_.map_zero]
  obtain ⟨y₃, hy₃, hy₃'⟩ := SAV.PowAPI.desc (ofTC (𝒞.𝒥 n).J)
    (pow_pos (Fact.out : p.Prime).pos m) ιK _ hy₂
  refine ⟨⟨y₃, AddSubgroup.torsionBy.nsmul_iff.mpr hy₃⟩, Subtype.ext ?_⟩
  change globalToLocalPoint 𝒞 k ιK n φ 𝒥C y₃ = y
  rw [globalToLocalPoint_apply, hy₃']
  exact (congrArg (AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom) (k̄ k))
    (AV.toBaseChange_baseChangePointEquiv (k := k) (ofTC (𝒞.𝒥 n).J) (k̄ k) _)).trans
      (pointHom_pushforward_hom_inv 𝒞 n φ 𝒥C y)

omit [CharZero K] in
/-- `J_n(K̄) → J_{C_n}(k̄)` is Galois equivariant along `σ ∈ G_K` and `g ∈ G_k` with
`ι_K ∘ σ = g ∘ ι_K`. -/
theorem globalToLocalPoint_map (g : Field.absoluteGaloisGroup k) (σ : k̄ K ≃ₐ[K] k̄ K)
    (h : ιK.comp σ.toAlgHom = (g.toAlgHom.restrictScalars K).comp ιK)
    (P : (ofTC (𝒞.𝒥 n).J).Point (k̄ K)) :
    globalToLocalPoint 𝒞 k ιK n φ 𝒥C ((ofTC (𝒞.𝒥 n).J).map σ.toAlgHom P) =
      (ofTC 𝒥C.J).map g.toAlgHom (globalToLocalPoint 𝒞 k ιK n φ 𝒥C P) := by
  rw [globalToLocalPoint_apply, globalToLocalPoint_apply]
  refine Eq.trans ?_ (AbelianVariety.pointHom_map _ g.toAlgHom _)
  refine congrArg (AbelianVariety.pointHom (((𝒞.𝒥 n).baseChange k).pushforward 𝒥C φ.hom) (k̄ k)) ?_
  refine Eq.trans ?_ (AV.map_toBaseChange (ofTC (𝒞.𝒥 n).J) g.toAlgHom _).symm
  rw [← SAV.AbVar.map_comp, ← SAV.AbVar.map_comp, h]

end Transport

section ZComparison

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {k : Type} [Field k] [CharZero k] {ρ : Field.absoluteGaloisGroup k →* ContinuousOut D}
  {p : ℕ} [Fact p.Prime] (s : AbelianSplitting ρ) (χ : Field.absoluteGaloisGroup k →* ℤ_[p]ˣ)
  {L W : Subgroup (TopologicalAbelianization D)} {hL : IsImageStable ρ L}
  (hW : IsImageStable ρ W) {b : ℕ}
  [∀ n : ℕ, Finite (Gamma ρ ⧸ localLevel ρ p hL b n)]
  [∀ n : ℕ, Finite (Gamma ρ ⧸
    gammaSubgroup ρ (bnwSubgroup p L W b n) (isImageStable_bnwSubgroup hL hW b n))]
  (hρ : Continuous ρ) (hχ : Continuous χ)
  (hH : ∀ n : ℕ, IsOpen (localLevel ρ p hL b n : Set (Gamma ρ)))
  {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k} {O : ValuationSubring k}
  {𝒢 : GoodModels 𝒥 z O} {Ω : Type} [Field Ω] [Algebra k Ω] {V : ValuationSubring Ω}
  {hV : V.comap (algebraMap k Ω) = O} (W' : Submodule ℤ_[p] (tate 𝒥 Ω p))
  (qZ : ∀ n : ℕ, ZQuotient 𝒥 z 𝒢 Ω hV p b n) (𝒥Z : ∀ n : ℕ, (qZ n).curve.AbelJacobiSystem)

/-- **The comparison at the levels `T_{b,n}`** (draft §5, splitglobal.tex l.174–183): the fields
`eZ`, `galoisZ`, `castZ` and `pushPull` of `LocalLevelComparison`, which involve neither `θ` nor
the level `T/p^n`. The identifications `eZ n m : H¹(Δ, ℤ/p^m[T_{b,n}](1)) ≃ J'_n[p^m](k̄)` are
equivariant for `Π_v`, compatible with the reductions `ℤ/p^{m'} → ℤ/p^m`, and carry
`N_W = Σ_{w ∈ W} [p^{b-1} w]` to `|W| − smallE` (eq:smallE, splitlocal.tex l.63–74). -/
structure LocalLevelComparisonZ where
  /-- The comparison at the level `T_{b,n}` with `J'_n[p^m](k̄)`. -/
  eZ : ∀ n m : ℕ, (levelEdgeCoeffs p s χ (localLevel ρ p hL b n) m hρ hχ (hH n)).V ≃+
    TateModuleLevel p ((ofTC (𝒥Z n).J).Point (k̄ k)) m
  /-- Equivariance for `Π_v` at the level `T_{b,n}`. -/
  galoisZ : ∀ (n m : ℕ) (x : OuterPullback ρ)
      (v : (levelEdgeCoeffs p s χ (localLevel ρ p hL b n) m hρ hχ (hH n)).V),
    eZ n m ((QuotientGroup.mk x : OuterPullback ρ ⧸ geomKernel ρ) • v) =
      TateModule.levelMap ((ofTC (𝒥Z n).J).map (OuterPullback.proj ρ x).toAlgHom) m (eZ n m v)
  /-- The reduction `ℤ/p^{m'} → ℤ/p^m` is multiplication by `p^{m'-m}`. -/
  castZ : ∀ (n : ℕ) {m m' : ℕ} (h : m ≤ m')
      (v : (levelEdgeCoeffs p s χ (localLevel ρ p hL b n) m' hρ hχ (hH n)).V),
    (eZ n m ((levelEdgeCoeffsCast p s χ (localLevel ρ p hL b n) hρ hχ (hH n) h).u v) :
        (ofTC (𝒥Z n).J).Point (k̄ k)) =
      p ^ (m' - m) • (eZ n m' v : (ofTC (𝒥Z n).J).Point (k̄ k))
  /-- `N_W = Σ_{w ∈ W} [p^{b-1} w]` is `|W| − smallE` on `J'_n`. -/
  pushPull : ∀ (n m : ℕ) (v : (levelEdgeCoeffs p s χ (localLevel ρ p hL b n) m hρ hχ (hH n)).V),
    eZ n m ((levelEdgeCoeffsPushPull p s χ m
      (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
        (bnSubgroup_le_bnwSubgroup L W b n)) hρ hχ (hH n)).u v) =
      TateModule.levelMap (AbelianVariety.pointHom
        (AlgebraicGeometry.AbelianVariety.End.toHom
          ((Nat.card (wImage 𝒢 hV p b n W') : ℤ) • 1 - smallE (qZ n) (𝒥Z n) W')) (k̄ k)) m
        (eZ n m v)

end ZComparison

section Preimage

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] {B : Type}
  [AddCommGroup B]

/-- **`θ⁻¹(M)`** for `θ : T = Δ^ab ≃ B` and `M ≤ B`, as a subgroup of `T`. -/
def tatePreimage (θ : Additive (TopologicalAbelianization D) ≃+ B) (M : AddSubgroup B) :
    Subgroup (TopologicalAbelianization D) where
  carrier := {t | θ (Additive.ofMul t) ∈ M}
  one_mem' := by
    change θ 0 ∈ M
    rw [map_zero]
    exact zero_mem M
  mul_mem' {a c} ha hc := by
    change θ (Additive.ofMul a + Additive.ofMul c) ∈ M
    rw [map_add]
    exact add_mem ha hc
  inv_mem' {a} ha := by
    change θ (-Additive.ofMul a) ∈ M
    rw [map_neg]
    exact neg_mem ha

theorem mem_tatePreimage (θ : Additive (TopologicalAbelianization D) ≃+ B) (M : AddSubgroup B)
    (t : TopologicalAbelianization D) : t ∈ tatePreimage θ M ↔ θ (Additive.ofMul t) ∈ M :=
  Iff.rfl

end Preimage

section Existence

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]

open Standard.GeometricTower in
/-- **Kummer pairs push forward to the levels `T_{b,n}`** (draft §5, splitglobal.tex l.176–177:
"the coefficient map `π_{n,*}` corresponds to norm on the geometric middle group by trace in
Shapiro"). Let `(v, x)` be a global Kummer pair at the level `T/p^n` (`IsGlobalKummerPair`) with
witness `(a, D)`. Then for every `g : J_n(K̄) → M` and `x' ∈ M[p^m]` with `x' = g(x)`, the class
`π_{n,*}(res v)` at the level `T_{b,n}` and `x'` are a local Kummer pair (`IsLocalKummerPair`),
with witness `(N(a), D)` for the norm `N` from `K̄ · F_n` to `B_H`:
* `p^m N(D) = N(div a) = div N(a)` (`WeilReciprocity.principal_normU`);
* `g(ι(Σ D)) = g(x) = x'`;
* under Shapiro, restriction to `Π_v` does not change the character of `Δ_n`
  (`levelShapiro_levelEdgeCoeffsRes`), and `π_{n,*}` is the corestriction from `Δ_n` to `Δ_H`
  (`levelShapiroH1_push`), which is the transfer on characters (`levelShapiro_push`); under Kummer
  theory the transfer `Gal(Ω/B_H) → Gal(Ω/K̄ · F_n)^ab` is the norm `N(a)`
  (`Standard.KummerFixing.kummerChar_norm_eq_transfer`, `hasKummer_norm`; J.-P. Serre, *Local
  fields*, Springer, 1979, Chapter XIV, §1; J. S. Milne, *Étale cohomology*, Princeton, 1980,
  V.1.12). Here `K̄ · F_n = L_{Δ_n}` and `B_H = L_{Δ_H}` (`coverGeomFieldF_eq`,
  `levelField_le_coverGeomFieldF`), and the norm over `K̄` is the norm over `F`
  (`coe_norm_levelCoverField`). -/
theorem IsGlobalKummerPair.push (hF : IsCurveFunctionField K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n))
    {k : Type} [Field k] (ιG : Field.absoluteGaloisGroup k →* G) (hιc : Continuous ιG)
    {L : Subgroup (TopologicalAbelianization (GeomProP K F p))} (hL : IsImageStable (ρ.comp ιG) L)
    (b n m : ℕ) [Finite (Gamma (ρ.comp ιG) ⧸ gammaLevel (ρ.comp ιG) (p ^ n))]
    [Finite (Gamma (ρ.comp ιG) ⧸ localLevel (ρ.comp ιG) p hL b n)]
    (hqv : IsOpen (gammaLevel (ρ.comp ιG) (p ^ n) : Set (Gamma (ρ.comp ιG))))
    (hH : IsOpen (localLevel (ρ.comp ιG) p hL b n : Set (Gamma (ρ.comp ιG))))
    (ζ : ℕ → Ω F) (hζ : IsPrimitiveRoot (ζ m) (p ^ m))
    (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V)
    (x : TateModuleLevel p ((ofTC (𝒞.𝒥 n).J).Point (k̄ K)) m)
    (hvx : IsGlobalKummerPair 𝒞 s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ ι
      hE ζ n m (hq n) v x)
    {M : Type} [AddCommGroup M] (g : (ofTC (𝒞.𝒥 n).J).Point (k̄ K) →+ M)
    (x' : TateModuleLevel p M m) (hx' : (x' : M) = g x) :
    IsLocalKummerPair 𝒞 s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ ι hE ιG
      hιc hL b ζ n m hH g
      ((levelEdgeCoeffsPush p (s.comap ιG hιc) (χ.comp ιG) m (gammaLevel_le_localLevel hL b n)
        (hρ.comp hιc) (hχ.comp hιc) hqv hH).u
        (levelEdgeCoeffsRes ιG hιc p s χ (p ^ n) m hρ hχ (hq n) hqv v)) x' := by
  classical
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated p hF
  have := totallyDisconnectedSpace_geomKernel ρ hD
  have := totallyDisconnectedSpace_geomKernel (ρ.comp ιG) hD
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  obtain ⟨a, D, hDa, hDx, hk⟩ := hvx
  have hle := gammaLevel_le_localLevel (p := p) hL b n
  -- `Δ_n ≤ Δ_H`, and the fields `L_{Δ_n} = K̄ · F_n ⊇ L_{Δ_H} = B_H`.
  set U := geomStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n) with hUdef
  set V := geomStab s (gammaLevel ρ (p ^ n)) with hVdef
  have hVn : V = geomTateLevel K F p n := geomStab_gammaLevel s n
  have hVU : V ≤ U := hVn ▸ geomTateLevel_le_geomStab (s.comap ιG hιc) hle
  have hUc : levelField U ≤ coverGeomFieldF f p n :=
    levelField_le_coverGeomFieldF hF hcont hres (hab · · n) (hVn ▸ hVU)
  have hVeq : levelField V = coverGeomFieldF f p n := by
    rw [hVn, levelField_geomTateLevel p hF f hcont hres n (hab · · n), coverGeomFieldF_eq]
  have := finiteDimensional_levelCoverField (U := U) (hE n)
  have := finiteDimensional_extendScalars hVU hUc hVeq (hE n)
  refine ⟨WeilReciprocity.normU (levelCoverField f p n U) a, D, ?_, ?_, ?_⟩
  · -- `p^m N(D) = N(div a) = div N(a)`
    change ((p ^ m : ℕ) : ℤ) • WeilReciprocity.divisorNorm (Kbar K F) (levelCoverField f p n U)
      (coverGeomField f p n) D = _
    rw [← map_zsmul, hDa, WeilReciprocity.principal_normU]
  · rw [hDx, hx']
  · -- the Kummer character of `N(a)` is the transfer of that of `a`
    intro β hβ σ hσ
    have hm : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    have hUcl : IsClosed (U : Set (GeomProP K F p)) :=
      isClosed_geomStab (s.comap ιG hιc) (hρ.comp hιc) _ hH
    have hVcl : IsClosed (V : Set (GeomProP K F p)) := isClosed_geomStab s hρ _ (hq n)
    have hVo : IsOpen (V : Set (GeomProP K F p)) := isOpen_geomStab s hρ _ (hq n)
    have : CompactSpace U := isCompact_iff_compactSpace.mp hUcl.isCompact
    have := Subgroup.quotient_finite_of_isOpen (V.subgroupOf U)
      (hVo.preimage continuous_subtype_val)
    have : (V.subgroupOf U).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    let ψ : V →* Multiplicative (ZMod (p ^ m)) :=
      (Additive.toMul (levelShapiro p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)
        (inr_mem_gammaLevel n) v)).toMonoidHom.comp
        (inclK.subgroupComap (levelStab s (gammaLevel ρ (p ^ n))))
    let a' : (levelField V)ˣ := Units.map (coverLevelEquiv hVeq).toMonoidHom a
    let bN : (levelField U)ˣ := Units.map (levelCoverFieldEquiv hUc).toMonoidHom
      (WeilReciprocity.normU (levelCoverField f p n U) a)
    have hbN : (bN : levelField U) = Algebra.norm (levelField U)
        (⟨((a' : levelField V) : Ω F), (a' : levelField V).2⟩ :
          IntermediateField.extendScalars (levelField_antitone hVU)) :=
      Subtype.ext (coe_norm_levelCoverField hVU hUc hVeq (a : coverGeomField f p n))
    have key := hasKummer_norm hVU hUcl hVcl (ζ m) hζ.pow_eq_one ψ a' (fun α hα τ hτ ↦ hk α hα τ hτ)
      bN hbN β hβ σ hσ
    refine key.trans (congrArg (fun z : ZMod (p ^ m) ↦ ζ m ^ z.val * β) ?_)
    -- `Sh(π_{n,*} res v)` is the transfer of `Sh(v)` from `Δ_n` to `Δ_H`
    have hπ2 : Function.Surjective (inclK.subgroupComap
        (levelStab (s.comap ιG hιc) (localLevel (ρ.comp ιG) p hL b n))) :=
      MonoidHom.subgroupComap_surjective _ _ (OuterPullback.incl _).rangeRestrict_surjective
    have hcomap : (levelStabRel (s.comap ιG hιc) (H := gammaLevel (ρ.comp ιG) (p ^ n))
        (H' := localLevel (ρ.comp ιG) p hL b n)).comap (inclK.subgroupComap _) =
          V.subgroupOf U := by
      ext d
      rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
      change inclK (d : GeomProP K F p) ∈
          levelStab (s.comap ιG hιc) (gammaLevel (ρ.comp ιG) (p ^ n)) ↔
        inclK (d : GeomProP K F p) ∈ levelStab s (gammaLevel ρ (p ^ n))
      rw [inclK_mem_levelStab_gammaLevel, inclK_mem_levelStab_gammaLevel]
    have := finiteIndex_levelStabRel (s.comap ιG hιc) (H := gammaLevel (ρ.comp ιG) (p ^ n))
      (H' := localLevel (ρ.comp ιG) p hL b n) (hρ.comp hιc) hqv hH
    rw [transfer_eq_of_comap_eq _ hπ2
      ((Additive.toMul (levelShapiro p (s.comap ιG hιc) (χ.comp ιG) (gammaLevel (ρ.comp ιG) (p ^ n))
        m (hρ.comp hιc) (hχ.comp hιc) hqv (inr_mem_gammaLevel n)
        (levelEdgeCoeffsRes ιG hιc p s χ (p ^ n) m hρ hχ (hq n) hqv v))).toMonoidHom.comp
          (levelStabRelHom (s.comap ιG hιc) hle).toMonoidHom) hcomap _ (fun d ↦
        (levelShapiro_levelEdgeCoeffsRes ιG hιc p s χ (p ^ n) m hρ hχ (hq n) hqv
          (inr_mem_gammaLevel n) (inr_mem_gammaLevel n) v _ _ _).symm)]
    exact (congrArg Multiplicative.toAdd (levelShapiro_push p (s.comap ιG hιc) (χ.comp ιG) m hle
      (hρ.comp hιc) (hχ.comp hιc) hqv hH (inr_mem_gammaLevel n)
      (levelEdgeCoeffsRes ιG hιc p s χ (p ^ n) m hρ hχ (hq n) hqv v) _)).symm

/-- **The global comparison is Shapiro's lemma followed by Kummer theory** (draft §5,
splitglobal.tex l.141–150), in the setting of `exists_deckComparison_localLevelComparisonZ`:
there are a compatible system `ζ` of primitive `p^m`-th roots of unity and a `DeckComparison` `𝒟`
for `r = toDescended` whose `e n m v` is, for every `v`, the Kummer partner of `v`
(`IsGlobalKummerPair`): `e n m v = ι(Σ D)` for `a ∈ (K̄ · F_n)ˣ` and `p^m D = div a` such that `a`
has the Kummer character `ζ_m^{Sh(v)}` on `Gal(Ω/K̄ · F_n)`.

Proof sketch. Shapiro (`levelShapiro`) identifies `V_{n,m}` with `Hom(Δ_n, ℤ/p^m)`. A character
`ζ_m^{Sh(v)}` of `Gal(Ω/K̄ · F_n)` is the Kummer character of some `a`
(Kummer theory with Hilbert 90 on `Gal(Ω/K̄ · F_n)`, `Standard.KummerFixing.exists_kummerChar_eq`
and `kummerChar_eq_one_iff`), and `K̄ · F_n(a^{1/p^m})` is unramified over `C_{n,K̄}` since it
lies in the maximal pro-`p` unramified extension (`towerKernel_le_geomPreimage`), so
`div a = p^m D`. The class of `D` in `Pic⁰(C_{n,K̄})[p^m]` is determined by `v`, which gives
`e n m v = ι(Σ D)` (J. S. Milne, *Étale cohomology*, Princeton, 1980, III.4.11;
`JacobianData.abel_jacobi`); `e` is bijective by Kummer theory. `galois`, `cast` and `push` are
the naturality of Shapiro and Kummer theory (`hcyc` for the twist), and `θT`, `θ`, `deck` come
from `θT : Δ^ab ⊗ ℤ_p ≅ T_pJ_X` (S. Lang, *Abelian varieties*, Interscience, 1959, Chapter VI,
Theorem 3), under which `Δ/Δ_n = Gal(K̄ · F_n/K̄ · F)` is the deck group `J_X[p^n]` of
`C_{n,K̄}/X_{K̄}`.

needs further decomposition -/
theorem exists_deckComparison_isGlobalKummerPair (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (π : GK K F →* G) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hs : ∀ g, s.toHom (toDescended ρ (π.comp (pi1Res K F)) hπ (f g)) =
      SemidirectProduct.inr (π g))
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n)) :
    ∃ ζ : ℕ → Ω F, (∀ m, IsPrimitiveRoot (ζ m) (p ^ m)) ∧ (∀ m, ζ (m + 1) ^ p = ζ m) ∧
      ∃ 𝒟 : DeckComparison 𝒞 s χ hρ hχ hq (toDescended ρ (π.comp (pi1Res K F)) hπ) ι,
        ∀ (n m : ℕ) (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V),
          IsGlobalKummerPair 𝒞 s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ ι
            hE ζ n m (hq n) v (𝒟.e n m v) := by
  obtain ⟨ζ, hζ, hζp, 𝒟, h𝒟⟩ := exists_deckComparison_eq_of_isGlobalKummerPair 𝒞 s χ hF hg hcont
    hres hab π hπ hs hcyc hρ hχ hq ι hE
  refine ⟨ζ, hζ, hζp, 𝒟, fun n m v ↦ ?_⟩
  obtain ⟨x, hx⟩ := IsGlobalKummerPair.exists_partner 𝒞 s χ hF hg hcont hres hab π hπ hs hcyc hρ
    hχ hq ι hE ζ (hζ m) n v
  rwa [h𝒟 n m v x hx]

/-- **The comparisons at the levels `T_{b,n}` are Shapiro's lemma followed by Kummer theory**
(draft §5, splitglobal.tex l.174–183; splitlocal.tex l.21–74), in the setting of
`exists_deckComparison_localLevelComparisonZ`, for a compatible system `ζ` of primitive `p^m`-th
roots of unity. There is `θ : T = Δ^ab ≃ T_pJ(Ω)` such that `L = θ⁻¹(L')` and `W = θ⁻¹(W')` are
stable under `Γ_v`, and, for every `b` and all choices of `Z_n`, `C_n` and of the Jacobians,
isomorphisms `φ_n : C_{n,k} ≅ C_n` and comparisons `eZ` at the levels `T_{b,n}`
(`LocalLevelComparisonZ`) such that `eZ n m u = x` for every local Kummer pair `(u, x)`
(`IsLocalKummerPair`) along `g : J_n(K̄) → J_n(k̄) = J_{n,k}(k̄) → J_{C_n}(k̄) → J'_n(k̄)` (along
`ι_K = ι_v ∘ ι⁻¹`, `φ_n` and the norm along `C_n → Z_n`).

Proof sketch. Let `θ` be `θT : Δ^ab ⊗ ℤ_p ≅ T_pJ_X` (S. Lang, *Abelian varieties*,
Interscience, 1959, Chapter VI, Theorem 3) followed by `T_pJ_X(K̄) → T_pJ_{X_k}(Ω)` along `ι_K`
and an embedding `k̄ → Ω`; it is equivariant for `G_k`, so `L` and `W` are `Γ_v`-stable since `L'`
and `W'` are Galois stable. `φ_n` comes from `CoverTower.existsUnique_localCoverIso` and `isoC n`.
Under `θ`, the deck action of `T/p^n` on `C_{n,k̄}` through `φ_n` is the action of `J[p^n](Ω)` on
the local cover, so `A = Δ_H/Δ_n` for the stabilizer `Δ_H` of the origin of `T_{b,n}` is the
group with `Z_{n,k̄} = C_{n,k̄}/A`, and `B_H ⊗_{K̄} k̄` is the function field of `Z_{n,k̄}`, with
the norm of divisors along `C_n → Z_n` corresponding to `N` and the Jacobian norm. Shapiro identifies
`V(T_{b,n}, m)` with `Hom(Δ_H, ℤ/p^m)`, and Kummer theory on `Z_{n,k̄}` (J. S. Milne, *Étale
cohomology*, Princeton, 1980, III.4.11), transported from `B_H` along `K̄ → k̄`, gives
`eZ : V(T_{b,n}, m) ≃ J'_n[p^m](k̄)` sending local Kummer pairs to partners. `galoisZ` and `castZ`
are the naturality of Shapiro and Kummer theory; for `pushPull`, the translations of `T_{b,n}`
act through the deck transformations of `Z_n` (up to inversion, which does not change the sum
over `W`), so `N_W = Σ_{w ∈ W} [p^{b-1} w] = |W| − |W| E`, and `|W| E` is the base change of
`smallE` since `L'` and `W'` are Galois stable (`exists_smallE_descent`).

needs further decomposition -/
theorem exists_localLevelComparisonZ_isLocalKummerPair (hF : IsCurveFunctionField K F)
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
    ∃ (θ : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+
        tate (𝒞.𝒥X.baseChange k) Ωv p)
      (hL : IsImageStable (ρ.comp ιG)
        (tatePreimage θ (connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p).toAddSubgroup))
      (hW : IsImageStable (ρ.comp ιG) (tatePreimage θ W'.toAddSubgroup)),
      ∀ (b : ℕ) (qZ : ∀ n : ℕ, ZQuotient (𝒞.𝒥X.baseChange k) z 𝒢 Ωv hV p b n)
        (𝒥Z : ∀ n : ℕ, (qZ n).curve.AbelJacobiSystem) (Cn : ℕ → SmoothProjCurve k)
        (isoC : ∀ n : ℕ, (Cn n).toOver ≅ cover (𝒞.𝒥X.baseChange k) z (p ^ n))
        (𝒥C : ∀ n : ℕ, (Cn n).AbelJacobiSystem)
        [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ localLevel (ρ.comp ιG) p hL b n)]
        [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ gammaSubgroup (ρ.comp ιG)
          (bnwSubgroup p (tatePreimage θ (connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p).toAddSubgroup)
            (tatePreimage θ W'.toAddSubgroup) b n) (isImageStable_bnwSubgroup hL hW b n))]
        (hH : ∀ n : ℕ, IsOpen (localLevel (ρ.comp ιG) p hL b n : Set (Gamma (ρ.comp ιG)))),
        ∃ (φ : ∀ n : ℕ, ((𝒞.C n).baseChangeCurve k).toOver ≅ (Cn n).toOver)
          (ℰ : LocalLevelComparisonZ (s.comap ιG hιc) (χ.comp ιG) hW (hρ.comp hιc) (hχ.comp hιc)
            hH W' qZ 𝒥Z),
          ∀ (n m : ℕ)
            (u : (levelEdgeCoeffs p (s.comap ιG hιc) (χ.comp ιG) (localLevel (ρ.comp ιG) p hL b n)
              m (hρ.comp hιc) (hχ.comp hιc) (hH n)).V)
            (x : TateModuleLevel p ((ofTC (𝒥Z n).J).Point (k̄ k)) m),
            IsLocalKummerPair 𝒞 s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ ι
              hE ιG hιc hL b ζ n m (hH n)
              ((AbelianVariety.pointHom ((𝒥C n).pushforward (𝒥Z n) ((isoC n).hom ≫ (qZ n).π))
                (k̄ k)).comp (globalToLocalPoint 𝒞 k (ιv.comp ι.symm.toAlgHom) n (φ n) (𝒥C n)))
              u x →
            ℰ.eZ n m u = x := by
  obtain ⟨θ, hθ⟩ := exists_localKummerGraph 𝒞 s χ hF hg hcont hres hab π hπ hs hcyc hρ hχ hq ι
    hE ιv ιG hιG hιc hz 𝒢 hV W' hW'L hL' hW' ζ hζ hζp
  obtain ⟨hL, hW, hrest⟩ :=
    hθ (tatePreimage θ (connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p).toAddSubgroup)
    (tatePreimage θ W'.toAddSubgroup) (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
  refine ⟨θ, hL, hW, fun b qZ 𝒥Z Cn isoC 𝒥C _ _ hH ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := hrest b qZ 𝒥Z Cn isoC 𝒥C hH
  choose e he hgal hpp using hφ
  have hζ1 (m : ℕ) : ζ m ^ p ^ m = 1 := (hζ m).pow_eq_one
  have hadd (n m : ℕ) (u u') : e n m (u + u') = e n m u + e n m u' :=
    (he n m _ _).mp (IsLocalKummerPair.add (hζ := hζ1 m) (h := (he n m u _).mpr rfl)
      (h' := (he n m u' _).mpr rfl))
  refine ⟨φ,
    { eZ := fun n m ↦ { toEquiv := e n m, map_add' := hadd n m }
      galoisZ := fun n m y v ↦ hgal n m y v
      castZ := fun n m m' h v ↦ ?_
      pushPull := fun n m v ↦ hpp n m v }, fun n m u x hux ↦ (he n m u x).mp hux⟩
  obtain ⟨y, hy, hR⟩ := IsLocalKummerPair.cast (hζp := hζp) (hζ := hζ1 m) (hm := h)
    (h := (he n m' v _).mpr rfl)
  change ((e n m _ : _) : (ofTC (𝒥Z n).J).Point (k̄ k)) = _
  rw [(he n m _ y).mp hR, hy]
  rfl

/-- **The global comparison with the deck action and the local comparisons at the levels
`T_{b,n}`** (draft §5, splitglobal.tex l.132–154 and l.174–183), in the setting of
`exists_deckComparison_localLevelComparison`. There are a `DeckComparison` `𝒟` for
`r = toDescended` and an isomorphism `θ : T = Δ^ab ≃ T_pJ(Ω)` such that the preimages
`L = θ⁻¹(L')` and `W = θ⁻¹(W')` are stable under `Γ_v`, and, for every `b` and all choices of
`Z_n`, `C_n` and of the Jacobians, isomorphisms `φ_n : C_{n,k} ≅ C_n` over `k` and comparisons
`eZ` at the levels `T_{b,n}` (`LocalLevelComparisonZ`) such that `π_{n,*}` is the Jacobian norm
along `C_n → Z_n` against the transport of `e` of `𝒟`: for `v ∈ H¹(Δ, ℤ/p^m[T/p^n](1))` of `Π`,
`eZ n m (π_{n,*} (res v))` is the norm of the image of `e n m v` under
`J_n(K̄) → J_n(k̄) = J_{n,k}(k̄) → J_{C_n}(k̄)` (along `ι_K = ι_v ∘ ι⁻¹` and `φ_n`).

This is what remains of `exists_deckComparison_localLevelComparison` after the comparison `eC` at
the level `T/p^n` is defined as that transport. Restriction from `Π` to `Π_v` is a bijection on
`H¹(Δ, ℤ/p^m[T/p^n](1))` (`levelEdgeCoeffsRes_bijective`), and so is the transport on `p^m`-torsion
(`levelMap_globalToLocalPoint_bijective`). The equivariance and the reductions of `eC` follow
from those of `e` (`globalToLocalPoint_map`).

Proof. `e` of `𝒟` and `eZ` are both Shapiro's lemma followed by Kummer theory, expressed by Kummer
pairs (`IsGlobalKummerPair`, `IsLocalKummerPair`). `exists_deckComparison_isGlobalKummerPair`
gives `𝒟` with `e n m v` the global partner of `v`, and
`exists_localLevelComparisonZ_isLocalKummerPair` gives `θ`, `φ_n` and `eZ` sending local pairs to
partners. `IsGlobalKummerPair.push` turns the global pair `(v, e n m v)` into the local pair
`(π_{n,*}(res v), π_{n,*}(φ_n(ι_K(e n m v))))`: "the coefficient map `π_{n,*}` corresponds to norm
on the geometric middle group by trace in Shapiro" (l.176–177). -/
theorem exists_deckComparison_localLevelComparisonZ (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (π : GK K F →* G) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hs : ∀ g, s.toHom (toDescended ρ (π.comp (pi1Res K F)) hπ (f g)) =
      SemidirectProduct.inr (π g))
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (ι : Kbar K F ≃ₐ[K] k̄ K)
    {k : Type} [Field k] [CharZero k] [Algebra K k] (ιv : Kbar K F →ₐ[K] k̄ k)
    (ιG : Field.absoluteGaloisGroup k →* G)
    (hιG : ιG = π.comp (Standard.decompHom ιv).toMonoidHom) (hιc : Continuous ιG)
    {z : (𝒞.X.baseChangeCurve k).Point k}
    (hz : ∀ n, ∃ z' : ((𝒞.C n).baseChangeCurve k).Point k,
      z' ≫ (baseChangeOver k k).map ((baseChangeOver K k).map (𝒞.π n)) = z)
    {O : ValuationSubring k} (𝒢 : GoodModels (𝒞.𝒥X.baseChange k) z O)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {V : ValuationSubring Ω}
    (hV : V.comap (algebraMap k Ω) = O)
    (W' : Submodule ℤ_[p] (tate (𝒞.𝒥X.baseChange k) Ω p))
    (hW'L : W' ≤ connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p)
    (hL' : ∀ σ : Ω ≃ₐ[k] Ω, ∀ t ∈ connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p,
      galoisTate (𝒞.𝒥X.baseChange k) p σ t ∈ connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p)
    (hW' : ∀ σ : Ω ≃ₐ[k] Ω, ∀ w ∈ W', galoisTate (𝒞.𝒥X.baseChange k) p σ w ∈ W') :
    ∃ (𝒟 : DeckComparison 𝒞 s χ hρ hχ hq (toDescended ρ (π.comp (pi1Res K F)) hπ) ι)
      (θ : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+
        tate (𝒞.𝒥X.baseChange k) Ω p)
      (hL : IsImageStable (ρ.comp ιG)
        (tatePreimage θ (connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p).toAddSubgroup))
      (hW : IsImageStable (ρ.comp ιG) (tatePreimage θ W'.toAddSubgroup)),
      ∀ (b : ℕ) (qZ : ∀ n : ℕ, ZQuotient (𝒞.𝒥X.baseChange k) z 𝒢 Ω hV p b n)
        (𝒥Z : ∀ n : ℕ, (qZ n).curve.AbelJacobiSystem) (Cn : ℕ → SmoothProjCurve k)
        (isoC : ∀ n : ℕ, (Cn n).toOver ≅ cover (𝒞.𝒥X.baseChange k) z (p ^ n))
        (𝒥C : ∀ n : ℕ, (Cn n).AbelJacobiSystem)
        [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ gammaLevel (ρ.comp ιG) (p ^ n))]
        [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ localLevel (ρ.comp ιG) p hL b n)]
        [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ gammaSubgroup (ρ.comp ιG)
          (bnwSubgroup p (tatePreimage θ (connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p).toAddSubgroup)
            (tatePreimage θ W'.toAddSubgroup) b n) (isImageStable_bnwSubgroup hL hW b n))]
        (hqv : ∀ n : ℕ, IsOpen (gammaLevel (ρ.comp ιG) (p ^ n) : Set (Gamma (ρ.comp ιG))))
        (hH : ∀ n : ℕ, IsOpen (localLevel (ρ.comp ιG) p hL b n : Set (Gamma (ρ.comp ιG)))),
        ∃ (φ : ∀ n : ℕ, ((𝒞.C n).baseChangeCurve k).toOver ≅ (Cn n).toOver)
          (ℰ : LocalLevelComparisonZ (s.comap ιG hιc) (χ.comp ιG) hW (hρ.comp hιc) (hχ.comp hιc)
            hH W' qZ 𝒥Z),
          ∀ (n m : ℕ) (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V),
            ℰ.eZ n m ((levelEdgeCoeffsPush p (s.comap ιG hιc) (χ.comp ιG) m
              (gammaLevel_le_localLevel hL b n) (hρ.comp hιc) (hχ.comp hιc) (hqv n) (hH n)).u
                (levelEdgeCoeffsRes ιG hιc p s χ (p ^ n) m hρ hχ (hq n) (hqv n) v)) =
              TateModule.levelMap (AbelianVariety.pointHom
                ((𝒥C n).pushforward (𝒥Z n) ((isoC n).hom ≫ (qZ n).π)) (k̄ k)) m
                (TateModule.levelMap (globalToLocalPoint 𝒞 k (ιv.comp ι.symm.toAlgHom) n (φ n)
                  (𝒥C n)) m (𝒟.e n m v)) := by
  have hE (n : ℕ) : IsCurveFunctionField K (coverField f p n) :=
    isCurveFunctionField_coverField hF f hcont hres p n fun g h ↦ hab g h n
  obtain ⟨ζ, hζ, hζp, 𝒟, h𝒟⟩ := exists_deckComparison_isGlobalKummerPair 𝒞 s χ hF hg hcont hres
    hab π hπ hs hcyc hρ hχ hq ι hE
  obtain ⟨θ, hL, hW, H⟩ := exists_localLevelComparisonZ_isLocalKummerPair 𝒞 s χ hF hg hcont hres
    hab π hπ hs hcyc hρ hχ hq ι hE ιv ιG hιG hιc hz 𝒢 hV W' hW'L hL' hW' ζ hζ hζp
  refine ⟨𝒟, θ, hL, hW, fun b qZ 𝒥Z Cn isoC 𝒥C _ _ _ hqv hH ↦ ?_⟩
  obtain ⟨φ, ℰ, hℰ⟩ := H b qZ 𝒥Z Cn isoC 𝒥C hH
  exact ⟨φ, ℰ, fun n m v ↦ hℰ n m _ _ (IsGlobalKummerPair.push 𝒞 s χ hF hcont hres hab hρ hχ hq
    ι hE ιG hιc hL b n m (hqv n) (hH n) ζ (hζ m) v _ (h𝒟 n m v) _ _ rfl)⟩

/-- **The global comparison with the deck action and compatible local comparisons exist** (draft
§5, splitglobal.tex l.132–154 and l.174–183). Let `F/K` be a curve function field of genus at
least two in characteristic zero, `f` a splitting of the geometrically pro-`p` abelian quotient
of `π₁(X)` with tower `𝒞`, and `π : G_K → G` a homomorphism through which the outer action of
`π₁(X)` on `Δ` descends to `ρ`, with `s` the splitting of `f` and `χ ∘ π` the cyclotomic
character. Let `k` be a field of characteristic zero over `K` with an embedding `ι_v : K̄ → k̄`,
and `ι_G = π ∘ decompHom ι_v : G_k → G`, so that the local group is `Π_v = OuterPullback (ρ ∘ ι_G)`
with the splitting `s.comap ι_G _`. Let `z ∈ X(k)` lift to `C_n(k)` for every `n` (the hypothesis
`hloc` of `metrotower`, here for `X_k` and `C_{n,k}`), take good models `𝒢` of `J_{X_k}` at `z`,
and an algebraically closed `Ω` with a valuation ring `V` over `O`. Let `W' ⊆ L' ⊆ T_pJ(Ω)`, where
`L'` is the connected part, both stable under `Aut(Ω/k)`.

Then there are a `DeckComparison` `𝒟` for `r = toDescended` and subgroups `W ≤ L` of `Δ^ab`,
stable under `Γ_v`, such that for every `b` and all choices of `Z_n`, `C_n` and of the Jacobians
there is a `LocalLevelComparison` for the levels `T_{b,n}` given by `L` and `W` which is compatible
with `𝒟` along `ι_K = ι_v ∘ ι⁻¹ : K̄ → k̄`. `L` and `W` come before `b`, since the coordinates of
Prop. 4.4 adapted to `(L, W)`, and with them `b₀`, are fixed before `b` (l.493–497).

The hypothesis `2 ≤ genus K F` is a simplification (#1345). With it the centre of `Δ` is trivial
(`center_geomProP_eq_bot`), so `incl : Δ → OuterPullback ρ` is injective and `incl Δ ∩ H` is the
geometric fundamental group of `C_n` and `Z_n`. Without it the statement still holds, vacuously in
genus at most one: there `Δ` is abelian, so `incl` is trivial while `Δ^ab ≠ 0` in genus one, and
no `AbelianSplitting ρ` exists (`AbelianSplitting.comp_incl`).

The global comparison is produced here rather than given. `LevelComparison` determines `e` only up
to automorphisms that commute with the Galois action and the norms between the levels, and such an
automorphism need not preserve the kernels of the norms `J_{C_n} → J'_n` that the local `push`
requires. Producing both together avoids this: both are Shapiro's lemma and Kummer theory.

Proof sketch. For `𝒟` (l.143–150): `θT : Δ^ab ⊗ ℤ_p ≅ T_pJ_X` as `G_K`-modules (S. Lang,
*Abelian varieties*, Interscience, 1959, Chapter VI, Theorem 3; J.-P. Serre, *Algebraic groups and
class fields*, Springer, 1988, Chapter VI, Proposition 9). Modulo `p^n` it identifies the deck
group `Δ/Δ_n = T/p^n` of `C_{n,K̄}/X_{K̄}` with `J_X[p^n]`, which gives `θ`. Shapiro identifies
`V_{n,m}` with `H¹(Δ ∩ H_n, μ_{p^m})`, and Kummer theory on `C_{n,K̄}` identifies that with
`J_n[p^m]` (J. S. Milne, *Étale cohomology*, Princeton, 1980, III.4.11). Translation by `t` is
conjugation by a lift of `t` in `Δ`, which there is the deck transformation `τ_n(θ t)` or its
inverse, depending on the conventions (`deck`). By `CoverTower.existsUnique_localCoverIso`,
`C_{n,k}` is the local cover `X_k ×_{J,[p^n]} J` at `z`, compatibly in `n`
(`CoverTower.localCoverIso_comp`); with `isoC n` this gives `φ_n : C_{n,k} ≅ C_n`. The geometric
fundamental group of `X_k` at `z`, with its `G_k`-action given by the lifts of `z`, is `Δ` with the
action through `Π_v` and `s`. Its abelianization is `T_pJ(Ω)` (#739 for `X_k`), which gives `θ` of
the local comparison, and `L`, `W` are the preimages of `L'`, `W'`.
* `eC` is the transport of `e` of `𝒟` along the restriction (a bijection, since
  `Γ_v/T^{p^n} = Γ/T^{p^n}` and `Δ` is the same group) and along `φ_n`. It is equivariant for
  `Π_v`, since `ι_K ∘ ι σ ι⁻¹ = g ∘ ι_K` for `σ = decompHom ι_v g`. It is again Shapiro and Kummer
  theory, now on `C_{n,k̄}`, since both commute with the base change `K̄ → k̄`.
* For `eZ`, Shapiro identifies `V_{n,m}` at the level `T_{b,n}` with `H¹(Δ ∩ H, μ_{p^m})` for the
  stabilizer `H` of the origin of `T_{b,n}`, which is the geometric fundamental group of `Z_n`
  (splitlocal.tex l.21–60), and Kummer theory gives `J'_n[p^m]`.
* `push` holds since under Shapiro the pushforward is corestriction, the sum over the fibres, which
  under Kummer theory is the norm along `C_n → Z_n`.
* The translations of `T_{b,n}` act through the deck transformations of `Z_n` (up to inversion,
  which does not change the sum over `W`). So `N_W` is `Σ_{w ∈ W} [p^{b-1} w] = |W| − |W| E`, and
  `|W| E` is the base change of `smallE` since `L'` and `W'` are Galois stable
  (`exists_smallE_descent`). -/
theorem exists_deckComparison_localLevelComparison (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (π : GK K F →* G) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hs : ∀ g, s.toHom (toDescended ρ (π.comp (pi1Res K F)) hπ (f g)) =
      SemidirectProduct.inr (π g))
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (ι : Kbar K F ≃ₐ[K] k̄ K)
    {k : Type} [Field k] [CharZero k] [Algebra K k] (ιv : Kbar K F →ₐ[K] k̄ k)
    (ιG : Field.absoluteGaloisGroup k →* G)
    (hιG : ιG = π.comp (Standard.decompHom ιv).toMonoidHom) (hιc : Continuous ιG)
    {z : (𝒞.X.baseChangeCurve k).Point k}
    (hz : ∀ n, ∃ z' : ((𝒞.C n).baseChangeCurve k).Point k,
      z' ≫ (baseChangeOver k k).map ((baseChangeOver K k).map (𝒞.π n)) = z)
    {O : ValuationSubring k} (𝒢 : GoodModels (𝒞.𝒥X.baseChange k) z O)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {V : ValuationSubring Ω}
    (hV : V.comap (algebraMap k Ω) = O)
    (W' : Submodule ℤ_[p] (tate (𝒞.𝒥X.baseChange k) Ω p))
    (hW'L : W' ≤ connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p)
    (hL' : ∀ σ : Ω ≃ₐ[k] Ω, ∀ t ∈ connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p,
      galoisTate (𝒞.𝒥X.baseChange k) p σ t ∈ connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p)
    (hW' : ∀ σ : Ω ≃ₐ[k] Ω, ∀ w ∈ W', galoisTate (𝒞.𝒥X.baseChange k) p σ w ∈ W') :
    ∃ (𝒟 : DeckComparison 𝒞 s χ hρ hχ hq (toDescended ρ (π.comp (pi1Res K F)) hπ) ι)
      (L W : Subgroup (TopologicalAbelianization (GeomProP K F p)))
      (hL : IsImageStable (ρ.comp ιG) L) (hW : IsImageStable (ρ.comp ιG) W), W ≤ L ∧
      ∀ (b : ℕ) (qZ : ∀ n : ℕ, ZQuotient (𝒞.𝒥X.baseChange k) z 𝒢 Ω hV p b n)
        (𝒥Z : ∀ n : ℕ, (qZ n).curve.AbelJacobiSystem) (Cn : ℕ → SmoothProjCurve k)
        (isoC : ∀ n : ℕ, (Cn n).toOver ≅ cover (𝒞.𝒥X.baseChange k) z (p ^ n))
        (𝒥C : ∀ n : ℕ, (Cn n).AbelJacobiSystem)
        [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ gammaLevel (ρ.comp ιG) (p ^ n))]
        [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ localLevel (ρ.comp ιG) p hL b n)]
        [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ gammaSubgroup (ρ.comp ιG) (bnwSubgroup p L W b n)
          (isImageStable_bnwSubgroup hL hW b n))]
        (hqv : ∀ n : ℕ, IsOpen (gammaLevel (ρ.comp ιG) (p ^ n) : Set (Gamma (ρ.comp ιG))))
        (hH : ∀ n : ℕ, IsOpen (localLevel (ρ.comp ιG) p hL b n : Set (Gamma (ρ.comp ιG)))),
        ∃ ℒ : LocalLevelComparison (s.comap ιG hιc) (χ.comp ιG) hW (hρ.comp hιc) (hχ.comp hιc)
          hqv hH W' qZ 𝒥Z isoC 𝒥C,
          ℒ.IsCompatible 𝒟.toLevelComparison (ιv.comp ι.symm.toAlgHom) := by
  obtain ⟨𝒟, θ, hL, hW, H⟩ := exists_deckComparison_localLevelComparisonZ 𝒞 s χ hF hg hcont
    hres hab π hπ hs hcyc hρ hχ hq ι ιv ιG hιG hιc hz 𝒢 hV W' hW'L hL' hW'
  refine ⟨𝒟, _, _, hL, hW, fun t ht ↦ hW'L ht, ?_⟩
  intro b qZ 𝒥Z Cn isoC 𝒥C _ _ _ hqv hH
  obtain ⟨φ, ℰ, hpush⟩ := H b qZ 𝒥Z Cn isoC 𝒥C hqv hH
  have hres := fun n m ↦ levelEdgeCoeffsRes_bijective ιG hιc p s χ (p ^ n) m hρ hχ (hq n) (hqv n)
  let R := fun n m ↦ AddEquiv.ofBijective _ (hres n m)
  let P := fun n m ↦ AddEquiv.ofBijective _
    (levelMap_globalToLocalPoint_bijective 𝒞 (ιv.comp ι.symm.toAlgHom) n (φ n) (𝒥C n) m)
  have hR : ∀ n m v, (R n m).symm (levelEdgeCoeffsRes ιG hιc p s χ (p ^ n) m hρ hχ (hq n) (hqv n)
      v) = v := fun n m v ↦ (R n m).symm_apply_apply v
  refine ⟨⟨θ, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl,
    fun n m ↦ (R n m).symm.trans ((𝒟.e n m).trans (P n m)), ℰ.eZ, ?_, ℰ.galoisZ, ?_, ℰ.castZ,
    ?_, ℰ.pushPull⟩, fun n ↦ ⟨φ n, fun m v ↦ ?_⟩⟩
  · intro n m x v'
    obtain ⟨v, rfl⟩ := (hres n m).2 v'
    obtain ⟨y, hy⟩ := surjective_pi1Res hF
      (Standard.decompHom ιv (OuterPullback.proj (ρ.comp ιG) x))
    have hx : (QuotientGroup.mk (OuterPullback.comapHom ρ ιG hιc x) :
        OuterPullback ρ ⧸ geomKernel ρ) =
          QuotientGroup.mk (toDescended ρ (π.comp (pi1Res K F)) hπ y) := by
      rw [QuotientGroup.eq]
      change _ ∈ (OuterPullback.incl ρ).range
      rw [← OuterPullback.ker_proj, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one,
        OuterPullback.comapHom_apply, OuterPullback.proj_comap, proj_toDescended]
      subst hιG
      exact congrArg π hy.symm
    change P n m (𝒟.e n m ((R n m).symm ((QuotientGroup.mk x :
        OuterPullback (ρ.comp ιG) ⧸ geomKernel (ρ.comp ιG)) •
          levelEdgeCoeffsRes ιG hιc p s χ (p ^ n) m hρ hχ (hq n) (hqv n) v))) =
      TateModule.levelMap _ m (P n m (𝒟.e n m ((R n m).symm
        (levelEdgeCoeffsRes ιG hιc p s χ (p ^ n) m hρ hχ (hq n) (hqv n) v))))
    rw [← levelEdgeCoeffsRes_mk_smul, hR, hR, hx, 𝒟.galois, hy]
    refine Subtype.ext (globalToLocalPoint_map 𝒞 _ n (φ n) (𝒥C n) _ _ ?_ _)
    ext a
    simp [AlgEquiv.autCongr_apply, Standard.decompHom_spec]
    rfl
  · intro n m m' h v'
    obtain ⟨v, rfl⟩ := (hres n m').2 v'
    change (P n m (𝒟.e n m ((R n m).symm ((levelEdgeCoeffsCast p (s.comap ιG hιc) (χ.comp ιG)
        (gammaLevel (ρ.comp ιG) (p ^ n)) (hρ.comp hιc) (hχ.comp hιc) (hqv n) h).u
          (levelEdgeCoeffsRes ιG hιc p s χ (p ^ n) m' hρ hχ (hq n) (hqv n) v)))) :
        (ofTC (𝒥C n).J).Point (k̄ k)) =
      p ^ (m' - m) • (P n m' (𝒟.e n m' ((R n m').symm
        (levelEdgeCoeffsRes ιG hιc p s χ (p ^ n) m' hρ hχ (hq n) (hqv n) v))) :
        (ofTC (𝒥C n).J).Point (k̄ k))
    rw [← levelEdgeCoeffsRes_cast, hR, hR]
    change globalToLocalPoint 𝒞 k _ n (φ n) (𝒥C n) (𝒟.e n m _ : (ofTC (𝒞.𝒥 n).J).Point (k̄ K)) =
      p ^ (m' - m) • globalToLocalPoint 𝒞 k _ n (φ n) (𝒥C n) (𝒟.e n m' v : _)
    rw [𝒟.cast, map_nsmul]
  · intro n m v'
    obtain ⟨v, rfl⟩ := (hres n m).2 v'
    refine (hpush n m v).trans ?_
    change _ = TateModule.levelMap _ m (P n m (𝒟.e n m ((R n m).symm
      (levelEdgeCoeffsRes ιG hιc p s χ (p ^ n) m hρ hχ (hq n) (hqv n) v))))
    rw [hR]
    rfl
  · change P n m (𝒟.e n m ((R n m).symm
      (levelEdgeCoeffsRes ιG hιc p s χ (p ^ n) m hρ hχ (hq n) (hqv n) v))) = _
    rw [hR]
    rfl

end Existence

end SectionConjecture

end
