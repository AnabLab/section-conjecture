import SectionConjecture.PartI.KummerCost
import SectionConjecture.PartI.RetainedComparison
import SectionConjecture.PartI.MetroClassesTateNaturality
import SectionConjecture.PartI.MetroClassesUnramified
import SectionConjecture.PartI.SplitRankGamma

/-!
# Lemma 5.3: the Kummer cost of the classes `c_{n,x}`

Draft §5, Lemma 5.3 (`lem:kcost`, `splitglobal.tex` l.471–498), for the classes of the draft:
`M_n^new = gammaNewLayer ρ p n` (#1043), and `Φ(x) = c_{n,x} ∈ H¹(Gal(K̄/K), T_pJ_n)` the class of
the system `pairClassSystem … x as c` of edge classes (#930, #996).

* `finsum_eq_zero_of_mem_gammaNewLayer`, `pairClassSystem_mem`: for `x ∈ M_n^new` the coefficients
  of `x` sum to zero, so `pairClassSystem … x as c` is a compatible system.
* `IsTateSystemClass.zero`, `IsTateSystemClass.nsmul`: Tate classes of systems are additive.
* `globalTateRepHom_comp`: `T_p` of a composite.
* `DeckComparison.retained_isTateClass`: **`i_{n,*} a_{n,*} c_{n,x} = |T_n| c_{n,x}`** for
  `x ∈ M_n^new`. This is l.454–466 ("`R_ℋ·x` is an eigenvector of `E_n` with eigenvalue
  `|T_n|`") on the classes. Proof:
  - translation by `retainedNum` multiplies the system of `x` by `|T_n|` (K1b,
    `retainedEdge_pairClassSystem`);
  - under the comparison it is the point map of `a_n ≫ i_n` (K1c,
    `DeckComparison.e_retainedEdgeCoeffs`);
  - so `(a_n ≫ i_n)_* c_{n,x}` is a Tate class of `|T_n|` times the system
    (`IsTateSystemClass.map`, #1046), and so is `|T_n| c_{n,x}`;
  - a system has only one class (`LevelComparison.existsUnique_isTateClass`, #996).
* `kcost`: **Lemma 5.3.** Let `N_n ⊆ M_n^new` be the `x` whose class `c_{n,x}` localizes into the
  integral Kummer image of `J_n(K_σ)`. Then `M_n^new / N_n` is torsion-free and its rank is at most
  `δ_p(F_n/K)`, for every chart of `F_n`. This is the general form
  `finrank_le_finrank_kummerLocus_add_defect` (#1051) with:
  - `N = |T_n|` from `retained_isTateClass`;
  - `c_{n,x}` unramified outside `S` (`IsTateClass.mem_unramifiedOutside`, #1068);
  - rank–nullity for `M_n^new / N_n`.

The map `x ↦ c_{n,x}` is taken as a `ℤ_p`-linear map `Φ` on `M_n^new` with `IsTateClass (Φ x)`
for every `x`: the draft's "extend linearly" (l.448–450). This is the form F0 uses
(`defect_lower_bound_of_smul_mem` on `M = M_n^new`).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety
  Module Standard Standard.KummerNaturality Foundations.HochschildSerre PartI
open TauCeti.ContinuousCohomology (coeffMap)
open scoped Semidirect

/-! ### The new layer has augmentation zero -/

section NewLayer

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {p : ℕ} [Fact p.Prime]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
open scoped Classical in
/-- The pushforward `ℤ_p[Γ/H] → ℤ_p[Γ/H']` preserves the sum of the coefficients. -/
theorem finsum_gammaPush {H H' : Subgroup (Gamma ρ)} (h : H ≤ H') [Finite (Gamma ρ ⧸ H)]
    [Finite (Gamma ρ ⧸ H')] (φ : Gamma ρ ⧸ H → ℤ_[p]) :
    ∑ᶠ y, (gammaPush p h).hom.toContinuousLinearMap φ y = ∑ᶠ x, φ x := by
  let := Fintype.ofFinite (Gamma ρ ⧸ H)
  let := Fintype.ofFinite (Gamma ρ ⧸ H')
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.sum_congr rfl fun y _ ↦ gammaPush_apply_eq p h φ y, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_ite_eq]
  simp

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **The coefficients of a new vector sum to zero**: the sum is that of its pushforward to the
level `p^{n-1}`, which is zero. -/
theorem finsum_eq_zero_of_mem_gammaNewLayer {n : ℕ}
    [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]
    {x : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p]} (hx : x ∈ gammaNewLayer ρ p n) :
    ∑ᶠ y, x y = 0 := by
  rw [← finsum_gammaPush (gammaLevel_le_of_dvd (ρ := ρ) (pow_dvd_pow p (Nat.sub_le n 1))) x]
  have h0 : (gammaPush p (gammaLevel_le_of_dvd (ρ := ρ)
      (pow_dvd_pow p (Nat.sub_le n 1)))).hom.toContinuousLinearMap x = 0 := hx
  rw [h0]
  exact (finsum_congr fun _ ↦ rfl).trans finsum_zero

end NewLayer

/-! ### Tate classes of systems are additive -/

section System

variable {Γ Q : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {R : Type} [CommRing R] [TopologicalSpace R] {g : Γ →ₜ* Q}
  {V : ℕ → Type} [∀ m, AddCommGroup (V m)] [∀ m, TopologicalSpace (V m)]
  [∀ m, DiscreteTopology (V m)] [∀ m, DistribMulAction Q (V m)] [∀ m, ContinuousSMul Q (V m)]
  {T : TopRep.{0} R Γ} {hT : Continuous fun q : Γ × T ↦ T.ρ q.1 q.2} {M : ℕ → Type}
  [∀ m, AddCommGroup (M m)] {e : ∀ m, V m ≃+ M m} {red : ∀ m, T →+ M m}

/-- `0` is the Tate class of the zero system. -/
theorem IsTateSystemClass.zero : IsTateSystemClass g hT e red 0 0 := by
  refine ⟨0, map_zero _, fun m ↦ ⟨0, ?_, fun σ ↦ ?_⟩⟩
  · rw [map_zero, Pi.zero_apply, map_zero]
  · exact (map_zero (e m)).trans (map_zero (red m)).symm

/-- Multiples of a Tate class are Tate classes of the multiples of the system. -/
theorem IsTateSystemClass.nsmul {c : continuousCohomology 1 T}
    {y : ∀ m, continuousCohomology 1 (ofDiscreteModule ℤ Q (V m))}
    (h : IsTateSystemClass g hT e red c y) (N : ℕ) :
    IsTateSystemClass g hT e red (N • c) (N • y) := by
  induction N with
  | zero =>
    rw [zero_nsmul, zero_nsmul]
    exact IsTateSystemClass.zero
  | succ N ih =>
    rw [succ_nsmul, succ_nsmul]
    exact ih.add h

end System

/-! ### `T_p` of a composite -/

section Functoriality

variable {k : Type} [Field k] (Kb : Type) [Field Kb] [Algebra k Kb] (p : ℕ) [Fact p.Prime]
  {A B C : AbelianVariety k}

/-- `T_p` of a composite is the composite of the maps of Tate modules. -/
theorem globalTateRepHom_comp [IsAlgClosure k Kb] (f : A ⟶ B) (g : B ⟶ C) :
    globalTateRepHom Kb p (f ≫ g) = globalTateRepHom Kb p f ≫ globalTateRepHom Kb p g := by
  refine TopRep.hom_ext (DFunLike.ext _ _ fun x ↦ TateModule.ext fun m ↦ Subtype.ext ?_)
  exact DFunLike.congr_fun (AbelianVariety.pointHom_comp f g Kb)
    (TateModule.proj m (x : TateModule p ((ofTC A).Point Kb)) : (ofTC A).Point Kb)

end Functoriality

/-! ### The classes `c_{n,x}` -/

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] {𝒞 : CoverTower f p}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} {s : AbelianSplitting ρ} {χ : G →* ℤ_[p]ˣ}
  [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  [T2Space (OuterPullback ρ)]

/-- **The system of `c_{n,x}` is compatible for `x ∈ M_n^new`** (draft §5, splitglobal.tex
l.156–160 and l.444–450): the coefficients of `x` sum to zero, so the specialization has
geometric degree zero (`resGeom_spec_eq_zero_geomProP`), and `Δ` has trivial centre
(`center_geomProP_eq_bot`). -/
theorem pairClassSystem_mem (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ) (hχ : Continuous χ) {n : ℕ}
    (hq : IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (U : OpenNormalSubgroup (Gamma ρ))
    (hU : U.toSubgroup ≤ gammaLevel ρ (p ^ n)) {x : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p]}
    (hx : x ∈ gammaNewLayer ρ p n) (as : List (TopologicalAbelianization (GeomProP K F p)))
    (c : metroCohomology p s χ) :
    pairClassSystem p s χ (p ^ n) hρ hχ hq U hU x as c ∈
      levelEdgeSystem p s χ (gammaLevel ρ (p ^ n)) hρ hχ hq :=
  metroClassSystem_mem p s χ (p ^ n) hρ hχ hq U hU x (center_geomProP_eq_bot hF hg p) _
    (resGeom_spec_eq_zero_geomProP p s χ hF (le_trans (by norm_num) hg) hρ (p ^ n) U hU x
      (finsum_eq_zero_of_mem_gammaNewLayer hx) _)

variable [T2Space G] {hρ : Continuous ρ} {hχ : Continuous χ}
  {hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))}
  {π : GK K F →* G} {hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p}
  {ι : Kbar K F ≃ₐ[K] AlgebraicClosure K}

omit [CharZero K] [CharZero F] in
/-- The reductions `T_pJ_n(K̄) → J_n[p^m](AlgebraicClosure K)` of `IsTateClass` commute with the
maps induced by a homomorphism of abelian varieties. -/
theorem levelMap_map_proj_globalTateRepHom {A B : AbelianVariety K} (h : A ⟶ B)
    (m : ℕ) (t : globalTateRep (ofTC A) (Kbar K F) p) :
    TateModule.levelMap (AbelianVariety.pointHom h (AlgebraicClosure K)) m
        (TateModule.levelMap ((ofTC A).map ι.toAlgHom) m (TateModule.proj m t)) =
      TateModule.levelMap ((ofTC B).map ι.toAlgHom) m
        (TateModule.proj m ((globalTateRepHom (Kbar K F) p h).hom t)) :=
  Subtype.ext (AbelianVariety.pointHom_map h ι.toAlgHom _)

namespace DeckComparison

variable (𝒟 : DeckComparison 𝒞 s χ hρ hχ hq (toDescended ρ (π.comp (pi1Res K F)) hπ) ι)

/-- **`i_{n,*} a_{n,*} c_{n,x} = |T_n| c_{n,x}` for `x ∈ M_n^new`** (draft §5, splitglobal.tex
l.143–150 and l.454–466: "`R_ℋ·x` is an eigenvector of `E_n` with eigenvalue `|T_n|`"). Let `F_n`
be the image of the retained endomorphism `E_n`, with `(i_n ∘ a_n)_{K̄} = E_n`, and let `as`
contain an element of each retained subgroup of `T/p^n`. If `c` is the class of the system of
`c_{n,x}`, then `T_p(a_n ≫ i_n)` maps `c` to `|T_n| c`.

Proof. Translation by `retainedNum` multiplies the system by `|T_n|` (K1b), and under the
comparison it is the point map of `a_n ≫ i_n` (K1c). So `T_p(a_n ≫ i_n)_* c` is a Tate class of
`|T_n|` times the system (`IsTateSystemClass.map`), as is `|T_n| c`. A system has only one class
(`LevelComparison.existsUnique_isTateClass`). -/
theorem retained_isTateClass (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hres : ∀ g, pi1Res K F (f g) = g) (hπc : Continuous π) (hπs : Function.Surjective π)
    (ℋ : Set (Submodule ℤ_[p] 𝒞.T))
    (hℋG : ∀ g, ∀ H ∈ ℋ, H.map (Standard.integralTateRep (ofTC 𝒞.𝒥X.J) p g) ∈ ℋ)
    (Fn : ℕ → AbelianVariety K) (a : ∀ n, (𝒞.𝒥 n).J ⟶ Fn n) (i : ∀ n, Fn n ⟶ (𝒞.𝒥 n).J)
    (hai : ∀ n, Hom.baseChange (a n ≫ i n) (AlgebraicClosure K) = End.toHom (𝒞.retainedEnd ℋ n))
    (n : ℕ) (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ (p ^ n))
    (as : List (TopologicalAbelianization (GeomProP K F p)))
    (has : ∀ S ∈ 𝒟.levelSet ℋ n, ∃ a ∈ as, (a : TLevel (GeomProP K F p) (p ^ n)) ∈ S)
    (c : metroCohomology p s χ) {x : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p]}
    (hx : x ∈ gammaNewLayer ρ p n)
    {cx : continuousCohomology 1 (globalTateRep (ofTC (𝒞.𝒥 n).J) (Kbar K F) p)}
    (hcx : 𝒟.toLevelComparison.IsTateClass ((toQuotientGeomKernel ρ).comp ⟨π, hπc⟩) n cx
      ⟨_, pairClassSystem_mem hF hg hρ hχ (hq n) U hU hx as c⟩) :
    coeffMap (globalTateRepHom (Kbar K F) p (i n)) 1
        (coeffMap (globalTateRepHom (Kbar K F) p (a n)) 1 cx) =
      (Nat.card (TLevel (GeomProP K F p) (p ^ n)) : ℤ_[p]) • cx := by
  have hr : Function.Surjective fun y ↦
      OuterPullback.proj ρ (toDescended ρ (π.comp (pi1Res K F)) hπ y) := by
    intro g
    obtain ⟨τ, rfl⟩ := hπs g
    exact ⟨f τ, show π (pi1Res K F (f τ)) = π τ by rw [hres]⟩
  set N := Nat.card (TLevel (GeomProP K F p) (p ^ n))
  set y : levelEdgeSystem p s χ (gammaLevel ρ (p ^ n)) hρ hχ (hq n) :=
    ⟨_, pairClassSystem_mem hF hg hρ hχ (hq n) U hU hx as c⟩
  set gK := (toQuotientGeomKernel ρ).comp ⟨π, hπc⟩
  -- The retained translation on the systems, and `T_p(a_n ≫ i_n)` on the classes.
  let u (m : ℕ) := retainedEdgeCoeffs p s χ n (𝒟.levelSet ℋ n)
    (𝒟.levelSet_stable hr ℋ hℋG n) m hρ hχ (hq n)
  let w (m : ℕ) := ofDiscreteModuleMap (u m).u.toIntLinearMap fun g v ↦ (u m).u_smul g v
  have h1 : 𝒟.toLevelComparison.IsTateClass gK n
      (coeffMap (globalTateRepHom (Kbar K F) p (a n ≫ i n)) 1 cx) (N • y) := by
    have hsys : (fun m ↦ ContinuousCohomology.map (ContinuousMonoidHom.id _) (w m) 1
          ((y : ∀ m, LevelEdgeH p s χ (gammaLevel ρ (p ^ n)) hρ hχ (hq n) m) m)) =
        ((N • y : levelEdgeSystem p s χ (gammaLevel ρ (p ^ n)) hρ hχ (hq n)) :
          ∀ m, LevelEdgeH p s χ (gammaLevel ρ (p ^ n)) hρ hχ (hq n) m) := by
      funext m
      refine (retainedEdge_pairClassSystem p s χ n (𝒟.levelSet ℋ n)
        (𝒟.levelSet_stable hr ℋ hℋG n) (center_geomProP_eq_bot hF hg p) hρ hχ (hq n) U hU as has
        x hx c ?_ m).trans (natCast_zsmul _ _)
      exact resGeom_spec_eq_zero_geomProP p s χ hF (le_trans (by norm_num) hg) hρ (p ^ n) U hU x
        (finsum_eq_zero_of_mem_gammaNewLayer hx) _
    unfold LevelComparison.IsTateClass
    rw [← hsys]
    refine IsTateSystemClass.map (g' := gK)
      (V' := fun m ↦ (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V)
      (ContinuousMonoidHom.id _) (ContinuousMonoidHom.id _) hcx (fun _ ↦ rfl)
      (continuous_globalTateRep _ _ p) (𝒟.e n)
      (fun m ↦ (TateModule.levelMap ((ofTC (𝒞.𝒥 n).J).map ι.toAlgHom) m).comp
        (TateModule.proj m))
      (globalTateRepHom (Kbar K F) p (a n ≫ i n))
      w (fun m t v hv ↦ ?_)
    change 𝒟.e n m ((u m).u v) = _
    rw [𝒟.e_retainedEdgeCoeffs hr ℋ hℋG Fn a i hai n m v, hv]
    exact levelMap_map_proj_globalTateRepHom (a n ≫ i n) m t
  have h2 : 𝒟.toLevelComparison.IsTateClass gK n (N • cx) (N • y) := hcx.nsmul N
  have h := (LevelComparison.existsUnique_isTateClass hres π hπc hπ 𝒟.toLevelComparison n
    (N • y)).unique h1 h2
  rw [globalTateRepHom_comp, ContinuousCohomology.coeffMap_comp, CategoryTheory.comp_apply] at h
  rw [h, Nat.cast_smul_eq_nsmul]

end DeckComparison

/-- **Lemma 5.3** (draft §5, `lem:kcost`, splitglobal.tex l.471–498). Let `F_n` be the image of
the retained endomorphism `E_n` of `J_n`, with `(i_n ∘ a_n)_{K̄} = E_n`. Let `as` contain an element
of each retained subgroup of `T/p^n`, and `Φ : M_n^new → H¹(Gal(K̄/K), T_pJ_n)` a `ℤ_p`-linear map
with `Φ(x) = c_{n,x}`, the class of the system `pairClassSystem … x as c`. Let `π : G_K → G` be
onto and trivial on the inertia outside `S`. For an embedding `σ : K → ℂ_p`, let
`N_n = {x ∈ M_n^new : loc_σ c_{n,x} ∈ κ(J_n(K_σ))}`. Then `M_n^new / N_n` is torsion-free, of rank
at most `δ_p(F_n/K)` (for any chart `O, u` of `F_n`).

Proof. By `DeckComparison.retained_isTateClass`, `i_{n,*} a_{n,*} Φ = |T_n| Φ` on `M_n^new`. The
classes `c_{n,x}` are unramified outside `S` (`IsTateClass.mem_unramifiedOutside`). The general
form (`finrank_le_finrank_kummerLocus_add_defect`, `isTorsionFree_quotient_kummerLocus_localField`)
for `M = M_n^new` gives the bound for `rank M_n^new − rank N_n`, which is the rank of
`M_n^new / N_n` by rank–nullity. -/
theorem kcost [NumberField K] (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hres : ∀ g, pi1Res K F (f g) = g) (hπc : Continuous π) (hπs : Function.Surjective π)
    (S : Finset ℕ) (hπS : ∀ τ ∈ ramKernel K (Kbar K F) (S : Set ℕ), π τ = 1)
    (𝒟 : DeckComparison 𝒞 s χ hρ hχ hq (toDescended ρ (π.comp (pi1Res K F)) hπ) ι)
    (ℋ : Set (Submodule ℤ_[p] 𝒞.T))
    (hℋG : ∀ g, ∀ H ∈ ℋ, H.map (Standard.integralTateRep (ofTC 𝒞.𝒥X.J) p g) ∈ ℋ)
    (Fn : ℕ → AbelianVariety K) (a : ∀ n, (𝒞.𝒥 n).J ⟶ Fn n) (i : ∀ n, Fn n ⟶ (𝒞.𝒥 n).J)
    (hai : ∀ n, Hom.baseChange (a n ≫ i n) (AlgebraicClosure K) = End.toHom (𝒞.retainedEnd ℋ n))
    (n : ℕ) (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ (p ^ n))
    (as : List (TopologicalAbelianization (GeomProP K F p)))
    (has : ∀ S ∈ 𝒟.levelSet ℋ n, ∃ a ∈ as, (a : TLevel (GeomProP K F p) (p ^ n)) ∈ S)
    (c : metroCohomology p s χ)
    (Φ : gammaNewLayer ρ p n →ₗ[ℤ_[p]]
      continuousCohomology 1 (globalTateRep (ofTC (𝒞.𝒥 n).J) (Kbar K F) p))
    (hΦ : ∀ x : gammaNewLayer ρ p n,
      𝒟.toLevelComparison.IsTateClass ((toQuotientGeomKernel ρ).comp ⟨π, hπc⟩) n (Φ x)
        ⟨_, pairClassSystem_mem hF hg hρ hχ (hq n) U hU x.2 as c⟩)
    (ιv : ∀ σ : K →+* ℂ_[p], Kbar K F →ₐ[K] AlgebraicClosure (localField p σ))
    (σ : K →+* ℂ_[p]) (O : AV.OriginChart (ofTC (Fn n))) (u : ∀ σ, O.Logarithm (EmbCp p σ)) :
    ∃ Nn : Submodule ℤ_[p] (gammaNewLayer ρ p n),
      (∀ x, x ∈ Nn ↔
        locTate (ιv σ) 1 (Φ x) ∈ kummerImage (ofTC (𝒞.𝒥 n).J) (localField p σ) p) ∧
      Module.IsTorsionFree ℤ_[p] (gammaNewLayer ρ p n ⧸ Nn) ∧
      (finrank ℤ_[p] (gammaNewLayer ρ p n ⧸ Nn) : ℤ) ≤ defect p (ofTC (Fn n)) O u := by
  have hN : (Nat.card (TLevel (GeomProP K F p) (p ^ n)) : ℤ_[p]) ≠ 0 := by
    have := finite_tLevel (ρ := ρ) (p ^ n)
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hunr (x : gammaNewLayer ρ p n) :
      Φ x ∈ unramifiedOutside p (ofTC (𝒞.𝒥 n).J) (Kbar K F) (S : Set ℕ) :=
    (hΦ x).mem_unramifiedOutside _ fun τ hτ ↦ by
      change toQuotientGeomKernel ρ (π τ) = 1
      rw [hπS τ hτ, map_one]
  have hret (x : gammaNewLayer ρ p n) (_ : x ∈ (⊤ : Submodule ℤ_[p] (gammaNewLayer ρ p n))) :=
    𝒟.retained_isTateClass hF hg hres hπc hπs ℋ hℋG Fn a i hai n U hU as has c x.2 (hΦ x)
  refine ⟨kummerLocus ⊤ Φ (ιv σ), fun x ↦ ?_, ?_, ?_⟩
  · rw [mem_kummerLocus]
    exact and_iff_right (Submodule.mem_top)
  · exact isTorsionFree_quotient_kummerLocus_localField ⊤ Φ σ (ιv σ)
  · have hb := finrank_le_finrank_kummerLocus_add_defect ⊤ Φ S ιv (a n) (i n) hunr hN hret σ O u
    have hq := Submodule.finrank_quotient_add_finrank (kummerLocus ⊤ Φ (ιv σ))
    rw [finrank_top] at hb
    omega

end SectionConjecture

end
