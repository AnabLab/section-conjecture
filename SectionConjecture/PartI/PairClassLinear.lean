import SectionConjecture.PartI.KummerCostClasses

/-!
# The classes `c_{n,x}` are linear in `x`

Draft §5, splitglobal.tex l.444–450: "Denote the integral edge of this specialization by `c_{n,x}`
and extend linearly to `x ∈ M_n = ℤ_p[T_n]`." For `x` in the new layer `M_n^new`
(`gammaNewLayer`), the system `pairClassSystem … x as c` of edge classes has exactly one class
`c_{n,x} ∈ H¹(Gal(K̄/K), T_pJ_n)` (#996). This file shows that `x ↦ c_{n,x}` is `ℤ_p`-linear
(`LevelComparison.exists_linearMap_isTateClass`). This is the map `Φ` that Lemma 5.3 (`kcost`)
and the functional `λ_n` of the final assembly take as input.

* `coeffMap_smul_id`, `coeffMap_nsmul_id`, `coeffMap_add_apply`, `coeffMap_smul_apply`: coefficient
  maps are linear in the morphism (TauCeti's `continuousCohomologyFunctor` is `R`-linear).
* `IsTateSystemClass.smul`: if `a` acts on the reductions at level `m` as an integer `k m`, then
  `a c` is the class of `(k m • y m)_m`.
* `levelReduce_comp_smul`, `reduceH_smul`, `levelEdgeMod_add`, `levelEdgeMod_smul`: reduction
  modulo `p^m` turns `a ∈ ℤ_p` into an integer `k ≡ a mod p^m`, and the edge map is additive on
  classes of geometric degree zero (`edge_add`).
* `spec_add`, `pairClassSystem_add`, `pairClassSystem_smul`: the system of `c_{n,x}` is linear in
  `x ∈ M_n^new`.
* `levelMap_proj_smul`: `a ∈ ℤ_p` acts on `J[p^m]` as `k ≡ a mod p^m`.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry Foundations.HochschildSerre Module Standard
  PartI
open TauCeti.ContinuousCohomology (coeffMap)
open scoped Semidirect

section Coeff

variable {R : Type} [CommRing R] [TopologicalSpace R] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- `H^n(a • 𝟙) = a • 𝟙`. -/
theorem coeffMap_smul_id (X : TopRep.{0} R G) (a : R) (n : ℕ) (z : continuousCohomology n X) :
    coeffMap (a • 𝟙 X) n z = a • z := by
  have h := (ContinuousCohomology.continuousCohomologyFunctor R G n).map_smul a (𝟙 X)
  change coeffMap (a • 𝟙 X) n = a • coeffMap (𝟙 X) n at h
  rw [h, ContinuousCohomology.coeffMap_id]
  rfl

/-- `H^n(k • 𝟙) = k • 𝟙`. -/
theorem coeffMap_nsmul_id (X : TopRep.{0} R G) (k : ℕ) (n : ℕ) (z : continuousCohomology n X) :
    coeffMap (k • 𝟙 X) n z = k • z := by
  have h := (ContinuousCohomology.continuousCohomologyFunctor R G n).map_nsmul (f := 𝟙 X) (n := k)
  change coeffMap (k • 𝟙 X) n = k • coeffMap (𝟙 X) n at h
  rw [h, ContinuousCohomology.coeffMap_id]
  rfl

/-- Coefficient maps are additive in the morphism. -/
theorem coeffMap_add_apply {X Y : TopRep.{0} R G} (f f' : X ⟶ Y) (n : ℕ)
    (z : continuousCohomology n X) : coeffMap (f + f') n z = coeffMap f n z + coeffMap f' n z := by
  have h := (ContinuousCohomology.continuousCohomologyFunctor R G n).map_add (f := f) (g := f')
  change coeffMap (f + f') n = coeffMap f n + coeffMap f' n at h
  rw [h]
  rfl

/-- Coefficient maps are linear in the morphism. -/
theorem coeffMap_smul_apply {X Y : TopRep.{0} R G} (a : R) (f : X ⟶ Y) (n : ℕ)
    (z : continuousCohomology n X) : coeffMap (a • f) n z = a • coeffMap f n z := by
  have h := (ContinuousCohomology.continuousCohomologyFunctor R G n).map_smul a f
  change coeffMap (a • f) n = a • coeffMap f n at h
  rw [h]
  rfl

end Coeff

/-! ### Multiples of Tate classes by scalars -/

section System

variable {Γ Q : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {R : Type} [CommRing R] [TopologicalSpace R] {g : Γ →ₜ* Q}
  {V : ℕ → Type} [∀ m, AddCommGroup (V m)] [∀ m, TopologicalSpace (V m)]
  [∀ m, DiscreteTopology (V m)] [∀ m, DistribMulAction Q (V m)] [∀ m, ContinuousSMul Q (V m)]
  {T : TopRep.{0} R Γ} {hT : Continuous fun q : Γ × T ↦ T.ρ q.1 q.2} {M : ℕ → Type}
  [∀ m, AddCommGroup (M m)] {e : ∀ m, V m ≃+ M m} {red : ∀ m, T →+ M m}

/-- If `a ∈ R` acts on the reductions at level `m` as the integer `k m`, then `a c` is the Tate
class of the system `(k m • y m)_m`. -/
theorem IsTateSystemClass.smul {c : continuousCohomology 1 T}
    {y : ∀ m, continuousCohomology 1 (ofDiscreteModule ℤ Q (V m))}
    (h : IsTateSystemClass g hT e red c y) (a : R) (k : ℕ → ℕ)
    (hk : ∀ m (t : T), red m (a • t) = k m • red m t) :
    IsTateSystemClass g hT e red (a • c) (fun m ↦ k m • y m) := by
  have h1 : a • c = ContinuousCohomology.map (ContinuousMonoidHom.id Γ) (a • 𝟙 T) 1 c :=
    (coeffMap_smul_id T a 1 c).symm
  have h2 : (fun m ↦ k m • y m) = fun m ↦ ContinuousCohomology.map (ContinuousMonoidHom.id Q)
      (k m • 𝟙 (ofDiscreteModule ℤ Q (V m))) 1 (y m) :=
    funext fun m ↦ (coeffMap_nsmul_id _ (k m) 1 (y m)).symm
  rw [h1, h2]
  exact IsTateSystemClass.map (g' := g) (V' := V) (ContinuousMonoidHom.id Γ)
    (ContinuousMonoidHom.id Q) h (fun _ ↦ rfl) hT e red (a • 𝟙 T) (fun m ↦ k m • 𝟙 _)
    fun m t v hv ↦ by
      change e m (k m • v) = red m (a • t)
      rw [map_nsmul, hv, hk]

end System

/-! ### Reduction and edge classes of multiples -/

section Reduce

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  {p : ℕ} [Fact p.Prime] {s : AbelianSplitting ρ} {χ : G →* ℤ_[p]ˣ} {H : Subgroup (Gamma ρ)}
  {m : ℕ} [Finite (Gamma ρ ⧸ H)]

omit [IsTopologicalGroup G] in
/-- Reduction modulo `p^m` turns multiplication by `a ∈ ℤ_p` into multiplication by an integer
`k ≡ a mod p^m`. -/
theorem levelReduce_comp_smul (a : ℤ_[p]) :
    TopRep.restrictScalarsInt.map (a • 𝟙 (twistPermRep p s χ H)) ≫ levelReduce p s χ H m =
      (PadicInt.toZModPow m a).val • levelReduce p s χ H m := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  refine ContinuousLinearMap.ext fun φ ↦ funext fun y ↦ ?_
  change PadicInt.toZModPow m (a * φ y) =
    (PadicInt.toZModPow m a).val • PadicInt.toZModPow m (φ y)
  rw [map_mul, nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- `reduceH` of `a • c` is `k • reduceH c` for `k ≡ a mod p^m`. -/
theorem reduceH_smul (n : ℕ) (a : ℤ_[p]) (c : continuousCohomology n (twistPermRep p s χ H)) :
    reduceH p s χ H m n (a • c) = (PadicInt.toZModPow m a).val • reduceH p s χ H m n c := by
  set E := ContCohomology.restrictScalarsIntEquiv (twistPermRep p s χ H) n
  set f := a • 𝟙 (twistPermRep p s χ H)
  have hE : E.symm (a • c) = coeffMap (TopRep.restrictScalarsInt.map f) n (E.symm c) := by
    rw [AddEquiv.symm_apply_eq]
    have h := ConcreteCategory.congr_hom
      (ContCohomology.coeffMap_comp_restrictScalarsIntIso_hom n f) (E.symm c)
    simp only [CategoryTheory.comp_apply] at h
    refine (h.trans ?_).symm
    change coeffMap f n (E (E.symm c)) = a • c
    rw [AddEquiv.apply_symm_apply]
    exact coeffMap_smul_id _ a n c
  unfold reduceH
  rw [hE]
  have h1 := ConcreteCategory.congr_hom (ContinuousCohomology.coeffMap_comp
    (TopRep.restrictScalarsInt.map f) (levelReduce p s χ H m) n) (E.symm c)
  have h2 := (ContinuousCohomology.continuousCohomologyFunctor ℤ (OuterPullback ρ) n).map_nsmul
    (f := levelReduce p s χ H m) (n := (PadicInt.toZModPow m a).val)
  change coeffMap (_ • levelReduce p s χ H m) n = _ • coeffMap (levelReduce p s χ H m) n at h2
  rw [CategoryTheory.comp_apply, levelReduce_comp_smul, h2] at h1
  exact h1.symm

end Reduce

section Edge

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  [T2Space (OuterPullback ρ)]
  {p : ℕ} [Fact p.Prime] {s : AbelianSplitting ρ} {χ : G →* ℤ_[p]ˣ} {H : Subgroup (Gamma ρ)}
  [Finite (Gamma ρ ⧸ H)] {hρ : Continuous ρ} {hχ : Continuous χ}
  {hH : IsOpen (H : Set (Gamma ρ))}

omit [IsTopologicalGroup G] [CompactSpace (OuterPullback ρ)]
  [TotallyDisconnectedSpace (OuterPullback ρ)] in
/-- `incl(Δ)` is closed in `Π`. -/
theorem isClosed_geomKernel : IsClosed ((geomKernel ρ : Subgroup (OuterPullback ρ)) :
    Set (OuterPullback ρ)) := by
  have := compactSpace_geomKernel ρ
  exact (isCompact_iff_compactSpace.mpr this).isClosed

/-- The edge class of a sum of classes of geometric degree zero is the sum of the edge
classes. -/
theorem levelEdgeMod_add (hc : Subgroup.center D = ⊥) (m : ℕ)
    {z z' : continuousCohomology 2 (twistPermRep p s χ H)}
    (hz : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z = 0)
    (hz' : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z' = 0) :
    levelEdgeMod p s χ H hρ hχ hH m (z + z') =
      levelEdgeMod p s χ H hρ hχ hH m z + levelEdgeMod p s χ H hρ hχ hH m z' := by
  have hadd : reduceH p s χ H m 2 (z + z') = reduceH p s χ H m 2 z + reduceH p s χ H m 2 z' := by
    unfold reduceH
    rw [map_add, map_add]
  unfold levelEdgeMod
  rw [hadd]
  exact edge_add isClosed_geomKernel (reduceH_mem_restrictionKernel p s χ H hc m z hz)
    (reduceH_mem_restrictionKernel p s χ H hc m z' hz')

/-- The edge class of `a z`, for `z` of geometric degree zero, is `k` times the edge class of `z`
at level `m`, for `k ≡ a mod p^m`. -/
theorem levelEdgeMod_smul (hc : Subgroup.center D = ⊥) (m : ℕ)
    {z : continuousCohomology 2 (twistPermRep p s χ H)}
    (hz : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2 z = 0) (a : ℤ_[p]) :
    levelEdgeMod p s χ H hρ hχ hH m (a • z) =
      (PadicInt.toZModPow m a).val • levelEdgeMod p s χ H hρ hχ hH m z := by
  have hmem := reduceH_mem_restrictionKernel p s χ H hc m z hz
  unfold levelEdgeMod
  rw [reduceH_smul]
  generalize (PadicInt.toZModPow m a).val = k
  induction k with
  | zero =>
    rw [zero_nsmul, zero_nsmul]
    have h0 := edge_add (C := levelEdgeCoeffs p s χ H m hρ hχ hH) isClosed_geomKernel
      (zero_mem _) (zero_mem _)
    rw [add_zero] at h0
    exact left_eq_add.mp h0
  | succ k ih =>
    have h := edge_add (C := levelEdgeCoeffs p s χ H m hρ hχ hH) isClosed_geomKernel
      (nsmul_mem hmem k) hmem
    rw [succ_nsmul, succ_nsmul, ← ih]
    exact h

end Edge

/-! ### The classes `c_{n,x}` are linear in `x` -/

section Spec

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]

omit [IsTopologicalGroup G] in
/-- Specialization is additive in the vector. -/
theorem spec_add (q : ℕ) (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ q)
    (x y : Gamma ρ ⧸ gammaLevel ρ q → ℤ_[p]) :
    spec p s χ q U hU (x + y) = spec p s χ q U hU x + spec p s χ q U hU y := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  refine ContinuousLinearMap.ext fun l ↦ ?_
  change lamAct p U hU l (x + y) = lamAct p U hU l x + lamAct p U hU l y
  exact map_add _ _ _

end Spec

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] {𝒞 : CoverTower f p}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} {s : AbelianSplitting ρ} {χ : G →* ℤ_[p]ˣ}
  [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  [T2Space (OuterPullback ρ)]

/-- **The system of `c_{n,x}` is additive in `x ∈ M_n^new`.** -/
theorem pairClassSystem_add (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ) (hχ : Continuous χ) {n : ℕ}
    (hq : IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (U : OpenNormalSubgroup (Gamma ρ))
    (hU : U.toSubgroup ≤ gammaLevel ρ (p ^ n)) {x y : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p]}
    (hx : x ∈ gammaNewLayer ρ p n) (hy : y ∈ gammaNewLayer ρ p n)
    (as : List (TopologicalAbelianization (GeomProP K F p))) (c : metroCohomology p s χ) (m : ℕ) :
    pairClassSystem p s χ (p ^ n) hρ hχ hq U hU (x + y) as c m =
      pairClassSystem p s χ (p ^ n) hρ hχ hq U hU x as c m +
        pairClassSystem p s χ (p ^ n) hρ hχ hq U hU y as c m := by
  set c' := ContinuousCohomology.map (ContinuousMonoidHom.id _)
    (rightMul p s χ (diffProd ρ p as)) 2 c
  change levelEdgeMod p s χ (gammaLevel ρ (p ^ n)) hρ hχ hq m
      (coeffMap (spec p s χ (p ^ n) U hU (x + y)) 2 c') =
    levelEdgeMod p s χ (gammaLevel ρ (p ^ n)) hρ hχ hq m
        (coeffMap (spec p s χ (p ^ n) U hU x) 2 c') +
      levelEdgeMod p s χ (gammaLevel ρ (p ^ n)) hρ hχ hq m
        (coeffMap (spec p s χ (p ^ n) U hU y) 2 c')
  rw [spec_add, coeffMap_add_apply]
  exact levelEdgeMod_add (center_geomProP_eq_bot hF hg p) m
    (resGeom_spec_eq_zero_geomProP p s χ hF (le_trans (by norm_num) hg) hρ (p ^ n) U hU x
      (finsum_eq_zero_of_mem_gammaNewLayer hx) _)
    (resGeom_spec_eq_zero_geomProP p s χ hF (le_trans (by norm_num) hg) hρ (p ^ n) U hU y
      (finsum_eq_zero_of_mem_gammaNewLayer hy) _)

/-- **The system of `c_{n,x}` is `ℤ_p`-linear in `x ∈ M_n^new`**: at level `m`, `a ∈ ℤ_p` acts as
an integer `k ≡ a mod p^m`. -/
theorem pairClassSystem_smul (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hρ : Continuous ρ) (hχ : Continuous χ) {n : ℕ}
    (hq : IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (U : OpenNormalSubgroup (Gamma ρ))
    (hU : U.toSubgroup ≤ gammaLevel ρ (p ^ n)) {x : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p]}
    (hx : x ∈ gammaNewLayer ρ p n) (a : ℤ_[p])
    (as : List (TopologicalAbelianization (GeomProP K F p))) (c : metroCohomology p s χ) (m : ℕ) :
    pairClassSystem p s χ (p ^ n) hρ hχ hq U hU (a • x) as c m =
      (PadicInt.toZModPow m a).val • pairClassSystem p s χ (p ^ n) hρ hχ hq U hU x as c m := by
  set c' := ContinuousCohomology.map (ContinuousMonoidHom.id _)
    (rightMul p s χ (diffProd ρ p as)) 2 c
  change levelEdgeMod p s χ (gammaLevel ρ (p ^ n)) hρ hχ hq m
      (coeffMap (spec p s χ (p ^ n) U hU (a • x)) 2 c') =
    (PadicInt.toZModPow m a).val • levelEdgeMod p s χ (gammaLevel ρ (p ^ n)) hρ hχ hq m
        (coeffMap (spec p s χ (p ^ n) U hU x) 2 c')
  rw [spec_smul p s χ (p ^ n) U hU a x, coeffMap_smul_apply]
  exact levelEdgeMod_smul (center_geomProP_eq_bot hF hg p) m
    (resGeom_spec_eq_zero_geomProP p s χ hF (le_trans (by norm_num) hg) hρ (p ^ n) U hU x
      (finsum_eq_zero_of_mem_gammaNewLayer hx) _) a

omit [CharZero K] [CharZero F] in
/-- `a ∈ ℤ_p` acts on `J[p^m]` as an integer `k ≡ a mod p^m`. -/
theorem levelMap_proj_smul (ι : Kbar K F ≃ₐ[K] AlgebraicClosure K) (A : AbelianVariety K)
    (m : ℕ) (a : ℤ_[p]) (t : TateModule p ((ofTC A).Point (Kbar K F))) :
    TateModule.levelMap ((ofTC A).map ι.toAlgHom) m (TateModule.proj m (a • t)) =
      (PadicInt.toZModPow m a).val •
        TateModule.levelMap ((ofTC A).map ι.toAlgHom) m (TateModule.proj m t) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [TateModule.proj_smul, ZMod.map_smul, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ m)),
    ZMod.natCast_zmod_val]

variable {hρ : Continuous ρ} {hχ : Continuous χ}
  {hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))}
  {π : GK K F →* G} {hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p}
  {ι : Kbar K F ≃ₐ[K] AlgebraicClosure K}

/-- **The classes `c_{n,x}`, extended linearly** (draft §5, splitglobal.tex l.444–450: "Denote the
integral edge of this specialization by `c_{n,x}` and extend linearly to `x ∈ M_n = ℤ_p[T_n]`").
For `x` in the new layer `M_n^new`, the system `pairClassSystem … x as c` has exactly one class
`c_{n,x} ∈ H¹(Gal(K̄/K), T_pJ_n)` (`LevelComparison.existsUnique_isTateClass`), and `x ↦ c_{n,x}`
is `ℤ_p`-linear.

Proof. The system is additive in `x` (`pairClassSystem_add`), and `a ∈ ℤ_p` acts on it at level
`m` as an integer `k_m ≡ a mod p^m` (`pairClassSystem_smul`), as it does on `J_n[p^m]`. So
`c_{n,x} + c_{n,y}` and `a c_{n,x}` are classes of the systems of `x + y` and `a x`
(`IsTateSystemClass.add`, `IsTateSystemClass.smul`), and uniqueness gives linearity. -/
theorem LevelComparison.exists_linearMap_isTateClass (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hres : ∀ g, pi1Res K F (f g) = g) [T2Space G] (hπc : Continuous π)
    (𝓛 : LevelComparison 𝒞 s χ hρ hχ hq (toDescended ρ (π.comp (pi1Res K F)) hπ) ι)
    (n : ℕ) (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ (p ^ n))
    (as : List (TopologicalAbelianization (GeomProP K F p))) (c : metroCohomology p s χ) :
    ∃ Φ : gammaNewLayer ρ p n →ₗ[ℤ_[p]]
        continuousCohomology 1 (globalTateRep (ofTC (𝒞.𝒥 n).J) (Kbar K F) p),
      ∀ x, 𝓛.IsTateClass ((toQuotientGeomKernel ρ).comp ⟨π, hπc⟩) n (Φ x)
        ⟨_, pairClassSystem_mem hF hg hρ hχ (hq n) U hU x.2 as c⟩ := by
  have hex (x : gammaNewLayer ρ p n) := LevelComparison.existsUnique_isTateClass hres π hπc hπ 𝓛
    n ⟨_, pairClassSystem_mem hF hg hρ hχ (hq n) U hU x.2 as c⟩
  choose Φ hΦ hΦu using hex
  refine ⟨{ toFun := Φ, map_add' := fun x y ↦ ?_, map_smul' := fun a x ↦ ?_ }, hΦ⟩
  · refine (hΦu (x + y) _ ?_).symm
    have h := IsTateSystemClass.add (hΦ x) (hΦ y)
    unfold LevelComparison.IsTateClass at h ⊢
    convert h using 1
    exact funext fun m ↦ pairClassSystem_add hF hg hρ hχ (hq n) U hU x.2 y.2 as c m
  · refine (hΦu (a • x) _ ?_).symm
    have h := IsTateSystemClass.smul (hΦ x) a (fun m ↦ (PadicInt.toZModPow m a).val)
      fun m t ↦ levelMap_proj_smul ι (𝒞.𝒥 n).J m a t
    unfold LevelComparison.IsTateClass at h ⊢
    convert h using 1
    exact funext fun m ↦ pairClassSystem_smul hF hg hρ hχ (hq n) U hU x.2 a as c m

end SectionConjecture
