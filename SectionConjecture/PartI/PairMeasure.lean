import SectionConjecture.PartI.RegularPairing
import SectionConjecture.PartI.TranslationDifferences
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality

/-!
# The measure `μ'` and the classes `c_{n,x}` (P5)

Step P5 of the proof of Theorem 5.1 (#710), draft §5, splitglobal.tex l.412–450: "Pair `d` and the
restriction of `c` in `eq:pair` using the rule `(δ_α, δ_β) ↦ δ_{α⁻¹β}` (`α ∈ Γ_v`, `β ∈ Γ`).
This is invariant under simultaneous left translations. The target has trivial action apart from
twist `(2)`. Take cup product and trace in each coordinate at finite group-ring levels. Their
compatibility gives an integral measure `μ ∈ Λ`. Its coefficient at the identity at the level of
`eq:pair` is the nonzero regular pairing." Then `R_ℋ = ∏_{H ∈ ℋ}(δ_{a_H} − 1)`, `c' = c·R_ℋ`,
`μ' = μ·R_ℋ ≠ 0` (`eq:diffprod`), and the classes `c_{n,x}` (l.444–450).

The trace `H⁴(Π_v, ℤ_p(2)) → ℤ_p` is a parameter `tr`. P4 (`exists_regPair_ne_zero`) gives
one that does not vanish on a regular pairing. The pairing at level `U` has the pairings
`dotLevel … U g` of the shared layer (`LocalGamma.lean`) as coordinates.

* `measurePairing U`: the rule `(δ_α, δ_β) ↦ δ_{α⁻¹β}` at level `U`,
  `ℤ_p[Γ_v/U_v](1) × ℤ_p[Γ/U](1) → (Γ/U → ℤ_p)(2)`, `(φ, ψ) ↦ (g ↦ Σ_α φ(α) ψ(α g))`.
* `pairMeasure tr d c : Λ` (μ): at level `U`, the trace of each coordinate of the cup product of
  the regular specializations of `d` and `c`. The levels are compatible
  (`mapDomain_pairMeasureLevel`, proved from the naturality of the cup product).
* `coeff_proj_pairMeasure_one`: its coefficient at the identity is `tr (regPair U d c)`.
* `exists_pairMeasure_coeff_ne_zero`: from `eq:pair` (P4).
* `diffProd as = ∏ (δ_a − 1)` (`R_ℋ`), `pairClassSystem` (`c_{n,x}`), and
  `mul_diffProd_ne_zero`: `μ' = μ·R_ℋ ≠ 0`, from `IntegralMeasure.mul_sub_one_ne_zero_of_pro_p`
  (`TranslationDifferences.lean`, l.435–443).
* `pairMeasure_rightMul`: `μ(d, c·λ) = μ(d, c)·λ`, so `μ' = μ(d, c')`. Right translation `R_h`
  on `ℤ_p[Γ/U]` (`gammaRightTrans`) commutes with the left action, `δ_1·λ = Σ_h λ_h R_h δ_1`, and
  the pairing satisfies `⟨φ, R_h ψ⟩_g = ⟨φ, ψ⟩_{g h⁻¹}` (`measureTranslate_measurePairing`).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti
open scoped Semidirect

section Helpers

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalRing R] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- A sum of maps of representations, evaluated. -/
theorem TopRep.sum_hom_apply {A B : TopRep R G} {ι : Type*} (s : Finset ι) (f : ι → (A ⟶ B))
    (v : A.V) : (∑ i ∈ s, f i).hom v = ∑ i ∈ s, (f i).hom v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, TopRep.hom_add,
      ContIntertwiningMap.add_apply, ih]

/-- A continuous linear map as a map of trivial representations. -/
def trivialRepMap {A B : Type} [AddCommGroup A] [Module R A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [ContinuousSMul R A] [AddCommGroup B] [Module R B]
    [TopologicalSpace B] [IsTopologicalAddGroup B] [ContinuousSMul R B] (f : A →L[R] B) :
    Standard.trivialRep R A G ⟶ Standard.trivialRep R B G :=
  TopRep.ofHom
    { toContinuousLinearMap := f
      isIntertwining' := fun _ ↦ rfl }

omit [IsTopologicalRing R] in
theorem ite_proj_apply {X : Type} (c : Prop) [Decidable c] (x : X) (φ : X → R) :
    (if c then ContinuousLinearMap.proj x else 0 : (X → R) →L[R] R) φ = if c then φ x else 0 := by
  split_ifs <;> rfl

theorem quotientMapOfLE_eq_mapOfLE {Γ : Type} [Group Γ] {U V : Subgroup Γ} [U.Normal] [V.Normal]
    (h : U ≤ V) (x : Γ ⧸ U) : Subgroup.quotientMapOfLE h x = QuotientGroup.mapOfLE h x := by
  induction x using QuotientGroup.induction_on with
  | H x => rfl

omit [IsTopologicalRing R] in
theorem ContinuousCohomology.coeffMap_finset_sum_apply {X Y : TopRep R G} {ι : Type*}
    (s : Finset ι) (f : ι → (X ⟶ Y)) (n : ℕ) (z : continuousCohomology n X) :
    ContinuousCohomology.coeffMap (∑ i ∈ s, f i) n z =
      ∑ i ∈ s, ContinuousCohomology.coeffMap (f i) n z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ConcreteCategory.congr_hom (ContinuousCohomology.map_id_zero n) z
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact ConcreteCategory.congr_hom
      (TauCeti.ContinuousCohomology.map_add (ContinuousMonoidHom.id G) (f a) (∑ i ∈ s, f i) n) z

omit [IsTopologicalRing R] in
/-- Coefficient maps are linear in the morphism: a scalar multiple, evaluated. -/
theorem ContinuousCohomology.coeffMap_smul_apply {X Y : TopRep R G} (a : R) (f : X ⟶ Y) (n : ℕ)
    (z : continuousCohomology n X) :
    ContinuousCohomology.coeffMap (a • f) n z = a • ContinuousCohomology.coeffMap f n z :=
  ConcreteCategory.congr_hom
    (Functor.map_smul (TauCeti.ContinuousCohomology.continuousCohomologyFunctor R G n) a f) z

omit [IsTopologicalRing R] in
/-- Cup naturality for a map of the targets only: if `h ∘ P = P'` on coefficients, then
`coeffMap h (a ⌣ b) = a ⌣' b`. -/
theorem TopPairing.coeffMap_cup_of_comp {X Y Z Z' : TopRep R G} (P : TopPairing X Y Z)
    (P' : TopPairing X Y Z') (h : Z ⟶ Z') (hcompat : ∀ x y, h (P.bil x y) = P'.bil x y)
    (m n : ℕ) (a : continuousCohomology m X) (b : continuousCohomology n Y) :
    ContinuousCohomology.coeffMap h (m + n) (P.cup m n a b) = P'.cup m n a b := by
  have := P.cup_coeffMap P' (𝟙 X) (𝟙 Y) h (fun x y ↦ hcompat x y) m n a b
  rwa [ContinuousCohomology.coeffMap_id, ContinuousCohomology.coeffMap_id] at this

omit [IsTopologicalRing R] in
theorem ContinuousCohomology.coeffMap_coeffMap_apply {X Y Z : TopRep R G} (f : X ⟶ Y)
    (g : Y ⟶ Z) (n : ℕ) (x : continuousCohomology n X) :
    ContinuousCohomology.coeffMap g n (ContinuousCohomology.coeffMap f n x) =
      ContinuousCohomology.coeffMap (f ≫ g) n x := by
  rw [ContinuousCohomology.coeffMap_comp, CategoryTheory.comp_apply]

theorem MonoidAlgebra.mapDomain_finset_sum_single {M N : Type*} {S : Type*} [Semiring S]
    (f : M → N) (s : Finset M) (c : M → S) :
    MonoidAlgebra.mapDomain f (∑ x ∈ s, MonoidAlgebra.single x (c x)) =
      ∑ x ∈ s, MonoidAlgebra.single (f x) (c x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.mapDomain_add,
      MonoidAlgebra.mapDomain_single, ih]

theorem MonoidAlgebra.single_finset_sum' {M : Type*} {S : Type*} [Semiring S] (m : M)
    {ι : Type*} (s : Finset ι) (r : ι → S) :
    MonoidAlgebra.single m (∑ i ∈ s, r i) = ∑ i ∈ s, MonoidAlgebra.single m (r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.single_add, ih]

omit [TopologicalSpace R] [IsTopologicalRing R] in
open scoped Classical in
/-- **Fibre sums and the dot product**: summing `Σ_α φ(α) ψ(q_U(α) x)` over the fibre of `y` in
`Γ/U → Γ/V` is the same expression at level `V` for the pushforwards of `φ` and `ψ`. -/
theorem sum_fibre_dot {Γ Γv : Type} [Group Γ] [Group Γv] {U V : Subgroup Γ} [U.Normal] [V.Normal]
    (h : U ≤ V) {Uv Vv : Subgroup Γv} (hv : Uv ≤ Vv) [Fintype (Γ ⧸ U)] [Fintype (Γv ⧸ Uv)]
    [Fintype (Γv ⧸ Vv)] (qU : Γv ⧸ Uv → Γ ⧸ U) (qV : Γv ⧸ Vv → Γ ⧸ V)
    (hq : ∀ α, qV (Subgroup.quotientMapOfLE hv α) = QuotientGroup.mapOfLE h (qU α))
    (φ : Γv ⧸ Uv → R) (ψ : Γ ⧸ U → R) (y : Γ ⧸ V) :
    ∑ x, (if QuotientGroup.mapOfLE h x = y then ∑ α, φ α * ψ (qU α * x) else 0) =
      ∑ β, (∑ α, if Subgroup.quotientMapOfLE hv α = β then φ α else 0) *
        ∑ x, if Subgroup.quotientMapOfLE h x = qV β * y then ψ x else 0 := by
  have eL : ∑ x, (if QuotientGroup.mapOfLE h x = y then ∑ α, φ α * ψ (qU α * x) else 0) =
      ∑ α, φ α * ∑ x, (if QuotientGroup.mapOfLE h x = y then ψ (qU α * x) else 0) := by
    rw [Finset.sum_congr rfl fun x _ ↦ (show (if QuotientGroup.mapOfLE h x = y then
        ∑ α, φ α * ψ (qU α * x) else 0) =
        ∑ α, φ α * (if QuotientGroup.mapOfLE h x = y then ψ (qU α * x) else 0) by
      split_ifs <;> simp), Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  have eR : ∑ β, (∑ α, if Subgroup.quotientMapOfLE hv α = β then φ α else 0) *
        ∑ x, (if Subgroup.quotientMapOfLE h x = qV β * y then ψ x else 0) =
      ∑ α, φ α * ∑ x, (if QuotientGroup.mapOfLE h x =
        QuotientGroup.mapOfLE h (qU α) * y then ψ x else 0) := by
    rw [Finset.sum_congr rfl fun β _ ↦ (show (∑ α, if Subgroup.quotientMapOfLE hv α = β then
        φ α else 0) * ∑ x, (if Subgroup.quotientMapOfLE h x = qV β * y then ψ x else 0) =
        ∑ α, if Subgroup.quotientMapOfLE hv α = β then φ α * ∑ x, (if QuotientGroup.mapOfLE h x =
          qV β * y then ψ x else 0) else 0 by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp_rw [quotientMapOfLE_eq_mapOfLE]
      split_ifs <;> simp), Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, hq]
  rw [eL, eR]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft (qU α)) _ _ fun x ↦ by
    simp only [Equiv.coe_mulLeft, map_mul, mul_right_inj]

end Helpers

section Push

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
open scoped Classical in
/-- The pushforward of the basis vector at the origin is the basis vector at the origin. -/
theorem gammaPush_single_one {H H' : Subgroup (Gamma ρ)} [H.Normal] [H'.Normal] (h : H ≤ H')
    [Finite (Gamma ρ ⧸ H)] :
    (gammaPush p h).hom.toContinuousLinearMap (Pi.single 1 1) = Pi.single 1 1 := by
  let _ := Fintype.ofFinite (Gamma ρ ⧸ H)
  funext y
  change (∑ x, (if Subgroup.quotientMapOfLE h x = y then ContinuousLinearMap.proj x else 0 :
      (Gamma ρ ⧸ H → ℤ_[p]) →L[ℤ_[p]] ℤ_[p])) (Pi.single 1 1) =
    (Pi.single 1 1 : Gamma ρ ⧸ H' → ℤ_[p]) y
  rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single (1 : Gamma ρ ⧸ H)]
  · rw [ite_proj_apply, quotientMapOfLE_eq_mapOfLE, map_one]
    by_cases hy : y = 1
    · subst hy
      simp
    · simp [hy, Ne.symm hy]
  · intro b _ hb
    rw [ite_proj_apply]
    split_ifs <;> simp [hb]
  · simp

open scoped Classical in
omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem gammaPush_apply_eq {H H' : Subgroup (Gamma ρ)} (h : H ≤ H') [Finite (Gamma ρ ⧸ H)]
    (φ : Gamma ρ ⧸ H → ℤ_[p]) (y : Gamma ρ ⧸ H') :
    (gammaPush p h).hom.toContinuousLinearMap φ y =
      ∑ x ∈ @Finset.univ _ (Fintype.ofFinite (Gamma ρ ⧸ H)),
        if Subgroup.quotientMapOfLE h x = y then φ x else 0 := by
  let := Fintype.ofFinite (Gamma ρ ⧸ H)
  change (∑ x, (if Subgroup.quotientMapOfLE h x = y then ContinuousLinearMap.proj x else 0 :
      (Gamma ρ ⧸ H → ℤ_[p]) →L[ℤ_[p]] ℤ_[p])) φ = _
  rw [FunLike.coe_sum, Finset.sum_apply]
  simp only [ite_proj_apply]

variable [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)

open scoped Classical in
/-- The sum over the fibres of `Γ/U → Γ/V`, as a continuous linear map. -/
def measurePushCLM {U V : OpenNormalSubgroup (Gamma ρ)} (h : U ≤ V) :
    (Gamma ρ ⧸ U.toSubgroup → ℤ_[p]) →L[ℤ_[p]] (Gamma ρ ⧸ V.toSubgroup → ℤ_[p]) :=
  (gammaPush p (show U.toSubgroup ≤ V.toSubgroup from h)).hom.toContinuousLinearMap

open scoped Classical in
omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem measurePushCLM_apply {U V : OpenNormalSubgroup (Gamma ρ)} (h : U ≤ V)
    (φ : Gamma ρ ⧸ U.toSubgroup → ℤ_[p]) (y : Gamma ρ ⧸ V.toSubgroup) :
    let := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
    measurePushCLM p h φ y = ∑ x, if QuotientGroup.mapOfLE h x = y then φ x else 0 := by
  intro _
  rw [measurePushCLM, gammaPush_apply_eq]
  simp only [quotientMapOfLE_eq_mapOfLE]

omit [IsTopologicalGroup G] in
/-- Specialization does not depend on the open normal subgroup through which `Λ` acts. -/
theorem specH_eq_of_le {H : Subgroup (Gamma ρ)} (U V : OpenNormalSubgroup (Gamma ρ))
    (hU : U.toSubgroup ≤ H) (hV : V.toSubgroup ≤ H) (y : Gamma ρ ⧸ H → ℤ_[p]) :
    specH p s χ U hU y = specH p s χ V hV y := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  refine ContinuousLinearMap.ext fun l ↦ ?_
  change lamAct p U hU l y = lamAct p V hV l y
  rw [lamAct_eq p U V hU hV]

omit [IsTopologicalGroup G] in
open scoped Classical in
/-- The pushforward of the regular specialization at level `U` is the regular specialization at
level `V ≥ U`. -/
theorem specH_comp_twistPermPush {U V : OpenNormalSubgroup (Gamma ρ)}
    (h : U.toSubgroup ≤ V.toSubgroup) :
    specH p s χ U le_rfl (Pi.single 1 1) ≫ twistPermPush p s χ h =
      specH p s χ V le_rfl (Pi.single 1 1) := by
  rw [twistPermPush, specH_comp p s χ (gammaPush p h) U le_rfl h, gammaPush_single_one,
    specH_eq_of_le]

end Push

section RightTrans

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **Right translation** `φ ↦ φ(· h⁻¹)` on `ℤ_p[Γ/U]`, for `U` normal: it sends `δ_x` to `δ_{xh}`
and commutes with left translation. -/
def gammaRightTrans (U : Subgroup (Gamma ρ)) [U.Normal] (h : Gamma ρ ⧸ U) :
    gammaPermRep ρ p U ⟶ gammaPermRep ρ p U :=
  TopRep.ofHom
    { toContinuousLinearMap := ContinuousLinearMap.pi fun x ↦ ContinuousLinearMap.proj (x * h⁻¹)
      isIntertwining' := fun g ↦ by
        ext φ x
        change φ (g⁻¹ • (x * h⁻¹)) = φ ((g⁻¹ • x) * h⁻¹)
        rw [smul_mul_quotient] }

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- `R_h φ = φ(· h⁻¹)`. -/
theorem gammaRightTrans_apply (U : Subgroup (Gamma ρ)) [U.Normal] (h : Gamma ρ ⧸ U)
    (φ : Gamma ρ ⧸ U → ℤ_[p]) (x : Gamma ρ ⧸ U) :
    (gammaRightTrans p U h).hom.toContinuousLinearMap φ x = φ (x * h⁻¹) :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
open scoped Classical in
/-- `R_h δ_1 = δ_h`. -/
theorem gammaRightTrans_single_one (U : Subgroup (Gamma ρ)) [U.Normal] (h : Gamma ρ ⧸ U) :
    (gammaRightTrans p U h).hom.toContinuousLinearMap (Pi.single 1 1) = Pi.single h 1 := by
  funext x
  rw [gammaRightTrans_apply]
  simp only [Pi.single_apply, mul_inv_eq_one]

variable [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
open scoped Classical in
/-- `λ • δ_1 = Σ_h λ_h δ_h` at level `U`. -/
theorem lamAct_single_one (U : OpenNormalSubgroup (Gamma ρ)) (l : Lam ρ p) :
    lamAct p U le_rfl l (Pi.single 1 1) =
      ∑ h ∈ @Finset.univ _ (Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)),
        (completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U l).coeff h • Pi.single h 1 := by
  let := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  rw [lamAct_apply_apply]
  refine Finset.sum_congr rfl fun h _ ↦ congrArg _ ?_
  induction h using QuotientGroup.induction_on with
  | H γ =>
    funext x
    rw [quotPermAction_mk]
    have h1 : γ • (1 : Gamma ρ ⧸ U.toSubgroup) = γ := by
      rw [← QuotientGroup.mk_one, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    simp only [Pi.single_apply, inv_smul_eq_iff, h1]

variable (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)

omit [IsTopologicalGroup G] in
/-- Specialization after right multiplication by `μ` is specialization at `μ • y`. -/
theorem rightMul_comp_specH (μ : Lam ρ p) (U : OpenNormalSubgroup (Gamma ρ))
    {H : Subgroup (Gamma ρ)} (hU : U.toSubgroup ≤ H) (y : Gamma ρ ⧸ H → ℤ_[p]) :
    rightMul p s χ μ ≫ specH p s χ U hU y = specH p s χ U hU (lamAct p U hU μ y) := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  refine ContinuousLinearMap.ext fun l ↦ ?_
  change lamAct p U hU (l * μ) y = lamAct p U hU l (lamAct p U hU μ y)
  rw [map_mul]
  rfl

omit [IsTopologicalGroup G] in
/-- Specialization is linear in the vector. -/
theorem specH_sum_smul (U : OpenNormalSubgroup (Gamma ρ)) {H : Subgroup (Gamma ρ)}
    (hU : U.toSubgroup ≤ H) {ι : Type*} (t : Finset ι) (a : ι → ℤ_[p])
    (y : ι → Gamma ρ ⧸ H → ℤ_[p]) :
    specH p s χ U hU (∑ i ∈ t, a i • y i) = ∑ i ∈ t, a i • specH p s χ U hU (y i) := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  refine ContinuousLinearMap.ext fun l ↦ ?_
  simp only [ContIntertwiningMap.toContinuousLinearMap_apply]
  rw [TopRep.sum_hom_apply]
  change lamAct p U hU l (∑ i ∈ t, a i • y i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, TopRep.hom_smul]
  rfl

open scoped Classical in
/-- The regular specialization of `c·λ` at level `U` is `Σ_h λ_h R_h` applied to that of `c`:
`δ_1·λ = Σ_h λ_h δ_h` and `δ_h = R_h δ_1`. -/
theorem coeffMap_specH_rightMul (U : OpenNormalSubgroup (Gamma ρ)) (l : Lam ρ p)
    (c : metroCohomology p s χ) :
    ContinuousCohomology.coeffMap (specH p s χ (H := U.toSubgroup) U le_rfl (Pi.single 1 1)) 2
        (ContinuousCohomology.coeffMap (rightMul p s χ l) 2 c) =
      ∑ h ∈ @Finset.univ _ (Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)),
        (completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U l).coeff h •
          ContinuousCohomology.coeffMap
            (twistMap _ ((TopRep.resFunctor s.toGammaHom).map (gammaRightTrans p U.toSubgroup h)))
            2 (ContinuousCohomology.coeffMap
              (specH p s χ (H := U.toSubgroup) U le_rfl (Pi.single 1 1)) 2 c) := by
  rw [ContinuousCohomology.coeffMap_coeffMap_apply, rightMul_comp_specH, lamAct_single_one,
    specH_sum_smul, ContinuousCohomology.coeffMap_finset_sum_apply]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [ContinuousCohomology.coeffMap_smul_apply, ContinuousCohomology.coeffMap_coeffMap_apply,
    specH_comp, gammaRightTrans_single_one]

end RightTrans


section DiffProd

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime]

variable (ρ) in
/-- **`R_ℋ = ∏_{H ∈ ℋ}(δ_{a_H} − 1)`** (`eq:diffprod`, splitglobal.tex l.426–432) for a list `as`
of translations `a_H ∈ T`. "All the factors commute in the translation subgroup." -/
def diffProd (as : List (TopologicalAbelianization D)) : Lam ρ p :=
  (as.map fun a ↦ completedGroupAlgebra.of ℤ_[p] (Gamma ρ) (SemidirectProduct.inl a) - 1).prod

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **`μ' = μ·R_ℋ ≠ 0`** (splitglobal.tex l.434–443, "Apply this successively to all factors"),
for translations of infinite order whose closures are pro-`p`. -/
theorem mul_diffProd_ne_zero [IsTopologicalGroup (Gamma ρ)] [CompactSpace (Gamma ρ)]
    [TotallyDisconnectedSpace (Gamma ρ)] {ν : Lam ρ p} (hν : ν ≠ 0)
    (as : List (TopologicalAbelianization D))
    (has : ∀ a ∈ as, (∀ m : ℕ, (SemidirectProduct.inl a : Gamma ρ) ^ p ^ m ≠ 1) ∧
      ∀ U : OpenNormalSubgroup (Gamma ρ), ∃ m : ℕ,
        (SemidirectProduct.inl a : Gamma ρ) ^ p ^ m ∈ U) :
    ν * diffProd ρ p as ≠ 0 := by
  induction as generalizing ν with
  | nil => simpa [diffProd] using hν
  | cons a as ih =>
    rw [diffProd, List.map_cons, List.prod_cons, ← mul_assoc]
    exact ih (PartI.IntegralMeasure.mul_sub_one_ne_zero_of_pro_p ν hν _
      (has a List.mem_cons_self).1 (has a List.mem_cons_self).2)
      fun b hb ↦ has b (List.mem_cons_of_mem a hb)

end DiffProd

section Classes

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  [CompactSpace (OuterPullback ρ)] [TotallyDisconnectedSpace (OuterPullback ρ)]
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (q : ℕ)
  [Finite (Gamma ρ ⧸ gammaLevel ρ q)]
  (hρ : Continuous ρ) (hχ : Continuous χ) (hq : IsOpen (gammaLevel ρ q : Set (Gamma ρ)))
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ q)
  (x : Gamma ρ ⧸ gammaLevel ρ q → ℤ_[p])

/-- **The classes `c_{n,x}`** (splitglobal.tex l.444–450): "For a standard basis vector `x` of
`ℚ_p[T_n]` the map `δ_β ↦ ρ_n(β)x` specializes `c'` to the permutation specialization at `n` of a
right translate of `c'`. Denote the integral edge of this specialization by `c_{n,x}` and extend
linearly to `x ∈ M_n = ℤ_p[T_n]`." Here `c' = c·R_ℋ` (`eq:diffprod`), `q = p^n`, and the class is
the system over `m` of `metroClassSystem` at the vector `x`, which is linear in `x`. -/
def pairClassSystem (as : List (TopologicalAbelianization D)) (c : metroCohomology p s χ) :
    ∀ m, LevelEdgeH p s χ (gammaLevel ρ q) hρ hχ hq m :=
  metroClassSystem p s χ q hρ hχ hq U hU x
    (ContinuousCohomology.map (ContinuousMonoidHom.id _) (rightMul p s χ (diffProd ρ p as)) 2 c)

end Classes

section Measure

variable {K F : Type} [Field K] [Field F] [Algebra K F]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {ρ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
  (k : Type) [Field k] [Algebra K k]
  (ι : Kbar K F →ₐ[K] AlgebraicClosure k)
  (s : AbelianSplitting ρ) (χ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ℤ_[p]ˣ)
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]

/-- **The target of the measure pairing at level `U`**: functions `Γ/U → ℤ_p` with `Π_v` acting
only through the twist `(2)` (splitglobal.tex l.419–420, "The target has trivial action apart
from twist `(2)`"). -/
abbrev measureTarget (U : OpenNormalSubgroup (Gamma ρ)) :
    TopRep ℤ_[p] (OuterPullback (ρ.comp (localGalHom S k ι))) :=
  twistRep (((χ.comp (localGalHom S k ι)) ^ 2).comp (OuterPullback.proj _))
    (Standard.trivialRep ℤ_[p] (Gamma ρ ⧸ U.toSubgroup → ℤ_[p])
      (OuterPullback (ρ.comp (localGalHom S k ι))))

/-- The coordinate at `g ∈ Γ/U`, `measureTarget U ⟶ ℤ_p(2)`. -/
def measureEval (U : OpenNormalSubgroup (Gamma ρ)) (g : Gamma ρ ⧸ U.toSubgroup) :
    measureTarget S p k ι χ U ⟶
      intTwistRep (ρ.comp (localGalHom S k ι)) p (χ.comp (localGalHom S k ι)) 2 :=
  twistMap _ (trivialRepMap (ContinuousLinearMap.proj g))

/-- The sum over the fibres of `Γ/U → Γ/V`, `measureTarget U ⟶ measureTarget V`, for `U ≤ V`. -/
def measurePush {U V : OpenNormalSubgroup (Gamma ρ)} (h : U ≤ V) :
    measureTarget S p k ι χ U ⟶ measureTarget S p k ι χ V :=
  twistMap _ (trivialRepMap (measurePushCLM p h))

open scoped Classical in
/-- The pushforward followed by the coordinate at `y` is the sum of the coordinates over the fibre
of `y`. -/
theorem measurePush_comp_measureEval {U V : OpenNormalSubgroup (Gamma ρ)} (h : U ≤ V)
    (y : Gamma ρ ⧸ V.toSubgroup) :
    measurePush S p k ι χ h ≫ measureEval S p k ι χ V y =
      ∑ x ∈ (@Finset.univ _ (Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup))).filter
        (fun x ↦ QuotientGroup.mapOfLE h x = y), measureEval S p k ι χ U x := by
  let := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  rw [ContIntertwiningMap.toContinuousLinearMap_apply,
    ContIntertwiningMap.toContinuousLinearMap_apply,
    TopRep.sum_hom_apply, Finset.sum_filter]
  change measurePushCLM p h φ y = _
  rw [measurePushCLM_apply]
  rfl

open scoped Classical in
/-- The coordinate at `y` of the pushforward of a class is the sum of its coordinates over the
fibre of `y`. -/
theorem coeffMap_measureEval_measurePush {U V : OpenNormalSubgroup (Gamma ρ)} (h : U ≤ V)
    (y : Gamma ρ ⧸ V.toSubgroup) (n : ℕ) (z : continuousCohomology n (measureTarget S p k ι χ U)) :
    ContinuousCohomology.coeffMap (measureEval S p k ι χ V y) n
        (ContinuousCohomology.coeffMap (measurePush S p k ι χ h) n z) =
      ∑ x ∈ (@Finset.univ _ (Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup))).filter
        (fun x ↦ QuotientGroup.mapOfLE h x = y),
        ContinuousCohomology.coeffMap (measureEval S p k ι χ U x) n z := by
  rw [ContinuousCohomology.coeffMap_coeffMap_apply, measurePush_comp_measureEval,
    ContinuousCohomology.coeffMap_finset_sum_apply]

/-- Right translation `F ↦ F(· h⁻¹)` on the target of the measure pairing. -/
def measureTranslate (U : OpenNormalSubgroup (Gamma ρ)) (h : Gamma ρ ⧸ U.toSubgroup) :
    measureTarget S p k ι χ U ⟶ measureTarget S p k ι χ U :=
  twistMap _ (trivialRepMap (ContinuousLinearMap.pi fun g ↦ ContinuousLinearMap.proj (g * h⁻¹)))

omit [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- Translating by `h` and then taking the coordinate at `g` is the coordinate at `g h⁻¹`. -/
theorem measureTranslate_comp_measureEval (U : OpenNormalSubgroup (Gamma ρ))
    (h g : Gamma ρ ⧸ U.toSubgroup) :
    measureTranslate S p k ι χ U h ≫ measureEval S p k ι χ U g =
      measureEval S p k ι χ U (g * h⁻¹) := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  rfl

/-- Right translation by `h` on `ℤ_p[Γ/U](1)`, restricted to `Π_v`. -/
abbrev globalRightTrans (U : OpenNormalSubgroup (Gamma ρ)) (h : Gamma ρ ⧸ U.toSubgroup) :
    TopRep.res (OuterPullback.comapHom ρ (localGalHom S k ι) (continuous_localGalHom S k ι) :
        OuterPullback (ρ.comp (localGalHom S k ι)) →* OuterPullback ρ)
        (twistPermRep p s χ U.toSubgroup) ⟶
      TopRep.res (OuterPullback.comapHom ρ (localGalHom S k ι) (continuous_localGalHom S k ι) :
          OuterPullback (ρ.comp (localGalHom S k ι)) →* OuterPullback ρ)
        (twistPermRep p s χ U.toSubgroup) :=
  (TopRep.resFunctor (OuterPullback.comapHom ρ (localGalHom S k ι) (continuous_localGalHom S k ι) :
      OuterPullback (ρ.comp (localGalHom S k ι)) →* OuterPullback ρ)).map
    (twistMap _ ((TopRep.resFunctor s.toGammaHom).map (gammaRightTrans p U.toSubgroup h)))

variable [∀ U : OpenNormalSubgroup (Gamma (ρ.comp (localGalHom S k ι))),
    Finite (Gamma (ρ.comp (localGalHom S k ι)) ⧸ U.toSubgroup)]

/-- The bilinear map of `measurePairing`: `(φ, ψ) ↦ (g ↦ Σ_α φ(α) ψ(α g))`. -/
def measureBil (U : OpenNormalSubgroup (Gamma ρ))
    (φ : Gamma (ρ.comp (localGalHom S k ι)) ⧸
      (gammaComapONS ρ (localGalHom S k ι) U).toSubgroup → ℤ_[p])
    (ψ : Gamma ρ ⧸ U.toSubgroup → ℤ_[p]) (g : Gamma ρ ⧸ U.toSubgroup) : ℤ_[p] :=
  letI := Fintype.ofFinite
    (Gamma (ρ.comp (localGalHom S k ι)) ⧸ (gammaComapONS ρ (localGalHom S k ι) U).toSubgroup)
  ∑ α, φ α * ψ (gammaComapQuot ρ (localGalHom S k ι) U α * g)

/-- `measureBil` as a bilinear map. -/
def measureBilₗ (U : OpenNormalSubgroup (Gamma ρ)) :
    (Gamma (ρ.comp (localGalHom S k ι)) ⧸
      (gammaComapONS ρ (localGalHom S k ι) U).toSubgroup → ℤ_[p]) →ₗ[ℤ_[p]]
      (Gamma ρ ⧸ U.toSubgroup → ℤ_[p]) →ₗ[ℤ_[p]] (Gamma ρ ⧸ U.toSubgroup → ℤ_[p]) :=
  letI := Fintype.ofFinite
    (Gamma (ρ.comp (localGalHom S k ι)) ⧸ (gammaComapONS ρ (localGalHom S k ι) U).toSubgroup)
  LinearMap.mk₂ ℤ_[p] (measureBil S p k ι U)
    (fun φ φ' ψ ↦ funext fun g ↦ by
      simp only [measureBil, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun c φ ψ ↦ funext fun g ↦ by
      simp only [measureBil, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun φ ψ ψ' ↦ funext fun g ↦ by
      simp only [measureBil, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c φ ψ ↦ funext fun g ↦ by
      simp only [measureBil, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

omit [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
theorem continuous_measureBil (U : OpenNormalSubgroup (Gamma ρ)) :
    Continuous fun x : (Gamma (ρ.comp (localGalHom S k ι)) ⧸
        (gammaComapONS ρ (localGalHom S k ι) U).toSubgroup → ℤ_[p]) ×
        (Gamma ρ ⧸ U.toSubgroup → ℤ_[p]) ↦ measureBil S p k ι U x.1 x.2 := by
  let := Fintype.ofFinite
    (Gamma (ρ.comp (localGalHom S k ι)) ⧸ (gammaComapONS ρ (localGalHom S k ι) U).toSubgroup)
  refine continuous_pi fun g ↦ continuous_finsetSum _ fun α _ ↦ ?_
  exact ((continuous_apply α).comp continuous_fst).mul
    ((continuous_apply (gammaComapQuot ρ (localGalHom S k ι) U α * g)).comp continuous_snd)

omit [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- The coordinate of `measureBil` at `g` is the pairing `dotLevel … U g` of the shared layer. -/
theorem measureBil_eq_dotLevel (U : OpenNormalSubgroup (Gamma ρ))
    (φ : Gamma (ρ.comp (localGalHom S k ι)) ⧸
      (gammaComapONS ρ (localGalHom S k ι) U).toSubgroup → ℤ_[p])
    (ψ : Gamma ρ ⧸ U.toSubgroup → ℤ_[p]) (g : Gamma ρ ⧸ U.toSubgroup) :
    measureBil S p k ι U φ ψ g =
      (dotLevel (localGalHom S k ι) (continuous_localGalHom S k ι) p s χ U g).bil φ ψ :=
  rfl

/-- **The measure pairing at level `U`** (splitglobal.tex l.414–418): the rule
`(δ_α, δ_β) ↦ δ_{α⁻¹β}` (`α ∈ Γ_v`, `β ∈ Γ`) on `ℤ_p[Γ_v/U_v](1) × ℤ_p[Γ/U](1)`, with values in
`measureTarget U`: `(φ, ψ) ↦ (g ↦ Σ_α φ(α) ψ(α g))`. Its coordinate at `g` is `dotLevel … U g`,
so it is invariant under simultaneous left translation. -/
def measurePairing (U : OpenNormalSubgroup (Gamma ρ)) :
    TopPairing (twistPermRep p (localSplitting S p k ι s) (χ.comp (localGalHom S k ι))
        (gammaComapONS ρ (localGalHom S k ι) U).toSubgroup)
      (TopRep.res (OuterPullback.comapHom ρ (localGalHom S k ι) (continuous_localGalHom S k ι) :
          OuterPullback (ρ.comp (localGalHom S k ι)) →* OuterPullback ρ)
        (twistPermRep p s χ U.toSubgroup))
      (measureTarget S p k ι χ U) where
  bil := measureBilₗ S p k ι U
  cont := continuous_measureBil S p k ι U
  equivariant := fun x φ ψ ↦ funext fun g ↦
    (dotLevel (localGalHom S k ι) (continuous_localGalHom S k ι) p s χ U g).equivariant x φ ψ

omit [Fact (Nat.Prime p)] [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [∀ U : OpenNormalSubgroup (Gamma (ρ.comp (localGalHom S k ι))),
    Finite (Gamma (ρ.comp (localGalHom S k ι)) ⧸ U.toSubgroup)] in
/-- The preimages of `U ≤ V` in `Γ_v` are nested. -/
theorem gammaComapONS_le {U V : OpenNormalSubgroup (Gamma ρ)} (h : U ≤ V) :
    (gammaComapONS ρ (localGalHom S k ι) U).toSubgroup ≤
      (gammaComapONS ρ (localGalHom S k ι) V).toSubgroup :=
  Subgroup.comap_mono h

/-- The pushforward `ℤ_p[Γ/U](1) → ℤ_p[Γ/V](1)`, restricted to `Π_v`. -/
def globalPush {U V : OpenNormalSubgroup (Gamma ρ)} (h : U ≤ V) :
    TopRep.res (OuterPullback.comapHom ρ (localGalHom S k ι) (continuous_localGalHom S k ι) :
        OuterPullback (ρ.comp (localGalHom S k ι)) →* OuterPullback ρ)
        (twistPermRep p s χ U.toSubgroup) ⟶
      TopRep.res (OuterPullback.comapHom ρ (localGalHom S k ι) (continuous_localGalHom S k ι) :
          OuterPullback (ρ.comp (localGalHom S k ι)) →* OuterPullback ρ)
        (twistPermRep p s χ V.toSubgroup) :=
  (TopRep.resFunctor (OuterPullback.comapHom ρ (localGalHom S k ι) (continuous_localGalHom S k ι) :
      OuterPullback (ρ.comp (localGalHom S k ι)) →* OuterPullback ρ)).map
    (twistPermPush p s χ (show U.toSubgroup ≤ V.toSubgroup from h))

omit [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
open scoped Classical in
/-- The pushforward of the regular specialization of `d` at level `U` is the one at level `V`. -/
theorem coeffMap_twistPermPush_regSpecLocal {U V : OpenNormalSubgroup (Gamma ρ)} (h : U ≤ V)
    (d : metroCohomology p (localSplitting S p k ι s) (χ.comp (localGalHom S k ι))) :
    ContinuousCohomology.coeffMap
      (twistPermPush p (localSplitting S p k ι s) (χ.comp (localGalHom S k ι))
          (gammaComapONS_le S p k ι h)) 2
        (regSpecLocal S p k ι s χ U d) = regSpecLocal S p k ι s χ V d := by
  change ContinuousCohomology.coeffMap _ 2 (ContinuousCohomology.coeffMap
      (specH p (localSplitting S p k ι s) (χ.comp (localGalHom S k ι))
          (gammaComapONS ρ (localGalHom S k ι) U) le_rfl
        (Pi.single 1 1)) 2 d) = ContinuousCohomology.coeffMap
      (specH p (localSplitting S p k ι s) (χ.comp (localGalHom S k ι))
          (gammaComapONS ρ (localGalHom S k ι) V) le_rfl
        (Pi.single 1 1)) 2 d
  rw [ContinuousCohomology.coeffMap_coeffMap_apply, specH_comp_twistPermPush]

omit [∀ U : OpenNormalSubgroup (Gamma (ρ.comp (localGalHom S k ι))),
    Finite (Gamma (ρ.comp (localGalHom S k ι)) ⧸ U.toSubgroup)] in
open scoped Classical in
/-- The pushforward of the restriction of the regular specialization of `c` at level `U` is the one
at level `V`. -/
theorem coeffMap_twistPermPush_regSpecGlobal {U V : OpenNormalSubgroup (Gamma ρ)} (h : U ≤ V)
    (c : metroCohomology p s χ) :
    ContinuousCohomology.coeffMap (globalPush S p k ι s χ h) 2
        (regSpecGlobal S p k ι s χ U c) = regSpecGlobal S p k ι s χ V c := by
  have h1 := ContinuousCohomology.map_comp_coeffMap
    (OuterPullback.comapHom ρ (localGalHom S k ι) (continuous_localGalHom S k ι)) (𝟙 _) (𝟙 _)
    (twistPermPush p s χ (show U.toSubgroup ≤ V.toSubgroup from h))
    (globalPush S p k ι s χ h) ((Category.comp_id _).trans (Category.id_comp _).symm) 2
  have h2 := CategoryTheory.ConcreteCategory.congr_hom h1
  rw [regSpecGlobal, regSpecGlobal]
  refine (h2 _).trans ?_
  rw [CategoryTheory.comp_apply]
  congr 1
  change ContinuousCohomology.coeffMap _ 2 (ContinuousCohomology.coeffMap
      (specH p s χ U le_rfl (Pi.single 1 1)) 2 c) =
    ContinuousCohomology.coeffMap (specH p s χ V le_rfl (Pi.single 1 1)) 2 c
  rw [ContinuousCohomology.coeffMap_coeffMap_apply, specH_comp_twistPermPush]

set_option maxHeartbeats 400000 in
open scoped Classical in
/-- **The measure pairings are compatible with the pushforwards**: the fibre sum of the pairing at
level `U` is the pairing at level `V` of the pushforwards. -/
theorem measurePush_measurePairing {U V : OpenNormalSubgroup (Gamma ρ)} (h : U ≤ V) :
    ∀ (φ : (twistPermRep p (localSplitting S p k ι s) (χ.comp (localGalHom S k ι))
        (gammaComapONS ρ (localGalHom S k ι) U).toSubgroup).V)
      (ψ : (TopRep.res
          (OuterPullback.comapHom ρ (localGalHom S k ι) (continuous_localGalHom S k ι) :
          OuterPullback (ρ.comp (localGalHom S k ι)) →* OuterPullback ρ)
        (twistPermRep p s χ U.toSubgroup)).V),
      measurePush S p k ι χ h ((measurePairing S p k ι s χ U).bil φ ψ) =
        (measurePairing S p k ι s χ V).bil
          (twistPermPush p (localSplitting S p k ι s) (χ.comp (localGalHom S k ι))
              (gammaComapONS_le S p k ι h) φ)
          (globalPush S p k ι s χ h ψ) := by
  intro φ ψ
  let := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  let := Fintype.ofFinite
    (Gamma (ρ.comp (localGalHom S k ι)) ⧸ (gammaComapONS ρ (localGalHom S k ι) U).toSubgroup)
  let := Fintype.ofFinite
    (Gamma (ρ.comp (localGalHom S k ι)) ⧸ (gammaComapONS ρ (localGalHom S k ι) V).toSubgroup)
  funext y
  change measurePushCLM p h (measureBil S p k ι U φ ψ) y =
    measureBil S p k ι V ((gammaPush p (gammaComapONS_le S p k ι h)).hom.toContinuousLinearMap φ)
      ((gammaPush p (show U.toSubgroup ≤ V.toSubgroup from h)).hom.toContinuousLinearMap ψ) y
  rw [measurePushCLM_apply]
  simp only [measureBil]
  refine (sum_fibre_dot h (gammaComapONS_le S p k ι h) (gammaComapQuot ρ (localGalHom S k ι) U)
    (gammaComapQuot ρ (localGalHom S k ι) V) (fun α ↦ by
      induction α using QuotientGroup.induction_on with
      | H α => rfl) φ ψ y).trans (Finset.sum_congr rfl fun β _ ↦ ?_)
  rw [gammaPush_apply_eq, gammaPush_apply_eq]

omit [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- The coordinate at the identity of the measure pairing is the dot pairing. -/
theorem measureEval_one_measurePairing (U : OpenNormalSubgroup (Gamma ρ)) :
    ∀ (φ : (twistPermRep p (localSplitting S p k ι s) (χ.comp (localGalHom S k ι))
        (gammaComapONS ρ (localGalHom S k ι) U).toSubgroup).V)
      (ψ : (TopRep.res
          (OuterPullback.comapHom ρ (localGalHom S k ι) (continuous_localGalHom S k ι) :
          OuterPullback (ρ.comp (localGalHom S k ι)) →* OuterPullback ρ)
        (twistPermRep p s χ U.toSubgroup)).V),
      measureEval S p k ι χ U 1 ((measurePairing S p k ι s χ U).bil φ ψ) =
        (dotLevel (localGalHom S k ι) (continuous_localGalHom S k ι) p s χ U 1).bil φ ψ := by
  intro φ ψ
  exact measureBil_eq_dotLevel S p k ι s χ U φ ψ 1

/-- The coefficient at `g ∈ Γ/U` of the measure `μ` at level `U`: the trace of the coordinate at
`g` of the cup product of the regular specializations (splitglobal.tex l.419–423, "Take cup
product and trace in each coordinate at finite group-ring levels"). -/
def pairMeasureCoeff
    (tr : continuousCohomology (2 + 2)
        (intTwistRep (ρ.comp (localGalHom S k ι)) p (χ.comp (localGalHom S k ι)) 2) →ₗ[ℤ_[p]] ℤ_[p])
    (d : metroCohomology p (localSplitting S p k ι s)
        (χ.comp (localGalHom S k ι))) (c : metroCohomology p s χ)
    (U : OpenNormalSubgroup (Gamma ρ)) (g : Gamma ρ ⧸ U.toSubgroup) : ℤ_[p] :=
  tr (ContinuousCohomology.coeffMap (measureEval S p k ι χ U g) (2 + 2)
    ((measurePairing S p k ι s χ U).cup 2 2 (regSpecLocal S p k ι s χ U d)
      (regSpecGlobal S p k ι s χ U c)))

variable (tr : continuousCohomology (2 + 2)
  (intTwistRep (ρ.comp (localGalHom S k ι)) p (χ.comp (localGalHom S k ι)) 2) →ₗ[ℤ_[p]] ℤ_[p])
  (d : metroCohomology p (localSplitting S p k ι s)
      (χ.comp (localGalHom S k ι))) (c : metroCohomology p s χ)

set_option maxHeartbeats 400000 in
/-- The cup product of the regular specializations is compatible with the pushforward along
`Γ/U → Γ/V` (cup naturality, `TopPairing.cup_coeffMap`). -/
theorem coeffMap_measurePush_cup {U V : OpenNormalSubgroup (Gamma ρ)} (h : U ≤ V) :
    ContinuousCohomology.coeffMap (measurePush S p k ι χ h) (2 + 2)
        ((measurePairing S p k ι s χ U).cup 2 2 (regSpecLocal S p k ι s χ U d)
          (regSpecGlobal S p k ι s χ U c)) =
      (measurePairing S p k ι s χ V).cup 2 2 (regSpecLocal S p k ι s χ V d)
          (regSpecGlobal S p k ι s χ V c) := by
  have hcompat := measurePush_measurePairing S p k ι s χ h
  rw [TopPairing.cup_coeffMap _ _ _ _ _ hcompat,
    coeffMap_twistPermPush_regSpecLocal S p k ι s χ h d]
  exact congrArg _ (coeffMap_twistPermPush_regSpecGlobal S p k ι s χ h c)

set_option maxHeartbeats 400000 in
open scoped Classical in
/-- **The coefficients are compatible**: the coefficient at `y ∈ Γ/V` is the sum of the
coefficients over the fibre of `y` in `Γ/U`. -/
theorem pairMeasureCoeff_eq_sum {U V : OpenNormalSubgroup (Gamma ρ)} (h : U ≤ V)
    (y : Gamma ρ ⧸ V.toSubgroup) :
    pairMeasureCoeff S p k ι s χ tr d c V y =
      ∑ x ∈ (@Finset.univ _ (Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup))).filter
        (fun x ↦ QuotientGroup.mapOfLE h x = y),
        pairMeasureCoeff S p k ι s χ tr d c U x := by
  rw [pairMeasureCoeff, ← coeffMap_measurePush_cup S p k ι s χ d c h,
    coeffMap_measureEval_measurePush, map_sum]
  rfl

/-- **The measure `μ` at level `U`**: `Σ_g tr(⟨d, c⟩_g) δ_g ∈ ℤ_p[Γ/U]`. -/
def pairMeasureLevel (U : OpenNormalSubgroup (Gamma ρ)) :
    MonoidAlgebra ℤ_[p] (Gamma ρ ⧸ U.toSubgroup) :=
  letI := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  ∑ g, MonoidAlgebra.single g (pairMeasureCoeff S p k ι s χ tr d c U g)

/-- **The levels of `μ` are compatible** (splitglobal.tex l.422–423, "Their compatibility gives an
integral measure `μ ∈ Λ`"). -/
theorem mapDomain_pairMeasureLevel {U V : OpenNormalSubgroup (Gamma ρ)} (h : U ≤ V) :
    MonoidAlgebra.mapDomain (TauCeti.QuotientGroup.mapOfLE h)
        (pairMeasureLevel S p k ι s χ tr d c U) =
      pairMeasureLevel S p k ι s χ tr d c V := by
  classical
  let := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  let := Fintype.ofFinite (Gamma ρ ⧸ V.toSubgroup)
  simp only [pairMeasureLevel]
  rw [MonoidAlgebra.mapDomain_finset_sum_single]
  symm
  calc ∑ y, MonoidAlgebra.single y (pairMeasureCoeff S p k ι s χ tr d c V y)
      = ∑ y, ∑ x ∈ Finset.univ.filter (fun x ↦ QuotientGroup.mapOfLE h x = y),
          MonoidAlgebra.single (QuotientGroup.mapOfLE h x)
            (pairMeasureCoeff S p k ι s χ tr d c U x) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [pairMeasureCoeff_eq_sum S p k ι s χ tr d c h,
          MonoidAlgebra.single_finset_sum']
        exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.1 hx).2]
    _ = _ := Finset.sum_fiberwise _ _ _

/-- **The measure `μ ∈ Λ`** of splitglobal.tex l.412–425 for `d ∈ H²(Π_v, Λ_v(1))`,
`c ∈ H²(Π, Λ(1))` and a trace `tr : H⁴(Π_v, ℤ_p(2)) → ℤ_p`: "Pair `d` and the restriction of `c`
using the rule `(δ_α, δ_β) ↦ δ_{α⁻¹β}` […] Take cup product and trace in each coordinate at finite
group-ring levels. Their compatibility gives an integral measure `μ ∈ Λ`." -/
def pairMeasure : Lam ρ p :=
  completedGroupAlgebra.mk ℤ_[p] (Gamma ρ) (pairMeasureLevel S p k ι s χ tr d c)
    fun _ _ h ↦ mapDomain_pairMeasureLevel S p k ι s χ tr d c h

/-- The coefficients of `μ`. -/
theorem coeff_proj_pairMeasure (U : OpenNormalSubgroup (Gamma ρ)) (g : Gamma ρ ⧸ U.toSubgroup) :
    (completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U
      (pairMeasure S p k ι s χ tr d c)).coeff g =
      pairMeasureCoeff S p k ι s χ tr d c U g := by
  classical
  let := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  rw [pairMeasure, completedGroupAlgebra.proj_mk, pairMeasureLevel, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

set_option maxHeartbeats 400000 in
/-- **The coefficient of `μ` at the identity is the regular pairing** (splitglobal.tex l.424–425,
"Its coefficient at the identity at the level of `eq:pair` is the nonzero regular pairing"). -/
theorem coeff_proj_pairMeasure_one (U : OpenNormalSubgroup (Gamma ρ)) :
    (completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U
      (pairMeasure S p k ι s χ tr d c)).coeff 1 =
      tr (regPair S p k ι s χ U d c) := by
  rw [coeff_proj_pairMeasure]
  exact congrArg tr (TopPairing.coeffMap_cup_of_comp (measurePairing S p k ι s χ U)
    (dotLevel (localGalHom S k ι) (continuous_localGalHom S k ι) p s χ U 1)
    (measureEval S p k ι χ U 1) (measureEval_one_measurePairing S p k ι s χ U) 2 2
    (regSpecLocal S p k ι s χ U d) (regSpecGlobal S p k ι s χ U c))

omit [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- The measure pairing intertwines right translation of the global factor with right translation
of the target: `⟨φ, R_h ψ⟩_g = ⟨φ, ψ⟩_{g h⁻¹}`. -/
theorem measureTranslate_measurePairing (U : OpenNormalSubgroup (Gamma ρ))
    (h : Gamma ρ ⧸ U.toSubgroup) :
    ∀ (φ : (twistPermRep p (localSplitting S p k ι s) (χ.comp (localGalHom S k ι))
        (gammaComapONS ρ (localGalHom S k ι) U).toSubgroup).V)
      (ψ : (TopRep.res
          (OuterPullback.comapHom ρ (localGalHom S k ι) (continuous_localGalHom S k ι) :
          OuterPullback (ρ.comp (localGalHom S k ι)) →* OuterPullback ρ)
        (twistPermRep p s χ U.toSubgroup)).V),
      measureTranslate S p k ι χ U h ((measurePairing S p k ι s χ U).bil φ ψ) =
        (measurePairing S p k ι s χ U).bil φ (globalRightTrans S p k ι s χ U h ψ) := by
  intro φ ψ
  funext g
  change measureBil S p k ι U φ ψ (g * h⁻¹) =
    measureBil S p k ι U φ (fun x ↦ ψ (x * h⁻¹)) g
  simp only [measureBil, mul_assoc]

omit [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] in
/-- The coordinate at `g` of the cup product with a right translate by `h` is the coordinate at
`g h⁻¹` of the cup product. -/
theorem coeffMap_measureEval_cup_globalRightTrans (U : OpenNormalSubgroup (Gamma ρ))
    (h g : Gamma ρ ⧸ U.toSubgroup)
    (x : continuousCohomology 2 (twistPermRep p (localSplitting S p k ι s)
      (χ.comp (localGalHom S k ι)) (gammaComapONS ρ (localGalHom S k ι) U).toSubgroup))
    (y : continuousCohomology 2 (TopRep.res
      (OuterPullback.comapHom ρ (localGalHom S k ι) (continuous_localGalHom S k ι) :
        OuterPullback (ρ.comp (localGalHom S k ι)) →* OuterPullback ρ)
      (twistPermRep p s χ U.toSubgroup))) :
    ContinuousCohomology.coeffMap (measureEval S p k ι χ U g) (2 + 2)
        ((measurePairing S p k ι s χ U).cup 2 2 x
          (ContinuousCohomology.coeffMap (globalRightTrans S p k ι s χ U h) 2 y)) =
      ContinuousCohomology.coeffMap (measureEval S p k ι χ U (g * h⁻¹)) (2 + 2)
        ((measurePairing S p k ι s χ U).cup 2 2 x y) := by
  have h1 := TopPairing.cup_coeffMap_left_id (measurePairing S p k ι s χ U)
    (measurePairing S p k ι s χ U) (globalRightTrans S p k ι s χ U h)
    (measureTranslate S p k ι χ U h) (measureTranslate_measurePairing S p k ι s χ U h) 2 2 x y
  refine (congrArg (ContinuousCohomology.coeffMap (measureEval S p k ι χ U g) (2 + 2))
    h1).symm.trans ?_
  rw [ContinuousCohomology.coeffMap_coeffMap_apply]
  exact ConcreteCategory.congr_hom (congrArg (fun f ↦ ContinuousCohomology.coeffMap f (2 + 2))
    (measureTranslate_comp_measureEval S p k ι χ U h g)) _

omit [∀ U : OpenNormalSubgroup (Gamma (ρ.comp (localGalHom S k ι))),
    Finite (Gamma (ρ.comp (localGalHom S k ι)) ⧸ U.toSubgroup)] in
open scoped Classical in
/-- `regSpecGlobal` of `c·λ`, unfolded. -/
theorem regSpecGlobal_rightMul_eq (U : OpenNormalSubgroup (Gamma ρ)) (l : Lam ρ p)
    (c : metroCohomology p s χ) :
    regSpecGlobal S p k ι s χ U
        (ContinuousCohomology.map (ContinuousMonoidHom.id _) (rightMul p s χ l) 2 c) =
      ContinuousCohomology.map
        (OuterPullback.comapHom ρ (localGalHom S k ι) (continuous_localGalHom S k ι)) (𝟙 _) 2
        (ContinuousCohomology.coeffMap (specH p s χ (H := U.toSubgroup) U le_rfl (Pi.single 1 1))
          2 (ContinuousCohomology.coeffMap (rightMul p s χ l) 2 c)) :=
  rfl

omit [∀ U : OpenNormalSubgroup (Gamma (ρ.comp (localGalHom S k ι))),
    Finite (Gamma (ρ.comp (localGalHom S k ι)) ⧸ U.toSubgroup)] in
open scoped Classical in
/-- The restricted regular specialization of `c·λ` at level `U` is `Σ_h λ_h R_h` applied to that
of `c`: `δ_1·λ = Σ_h λ_h δ_h` and `δ_h = R_h δ_1`. -/
theorem regSpecGlobal_rightMul (U : OpenNormalSubgroup (Gamma ρ)) (l : Lam ρ p)
    (c : metroCohomology p s χ) :
    regSpecGlobal S p k ι s χ U
        (ContinuousCohomology.map (ContinuousMonoidHom.id _) (rightMul p s χ l) 2 c) =
      ∑ h ∈ @Finset.univ _ (Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)),
        (completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U l).coeff h •
          ContinuousCohomology.coeffMap (globalRightTrans S p k ι s χ U h) 2
            (regSpecGlobal S p k ι s χ U c) := by
  refine (regSpecGlobal_rightMul_eq S p k ι s χ U l c).trans ?_
  refine (congrArg (ContinuousCohomology.map
    (OuterPullback.comapHom ρ (localGalHom S k ι) (continuous_localGalHom S k ι)) (𝟙 _) 2)
    (coeffMap_specH_rightMul p s χ U l c)).trans ?_
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun h _ ↦ ?_)
  refine (map_smul _ _ _).trans (congrArg _ ?_)
  exact (ConcreteCategory.congr_hom (ContinuousCohomology.map_comp_coeffMap
    (OuterPullback.comapHom ρ (localGalHom S k ι) (continuous_localGalHom S k ι)) (𝟙 _) (𝟙 _)
    (twistMap _ ((TopRep.resFunctor s.toGammaHom).map (gammaRightTrans p U.toSubgroup h)))
    (globalRightTrans S p k ι s χ U h) ((Category.comp_id _).trans (Category.id_comp _).symm) 2)
    _).symm

set_option maxHeartbeats 400000 in
/-- **Right translation of `c` is right multiplication of `μ`**: `μ(d, c·λ) = μ(d, c)·λ`. In
particular `μ' = μ·R_ℋ` is the measure of `(d, c')` for `c' = c·R_ℋ` (`eq:diffprod`), which is
what "by the definition of the measure `μ'`" uses in Lemma `lem:splitfactor` (splitglobal.tex
l.548–553). At level `U` both sides have coefficient `Σ_h λ_h μ(g h⁻¹)` at `g`: the specialization
of `c·λ` at the origin is `Σ_h λ_h` times the specialization of `c` at `δ_h`, which is a right
translate. -/
theorem pairMeasure_rightMul (l : Lam ρ p) :
    pairMeasure S p k ι s χ tr d
        (ContinuousCohomology.map (ContinuousMonoidHom.id _) (rightMul p s χ l) 2 c) =
      pairMeasure S p k ι s χ tr d c * l := by
  refine completedGroupAlgebra.ext fun U ↦ MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_)
  let := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  have key (h : Gamma ρ ⧸ U.toSubgroup) :
      tr (ContinuousCohomology.coeffMap (measureEval S p k ι χ U g) (2 + 2)
        ((measurePairing S p k ι s χ U).cup 2 2 (regSpecLocal S p k ι s χ U d)
          (ContinuousCohomology.coeffMap (globalRightTrans S p k ι s χ U h) 2
            (regSpecGlobal S p k ι s χ U c)))) =
        (completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U
          (pairMeasure S p k ι s χ tr d c)).coeff (g * h⁻¹) := by
    rw [coeff_proj_pairMeasure]
    exact congrArg tr (coeffMap_measureEval_cup_globalRightTrans S p k ι s χ U h g _ _)
  change (completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U (pairMeasure S p k ι s χ tr d
        (ContinuousCohomology.map (ContinuousMonoidHom.id _) (rightMul p s χ l) 2 c))).coeff g =
    (completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U (pairMeasure S p k ι s χ tr d c * l)).coeff g
  rw [coeff_proj_pairMeasure, map_mul (completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U),
    MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype _ _ fun _ ↦ mul_zero _]
  unfold pairMeasureCoeff
  rw [regSpecGlobal_rightMul S p k ι s χ U l c]
  simp only [map_sum, map_smul, key, smul_eq_mul]
  exact Finset.sum_congr rfl fun h _ ↦ mul_comm _ _


variable [NumberField K] [CharZero F] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]

omit tr d c in
/-- **`μ` has nonzero coefficient at the identity** at some level, for some trace
(splitglobal.tex l.424–425): `eq:pair` (`exists_regPair_ne_zero`, P4) and
`coeff_proj_pairMeasure_one`. -/
theorem exists_pairMeasure_coeff_ne_zero (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (hp : Odd p) (hpS : p ∈ S) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hπ : ρ.comp ((galSHom S).comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (galSHom S g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hk : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤) :
    ∃ (U : OpenNormalSubgroup (Gamma ρ)) (c : metroCohomology p s χ)
      (d : metroCohomology p (localSplitting S p k ι s) (χ.comp (localGalHom S k ι)))
      (tr : continuousCohomology (2 + 2)
        (intTwistRep (ρ.comp (localGalHom S k ι)) p (χ.comp (localGalHom S k ι)) 2) →ₗ[ℤ_[p]]
          ℤ_[p]),
      (completedGroupAlgebra.proj ℤ_[p] (Gamma ρ) U
        (pairMeasure S p k ι s χ tr d c)).coeff 1 ≠ 0 := by
  obtain ⟨U, c, d, tr, h⟩ := exists_regPair_ne_zero S p k ι s χ hF hg hp hpS hρ hχ hπ hcyc hk
  exact ⟨U, c, d, tr, by rwa [coeff_proj_pairMeasure_one]⟩

omit tr d c in
/-- **`μ' = μ·R_ℋ ≠ 0`** (`eq:diffprod`, splitglobal.tex l.426–443): for translations `a_H ∈ T` of
infinite order with pro-`p` closures, there are `c`, `d` and a trace with `μ(d, c)·R_ℋ ≠ 0`. -/
theorem exists_pairMeasure_mul_diffProd_ne_zero (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hp : Odd p) (hpS : p ∈ S) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hπ : ρ.comp ((galSHom S).comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (galSHom S g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hk : IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K k)) = ⊤)
    [IsTopologicalGroup (Gamma ρ)] [CompactSpace (Gamma ρ)]
    [TotallyDisconnectedSpace (Gamma ρ)]
    (as : List (TopologicalAbelianization (GeomProP K F p)))
    (has : ∀ a ∈ as, (∀ m : ℕ, (SemidirectProduct.inl a : Gamma ρ) ^ p ^ m ≠ 1) ∧
      ∀ U : OpenNormalSubgroup (Gamma ρ), ∃ m : ℕ,
        (SemidirectProduct.inl a : Gamma ρ) ^ p ^ m ∈ U) :
    ∃ (c : metroCohomology p s χ)
      (d : metroCohomology p (localSplitting S p k ι s) (χ.comp (localGalHom S k ι)))
      (tr : continuousCohomology (2 + 2)
        (intTwistRep (ρ.comp (localGalHom S k ι)) p (χ.comp (localGalHom S k ι)) 2) →ₗ[ℤ_[p]]
          ℤ_[p]),
      pairMeasure S p k ι s χ tr d c * diffProd ρ p as ≠ 0 := by
  obtain ⟨U, c, d, tr, h⟩ := exists_pairMeasure_coeff_ne_zero S p k ι s χ hF hg hp hpS hρ hχ
    hπ hcyc hk
  refine ⟨c, d, tr, mul_diffProd_ne_zero p (fun h0 ↦ h ?_) as has⟩
  rw [h0, map_zero, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]

end Measure

end SectionConjecture

end
