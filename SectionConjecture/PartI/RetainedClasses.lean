import SectionConjecture.PartI.PairMeasure
import SectionConjecture.Foundations.RetainedNew

/-!
# The coefficient calculation of K1 on `ℤ_p[T_n](1)` and the classes `c_{n,x}`

Part (b) of K1 (#711), draft §5, splitglobal.tex l.454–466: "the coefficient specialization at
`x` after right multiplication by `R_ℋ` takes `δ_β` to `ρ_n(β)ρ_n(R_ℋ)x`. The input `x` has no
components of order less than `p^n`, by pushforward. Every character trivial on any `H ∈ ℋ` is
killed by the corresponding difference in `R_ℋ`. The surviving list is stable under `Γ`. Thus the
whole coefficient map takes values in that rational summand and the same holds on the edge by
functoriality."

The translations `T_n = T/p^n` act on `ℤ_p[T_n] = ℤ_p[Γ/gammaLevel ρ (p^n)]`, and the sum of the
retained idempotents (times `|T_n|`, `GroupRing.retainedNum`) acts through them. That action
commutes with `Γ` as soon as the image of `G` in `Aut(T_n)` permutes the set `𝒮` of subgroups
(`mapAut_retainedNum`), so it is an endomorphism of the representation `ℤ_p[T_n](1)` and acts on
cohomology. On the deck side it is `E_n` (part (c)).

* `TLevel D q = T/q`, `levelTransAct`: its action on `Γ/gammaLevel ρ q`, and `levelAut`: the
  action of `tateImage ρ` on `T/q`.
* `levelRingAct R A q`: the action of `ℤ[T/q]` on functions `Γ/gammaLevel ρ q → A` by
  translation.
* `retainedPerm`, `retainedCoeff`: translation by `retainedNum p n 𝒮` on `ℤ_p[T_n]` and on
  `ℤ_p[T_n](1)`; `retainedModHom`, `retainedEdgeCoeffs`: the same on `ℤ/p^m[T_n](1)` and on the
  Hochschild–Serre coefficients `V_{n,m} = H¹(incl(Δ), ℤ/p^m[T_n](1))`.
* `retainedCoeff_spec_diffProd`: **K1 on `H²(Π, ℤ_p[T_n](1))`**. For `x ∈ M_n^new` the
  specialization of `c' = c·R_ℋ` at `x` is multiplied by `|T_n|` under `retainedCoeff`.
* `retainedEdge_pairClassSystem`: **K1 on the edge classes** `c_{n,x}` (`pairClassSystem`).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Foundations.HochschildSerre

open scoped Semidirect

section Translate

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] {ρ : G →* ContinuousOut D}

variable (D) in
/-- **`T/q`**, the translations of `Γ/gammaLevel ρ q ≅ T/q`. For `q = p^n` it is `T_n`, the deck
group of `C_n/X` (splitglobal.tex l.41–43). -/
abbrev TLevel (q : ℕ) : Type :=
  TopologicalAbelianization D ⧸ powSubgroup (TopologicalAbelianization D) q

/-- Conjugating a translation: `γ · inl s · γ⁻¹ = inl (γ.right · s)`. -/
theorem gamma_mul_inl_mul_inv (γ : Gamma ρ) (s : TopologicalAbelianization D) :
    γ * SemidirectProduct.inl s * γ⁻¹ = SemidirectProduct.inl (tateImageAction ρ γ.right s) := by
  conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right γ]
  calc _ = SemidirectProduct.inl γ.left * (SemidirectProduct.inr γ.right *
        SemidirectProduct.inl s * (SemidirectProduct.inr γ.right)⁻¹) *
        (SemidirectProduct.inl γ.left)⁻¹ := by group
    _ = SemidirectProduct.inl (γ.left * tateImageAction ρ γ.right s * γ.left⁻¹) := by
      rw [← map_inv SemidirectProduct.inr, ← SemidirectProduct.inl_aut,
        ← map_inv SemidirectProduct.inl, ← map_mul, ← map_mul]
    _ = _ := by rw [mul_comm γ.left, mul_inv_cancel_right]

/-- Translations by `powSubgroup q` fix every point of `Γ/gammaLevel ρ q`. -/
theorem inl_smul_eq_of_mem (q : ℕ) {t : TopologicalAbelianization D}
    (ht : t ∈ powSubgroup (TopologicalAbelianization D) q) (y : Gamma ρ ⧸ gammaLevel ρ q) :
    (SemidirectProduct.inl t : Gamma ρ) • y = y := by
  induction y using QuotientGroup.induction_on with
  | H γ =>
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
    have h := gamma_mul_inl_mul_inv (ρ := ρ) γ⁻¹ t⁻¹
    rw [inv_inv] at h
    rw [smul_eq_mul, mul_inv_rev, ← map_inv SemidirectProduct.inl, h]
    exact map_mem_powSubgroup q _ (inv_mem ht)

variable (ρ) in
/-- **The action of `T/q` on `Γ/gammaLevel ρ q`** by translation: `t • γH = inl(t)γH`. -/
def levelTransAct (q : ℕ) : TLevel D q →* Equiv.Perm (Gamma ρ ⧸ gammaLevel ρ q) :=
  QuotientGroup.lift _ ((MulAction.toPermHom (Gamma ρ) (Gamma ρ ⧸ gammaLevel ρ q)).comp
    (SemidirectProduct.inl : TopologicalAbelianization D →* Gamma ρ))
    fun _ ht ↦ Equiv.ext fun y ↦ inl_smul_eq_of_mem q ht y

@[simp]
theorem levelTransAct_mk (q : ℕ) (t : TopologicalAbelianization D)
    (y : Gamma ρ ⧸ gammaLevel ρ q) :
    levelTransAct ρ q (t : TLevel D q) y = (SemidirectProduct.inl t : Gamma ρ) • y :=
  rfl

/-- `T/q` is finite when `Γ/gammaLevel ρ q` is: `t ↦ t • 1` is injective. -/
theorem finite_tLevel (q : ℕ) [Finite (Gamma ρ ⧸ gammaLevel ρ q)] : Finite (TLevel D q) := by
  refine Finite.of_injective (fun t ↦ levelTransAct ρ q t (1 : Gamma ρ)) fun t t' h ↦ ?_
  induction t using QuotientGroup.induction_on with
  | H t =>
  induction t' using QuotientGroup.induction_on with
  | H t' =>
    simp only [levelTransAct_mk, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one,
      QuotientGroup.eq] at h
    rw [QuotientGroup.eq]
    simpa [gammaLevel] using h

variable (ρ) in
/-- **The action of `tateImage ρ` on `T/q`.** -/
def levelAut (q : ℕ) (g : tateImage ρ) : TLevel D q ≃* TLevel D q :=
  QuotientGroup.congr _ _ (tateImageAction ρ g) <| le_antisymm
    (Subgroup.map_le_iff_le_comap.mpr fun _ ht ↦ map_mem_powSubgroup q _ ht)
    fun t ht ↦ ⟨(tateImageAction ρ g).symm t, map_mem_powSubgroup q _ ht, by simp⟩

@[simp]
theorem levelAut_mk (q : ℕ) (g : tateImage ρ) (t : TopologicalAbelianization D) :
    levelAut ρ q g (t : TLevel D q) = (tateImageAction ρ g t : TLevel D q) :=
  rfl

variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A]

variable (ρ) in
/-- Translation on functions on `Γ/gammaLevel ρ q`: `(t · φ)(y) = φ(t⁻¹ • y)`. -/
def levelTransFun (q : ℕ) : TLevel D q →* Module.End R (Gamma ρ ⧸ gammaLevel ρ q → A) where
  toFun t := LinearMap.funLeft R A (levelTransAct ρ q t⁻¹)
  map_one' := by
    ext φ y
    simp [LinearMap.funLeft_apply]
  map_mul' t t' := by
    ext φ y
    simp only [LinearMap.funLeft_apply, Module.End.mul_apply, mul_inv_rev, map_mul,
      Equiv.Perm.mul_apply]

@[simp]
theorem levelTransFun_apply (q : ℕ) (t : TLevel D q) (φ : Gamma ρ ⧸ gammaLevel ρ q → A)
    (y : Gamma ρ ⧸ gammaLevel ρ q) :
    levelTransFun ρ R A q t φ y = φ (levelTransAct ρ q t⁻¹ y) :=
  rfl

variable (ρ) in
/-- **The action of `ℤ[T/q]` on functions on `Γ/gammaLevel ρ q`**, by translation. -/
def levelRingAct (q : ℕ) :
    MonoidAlgebra ℤ (TLevel D q) →ₐ[ℤ] Module.End R (Gamma ρ ⧸ gammaLevel ρ q → A) :=
  MonoidAlgebra.lift ℤ (Module.End R (Gamma ρ ⧸ gammaLevel ρ q → A)) (TLevel D q)
    (levelTransFun ρ R A q)

/-- `Γ` conjugates translations through its action on `T/q`:
`t · (γ · φ) = γ · ((γ.right⁻¹ t) · φ)`. -/
theorem levelTransFun_comp_smul (q : ℕ) (t : TLevel D q) (γ : Gamma ρ)
    (φ : Gamma ρ ⧸ gammaLevel ρ q → A) :
    levelTransFun ρ R A q t (fun y ↦ φ (γ⁻¹ • y)) =
      fun y ↦ levelTransFun ρ R A q (levelAut ρ q γ.right⁻¹ t) φ (γ⁻¹ • y) := by
  induction t using QuotientGroup.induction_on with
  | H t =>
    funext y
    simp only [levelTransFun_apply, levelAut_mk, ← QuotientGroup.mk_inv, levelTransAct_mk,
      smul_smul]
    congr 1
    have h := gamma_mul_inl_mul_inv (ρ := ρ) γ⁻¹ t⁻¹
    rw [SemidirectProduct.inv_right, inv_inv] at h
    rw [← map_inv (tateImageAction ρ γ.right⁻¹), ← h, mul_inv_cancel_right]

/-- `Γ` conjugates the action of `ℤ[T/q]` through `levelAut`. -/
theorem levelRingAct_comp_smul (q : ℕ) (r : MonoidAlgebra ℤ (TLevel D q)) (γ : Gamma ρ)
    (φ : Gamma ρ ⧸ gammaLevel ρ q → A) :
    levelRingAct ρ R A q r (fun y ↦ φ (γ⁻¹ • y)) =
      fun y ↦ levelRingAct ρ R A q (GroupRing.mapAut (levelAut ρ q γ.right⁻¹) r) φ (γ⁻¹ • y) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp; rfl
  | add r r' hr hr' =>
    rw [map_add, LinearMap.add_apply, hr, hr', map_add, map_add]
    rfl
  | single t b =>
    simp only [levelRingAct, MonoidAlgebra.lift_single, GroupRing.mapAut,
      MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, MonoidHom.coe_coe,
      LinearMap.smul_apply, levelTransFun_comp_smul]
    rfl

/-- Translation commutes with additive maps of the values. -/
theorem levelRingAct_comp {R' B : Type*} [CommRing R'] [AddCommGroup B] [Module R' B] (q : ℕ)
    (f : A →+ B) (r : MonoidAlgebra ℤ (TLevel D q)) (φ : Gamma ρ ⧸ gammaLevel ρ q → A) :
    levelRingAct ρ R' B q r (fun y ↦ f (φ y)) = fun y ↦ f (levelRingAct ρ R A q r φ y) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero =>
    funext y
    simp
  | add r r' hr hr' =>
    funext y
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, hr, hr']
  | single t b =>
    funext y
    simp [levelRingAct, MonoidAlgebra.lift_single, map_zsmul]

end Translate

section Coeff

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime] (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ) (n : ℕ)
  [Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]
  (𝒮 : Set (Subgroup (TLevel D (p ^ n))))
  (h𝒮 : ∀ (g : tateImage ρ) (S : Subgroup (TLevel D (p ^ n))),
    S ∈ 𝒮 ↔ S.map (levelAut ρ (p ^ n) g : TLevel D (p ^ n) →* TLevel D (p ^ n)) ∈ 𝒮)

include h𝒮 in
omit [Fact p.Prime] [TopologicalSpace G] [IsTopologicalGroup G]
  [Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))] in
/-- Translation by `retainedNum` commutes with `Γ` when `tateImage ρ` permutes `𝒮`. -/
theorem levelRingAct_retainedNum_comp_smul [Fintype (TLevel D (p ^ n))] (R A : Type*)
    [CommRing R] [AddCommGroup A] [Module R A] (γ : Gamma ρ)
    (φ : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → A) :
    levelRingAct ρ R A (p ^ n) (GroupRing.retainedNum p n 𝒮) (fun y ↦ φ (γ⁻¹ • y)) =
      fun y ↦ levelRingAct ρ R A (p ^ n) (GroupRing.retainedNum p n 𝒮) φ (γ⁻¹ • y) := by
  rw [levelRingAct_comp_smul, GroupRing.mapAut_retainedNum _ (h𝒮 γ.right⁻¹)]

/-- **Translation by `retainedNum p n 𝒮` on `ℤ_p[T_n]`**, a map of representations of `Γ` when
`tateImage ρ` permutes `𝒮` (splitglobal.tex l.51–53, "The set is stable under `G_K`"). -/
def retainedPerm :
    gammaPermRep ρ p (gammaLevel ρ (p ^ n)) ⟶ gammaPermRep ρ p (gammaLevel ρ (p ^ n)) :=
  haveI := finite_tLevel (ρ := ρ) (p ^ n)
  letI := Fintype.ofFinite (TLevel D (p ^ n))
  TopRep.ofHom
    { toContinuousLinearMap :=
        { toLinearMap := levelRingAct ρ ℤ_[p] ℤ_[p] (p ^ n) (GroupRing.retainedNum p n 𝒮)
          cont := LinearMap.continuous_on_pi _ }
      isIntertwining' := fun γ ↦ ContinuousLinearMap.ext fun φ ↦
        levelRingAct_retainedNum_comp_smul p n 𝒮 h𝒮 ℤ_[p] ℤ_[p] γ φ }

/-- **Translation by `retainedNum p n 𝒮` on `ℤ_p[T_n](1)`**, as an endomorphism of the
representation `levelRep p s χ (p^n)` of `Π`. On the deck side it is `E_n` (K1 (c)). -/
def retainedCoeff : levelRep p s χ (p ^ n) ⟶ levelRep p s χ (p ^ n) :=
  twistMap _ ((TopRep.resFunctor s.toGammaHom).map (retainedPerm p n 𝒮 h𝒮))

/-- **Translation by `retainedNum p n 𝒮` on `ℤ/p^m[T_n](1)`**, a map of `Π`-modules. -/
def retainedModHom (m : ℕ) :
    LevelMod p s χ (gammaLevel ρ (p ^ n)) m →+[OuterPullback ρ]
      LevelMod p s χ (gammaLevel ρ (p ^ n)) m :=
  haveI := finite_tLevel (ρ := ρ) (p ^ n)
  letI := Fintype.ofFinite (TLevel D (p ^ n))
  { toFun := fun φ ↦ LevelMod.mk p s χ _ m (levelRingAct ρ (ZMod (p ^ m)) (ZMod (p ^ m)) (p ^ n)
      (GroupRing.retainedNum p n 𝒮) (LevelMod.toFun p s χ _ m φ))
    map_zero' := map_zero _
    map_add' := map_add _
    map_smul' := fun x φ ↦ by
      have hx : LevelMod.toFun p s χ _ m (x • φ) =
          PadicInt.toZModPow m ((χ (OuterPullback.proj ρ x) : ℤ_[p]ˣ) : ℤ_[p]) •
            fun y ↦ LevelMod.toFun p s χ _ m φ ((AbelianSplitting.toGammaHom ρ s x)⁻¹ • y) :=
        rfl
      change LevelMod.mk p s χ _ m (levelRingAct ρ (ZMod (p ^ m)) (ZMod (p ^ m)) (p ^ n)
          (GroupRing.retainedNum p n 𝒮) (LevelMod.toFun p s χ _ m (x • φ))) = _
      rw [hx, map_smul, levelRingAct_retainedNum_comp_smul p n 𝒮 h𝒮]
      rfl }

/-- The morphism of edge coefficients `V_{n,m} → V_{n,m}` induced by `retainedModHom`. -/
def retainedEdgeCoeffs [CompactSpace D] (m : ℕ) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hq : IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) :
    (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq).Hom
      (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq) :=
  haveI := LevelMod.continuousSMul p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq
  haveI := compactSpace_geomKernel ρ
  EdgeCoefficients.canonicalHom (geomKernel ρ) (retainedModHom p s χ n 𝒮 h𝒮 m)

omit [Fact p.Prime] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- `T/q` acts freely on `Γ/gammaLevel ρ q`. -/
theorem levelTransAct_eq_self (q : ℕ) {t : TLevel D q} {y : Gamma ρ ⧸ gammaLevel ρ q}
    (h : levelTransAct ρ q t y = y) : t = 1 := by
  induction t using QuotientGroup.induction_on with
  | H t =>
  induction y using QuotientGroup.induction_on with
  | H γ =>
    rw [levelTransAct_mk, MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul, mul_inv_rev,
      mul_assoc, ← map_inv SemidirectProduct.inl] at h
    have h' := gamma_mul_inl_mul_inv (ρ := ρ) γ⁻¹ t⁻¹
    rw [inv_inv] at h'
    rw [← mul_assoc, h'] at h
    have h'' := map_mem_powSubgroup q (tateImageAction ρ γ.right) h
    simp only [SemidirectProduct.inv_right, map_inv, MulAut.inv_apply] at h''
    rw [QuotientGroup.eq_one_iff]
    simpa using inv_mem h''

omit [Fact p.Prime] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The image of `powSubgroup (p^{n-1})` in `T_n` lies in `P = T_n^{p^{n-1}}`. -/
theorem mk_mem_powRange {t : TopologicalAbelianization D}
    (ht : t ∈ powSubgroup (TopologicalAbelianization D) (p ^ (n - 1))) :
    (t : TLevel D (p ^ n)) ∈ (powMonoidHom (p ^ (n - 1)) : TLevel D (p ^ n) →* _).range := by
  induction ht using Subgroup.closure_induction with
  | mem t h =>
    obtain ⟨u, rfl⟩ := h
    exact ⟨u, by simp⟩
  | one => exact one_mem _
  | mul a b _ _ ha hb => simpa using mul_mem ha hb
  | inv a _ ha => simpa using inv_mem ha

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **`σ_P x` is the pullback of the pushforward of `x` to level `p^{n-1}`**: the fibres of
`T_n → T_{n-1}` are the orbits of `P = T_n^{p^{n-1}}`, on which it acts freely. -/
theorem levelRingAct_subgroupSum_apply [Fintype (TLevel D (p ^ n))]
    (x : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p]) (y : Gamma ρ ⧸ gammaLevel ρ (p ^ n)) :
    levelRingAct ρ ℤ_[p] ℤ_[p] (p ^ n) (GroupRing.subgroupSum
        (powMonoidHom (p ^ (n - 1)) : TLevel D (p ^ n) →* _).range) x y =
      (gammaPush p (gammaLevel_le_of_dvd (ρ := ρ) (pow_dvd_pow p (Nat.sub_le n 1)))).hom x
        (Subgroup.quotientMapOfLE (gammaLevel_le_of_dvd (pow_dvd_pow p (Nat.sub_le n 1))) y) := by
  classical
  set P := (powMonoidHom (p ^ (n - 1)) : TLevel D (p ^ n) →* _).range
  have hle := gammaLevel_le_of_dvd (ρ := ρ) (pow_dvd_pow p (Nat.sub_le n 1))
  change _ = (gammaPush p hle).hom.toContinuousLinearMap x (Subgroup.quotientMapOfLE hle y)
  rw [gammaPush_apply_eq, ← Finset.sum_filter]
  simp only [GroupRing.subgroupSum, map_sum, levelRingAct, MonoidAlgebra.lift_single, one_smul,
    LinearMap.sum_apply, Finset.sum_apply, levelTransFun_apply]
  refine Finset.sum_nbij (fun g ↦ levelTransAct ρ (p ^ n) g⁻¹ y) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro g hg
    simp only [Finset.mem_univ, true_and, Finset.mem_filter] at hg ⊢
    obtain ⟨v, rfl⟩ := hg
    induction v using QuotientGroup.induction_on with
    | H w =>
      rw [powMonoidHom_apply, ← QuotientGroup.mk_pow, ← QuotientGroup.mk_inv, levelTransAct_mk,
        quotientMapOfLE_smul]
      exact inl_smul_eq_of_mem _ (inv_mem (Subgroup.subset_closure ⟨w, rfl⟩)) _
  · intro g _ g' _ h
    have h' := congrArg (levelTransAct ρ (p ^ n) g') h
    simp only [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Equiv.Perm.one_apply] at h'
    exact (mul_inv_eq_one.mp (levelTransAct_eq_self (p ^ n) h')).symm
  · intro z hz
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hz
    induction z using QuotientGroup.induction_on with
    | H γ' =>
    induction y using QuotientGroup.induction_on with
    | H γ =>
      rw [Subgroup.quotientMapOfLE_apply_mk, Subgroup.quotientMapOfLE_apply_mk,
        QuotientGroup.eq] at hz
      set k := γ⁻¹ * γ' with hk
      have hkmem : k ∈ gammaLevel ρ (p ^ (n - 1)) := by
        rw [hk, ← inv_inv γ', ← mul_inv_rev]
        exact inv_mem hz
      set u := tateImageAction ρ γ.right k.left
      have hu : u ∈ powSubgroup (TopologicalAbelianization D) (p ^ (n - 1)) :=
        map_mem_powSubgroup _ _ hkmem
      refine ⟨(u : TLevel D (p ^ n))⁻¹, ?_, ?_⟩
      · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        rw [← QuotientGroup.mk_inv]
        exact mk_mem_powRange p n (inv_mem hu)
      · simp only [inv_inv, levelTransAct_mk, MulAction.Quotient.smul_mk, smul_eq_mul]
        rw [QuotientGroup.eq]
        have hγ' : γ' = γ * k := by rw [hk, mul_inv_cancel_left]
        have hconj := gamma_mul_inl_mul_inv (ρ := ρ) γ k.left
        have : (SemidirectProduct.inl u * γ)⁻¹ * γ' = SemidirectProduct.inr k.right := by
          rw [hγ', ← SemidirectProduct.inl_left_mul_inr_right k, ← mul_assoc γ, ← hconj]
          group
          simp
        rw [this]
        change (SemidirectProduct.inr k.right : Gamma ρ).left ∈
          powSubgroup (TopologicalAbelianization D) (p ^ n)
        rw [SemidirectProduct.left_inr]
        exact one_mem _

omit [TopologicalSpace G] [IsTopologicalGroup G] [Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))] in
/-- `δ_{inl a}` acts on `ℤ_p[T_n]` as translation by `a`. -/
theorem lamAct_of_inl [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
    (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ (p ^ n))
    (a : TopologicalAbelianization D) :
    lamAct p U hU (completedGroupAlgebra.of ℤ_[p] (Gamma ρ) (SemidirectProduct.inl a)) =
      levelTransFun ρ ℤ_[p] ℤ_[p] (p ^ n) (a : TLevel D (p ^ n)) := by
  rw [lamAct, PartI.IntegralMeasure.specializeQuotient_of]
  ext φ y
  change φ ((SemidirectProduct.inl a : Gamma ρ)⁻¹ • y) = φ (levelTransAct ρ (p ^ n) (a⁻¹ : _) y)
  rw [levelTransAct_mk, map_inv]

omit [TopologicalSpace G] [IsTopologicalGroup G] [Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))] in
/-- `R_ℋ` acts on `ℤ_p[T_n]` through its image in `ℤ[T_n]`. -/
theorem lamAct_diffProd [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
    (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ (p ^ n))
    (as : List (TopologicalAbelianization D)) :
    lamAct p U hU (diffProd ρ p as) = levelRingAct ρ ℤ_[p] ℤ_[p] (p ^ n)
      (GroupRing.diffProd
        (as.map (QuotientGroup.mk : TopologicalAbelianization D → TLevel D (p ^ n)))) := by
  induction as with
  | nil => simp [diffProd, GroupRing.diffProd]
  | cons a as ih =>
    have e : GroupRing.diffProd ((a :: as).map
        (QuotientGroup.mk : TopologicalAbelianization D → TLevel D (p ^ n))) =
        (MonoidAlgebra.single (a : TLevel D (p ^ n)) 1 - 1) *
          GroupRing.diffProd (as.map QuotientGroup.mk) := by
      simp [GroupRing.diffProd]
    rw [diffProd, List.map_cons, List.prod_cons, map_mul, ← diffProd, ih, e, map_mul, map_sub,
      map_one, map_sub, map_one, lamAct_of_inl]
    simp [levelRingAct, MonoidAlgebra.lift_single]

omit [IsTopologicalGroup G] in
/-- Translation by `retainedNum` commutes with specialization. -/
theorem spec_comp_retainedCoeff
    [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
    (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ (p ^ n))
    (x : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p]) :
    spec p s χ (p ^ n) U hU x ≫ retainedCoeff p s χ n 𝒮 h𝒮 =
      spec p s χ (p ^ n) U hU ((retainedPerm p n 𝒮 h𝒮).hom x) := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  refine ContinuousLinearMap.ext fun l ↦ ?_
  let _ := Fintype.ofFinite (Gamma ρ ⧸ U.toSubgroup)
  change (retainedPerm p n 𝒮 h𝒮).hom.toContinuousLinearMap (lamAct p U hU l x) =
    lamAct p U hU l ((retainedPerm p n 𝒮 h𝒮).hom.toContinuousLinearMap x)
  rw [lamAct_apply_apply, lamAct_apply_apply, map_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_smul]
  congr 1
  induction g using QuotientGroup.induction_on with
  | H g => exact congrArg (fun f ↦ f x) ((retainedPerm p n 𝒮 h𝒮).hom.isIntertwining' g)

omit [IsTopologicalGroup G] in
/-- Specialization is linear in the vector. -/
theorem spec_smul [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)] (q : ℕ)
    (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ q) (k : ℤ_[p])
    (x : Gamma ρ ⧸ gammaLevel ρ q → ℤ_[p]) :
    spec p s χ q U hU (k • x) = k • spec p s χ q U hU x := by
  apply TopRep.hom_ext
  apply ContIntertwiningMap.ext
  refine ContinuousLinearMap.ext fun l ↦ ?_
  change lamAct p U hU l (k • x) = k • lamAct p U hU l x
  exact map_smul _ _ _

/-- **K1 on `H²(Π, ℤ_p[T_n](1))`** (splitglobal.tex l.454–466). Let `x ∈ M_n^new`: its
pushforward to `ℤ_p[T_{n-1}]` vanishes. Suppose every member of `𝒮` contains the image of some
`a ∈ as`, and `tateImage ρ` permutes `𝒮`. Then translation by `retainedNum p n 𝒮` multiplies the
specialization at `x` of `c' = c·R_ℋ` by `N = |T_n|`: up to `N`, it lies in the retained summand.
-/
theorem retainedCoeff_spec_diffProd
    [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
    (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ (p ^ n))
    (as : List (TopologicalAbelianization D))
    (has : ∀ S ∈ 𝒮, ∃ a ∈ as, (a : TLevel D (p ^ n)) ∈ S)
    (x : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p])
    (hx : (gammaPush p (gammaLevel_le_of_dvd (ρ := ρ) (pow_dvd_pow p (Nat.sub_le n 1)))).hom
      x = 0)
    (c : metroCohomology p s χ) :
    ContinuousCohomology.map (ContinuousMonoidHom.id _) (retainedCoeff p s χ n 𝒮 h𝒮) 2
        (ContinuousCohomology.map (ContinuousMonoidHom.id _) (spec p s χ (p ^ n) U hU x) 2
          (ContinuousCohomology.map (ContinuousMonoidHom.id _)
            (rightMul p s χ (diffProd ρ p as)) 2 c)) =
      (Nat.card (TLevel D (p ^ n)) : ℤ_[p]) •
        ContinuousCohomology.map (ContinuousMonoidHom.id _) (spec p s χ (p ^ n) U hU x) 2
          (ContinuousCohomology.map (ContinuousMonoidHom.id _)
            (rightMul p s χ (diffProd ρ p as)) 2 c) := by
  classical
  have := finite_tLevel (ρ := ρ) (p ^ n)
  let := Fintype.ofFinite (TLevel D (p ^ n))
  have hexp : ∀ g : TLevel D (p ^ n), g ^ p ^ n = 1 := fun g ↦ by
    induction g using QuotientGroup.induction_on with
    | H t =>
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact Subgroup.subset_closure ⟨t, rfl⟩
  have has' : ∀ S ∈ 𝒮, ∃ a ∈ as.map QuotientGroup.mk, a ∈ S := fun S hS ↦ by
    obtain ⟨a, ha, haS⟩ := has S hS
    exact ⟨a, List.mem_map_of_mem ha, haS⟩
  have hK := GroupRing.retainedNum_sub_mul_diffProd (Fact.out : p.Prime) hexp 𝒮 _ has'
  set P := (powMonoidHom (p ^ (n - 1)) : TLevel D (p ^ n) →* _).range with hP
  set dP := GroupRing.diffProd
    (as.map (QuotientGroup.mk : TopologicalAbelianization D → TLevel D (p ^ n))) with hdP
  have hσ : levelRingAct ρ ℤ_[p] ℤ_[p] (p ^ n) (GroupRing.subgroupSum P) x = 0 := by
    funext z
    rw [levelRingAct_subgroupSum_apply, hx]
    rfl
  have hNR : GroupRing.retainedNum p n 𝒮 * dP =
      (Nat.card (TLevel D (p ^ n)) : ℤ) • dP - dP * GroupRing.averagingNum P := by
    rw [zsmul_eq_mul, mul_one] at hK
    rw [zsmul_eq_mul, mul_comm dP]
    linear_combination hK
  have key : (retainedPerm p n 𝒮 h𝒮).hom (lamAct p U hU (diffProd ρ p as) x) =
      (Nat.card (TLevel D (p ^ n)) : ℤ_[p]) • lamAct p U hU (diffProd ρ p as) x := by
    change levelRingAct ρ ℤ_[p] ℤ_[p] (p ^ n) (GroupRing.retainedNum p n 𝒮)
      (lamAct p U hU (diffProd ρ p as) x) = _
    rw [lamAct_diffProd, ← Module.End.mul_apply, ← map_mul, hNR, map_sub, map_zsmul, map_mul,
      LinearMap.sub_apply, Module.End.mul_apply, GroupRing.averagingNum, map_zsmul]
    simp only [LinearMap.smul_apply, hσ, smul_zero, map_zero, sub_zero]
    rw [← Int.cast_smul_eq_zsmul ℤ_[p], Int.cast_natCast]
  have hcomp : rightMul p s χ (diffProd ρ p as) ≫ spec p s χ (p ^ n) U hU x ≫
      retainedCoeff p s χ n 𝒮 h𝒮 = (Nat.card (TLevel D (p ^ n)) : ℤ_[p]) •
        (rightMul p s χ (diffProd ρ p as) ≫ spec p s χ (p ^ n) U hU x) := by
    rw [← Category.assoc, rightMul_comp_spec, spec_comp_retainedCoeff, key, spec_smul]
  have hmap : ContinuousCohomology.map (ContinuousMonoidHom.id _) (retainedCoeff p s χ n 𝒮 h𝒮) 2
      (ContinuousCohomology.map (ContinuousMonoidHom.id _) (spec p s χ (p ^ n) U hU x) 2
        (ContinuousCohomology.map (ContinuousMonoidHom.id _)
          (rightMul p s χ (diffProd ρ p as)) 2 c)) =
      ContinuousCohomology.map (ContinuousMonoidHom.id _) (rightMul p s χ (diffProd ρ p as) ≫
        spec p s χ (p ^ n) U hU x ≫ retainedCoeff p s χ n 𝒮 h𝒮) 2 c := by
    rw [← CategoryTheory.comp_apply, ← ContinuousCohomology.map_id_comp,
      ← CategoryTheory.comp_apply]
    erw [← ContinuousCohomology.map_id_comp]
    rfl
  have hmap' : ContinuousCohomology.map (ContinuousMonoidHom.id _) (spec p s χ (p ^ n) U hU x) 2
      (ContinuousCohomology.map (ContinuousMonoidHom.id _)
        (rightMul p s χ (diffProd ρ p as)) 2 c) =
      ContinuousCohomology.map (ContinuousMonoidHom.id _) (rightMul p s χ (diffProd ρ p as) ≫
        spec p s χ (p ^ n) U hU x) 2 c := by
    rw [← CategoryTheory.comp_apply, ← ContinuousCohomology.map_id_comp]
  rw [hmap, hmap']
  have h2 := congrArg (fun f ↦ ConcreteCategory.hom
    (ContinuousCohomology.map (ContinuousMonoidHom.id (OuterPullback ρ)) f 2) c) hcomp
  have h3 : ContinuousCohomology.map (ContinuousMonoidHom.id (OuterPullback ρ))
      ((Nat.card (TLevel D (p ^ n)) : ℤ_[p]) •
        (rightMul p s χ (diffProd ρ p as) ≫ spec p s χ (p ^ n) U hU x)) 2 c =
      (Nat.card (TLevel D (p ^ n)) : ℤ_[p]) •
        ContinuousCohomology.map (ContinuousMonoidHom.id (OuterPullback ρ))
          (rightMul p s χ (diffProd ρ p as) ≫ spec p s χ (p ^ n) U hU x) 2 c := by
    have := TauCeti.ContinuousCohomology.map_smul (X := lambdaRep p s χ)
      (Y := levelRep p s χ (p ^ n)) (ContinuousMonoidHom.id (OuterPullback ρ))
      (Nat.card (TLevel D (p ^ n)) : ℤ_[p])
      (rightMul p s χ (diffProd ρ p as) ≫ spec p s χ (p ^ n) U hU x) 2
    exact (ConcreteCategory.congr_hom this c).trans rfl
  exact h2.trans h3

/-- `retainedModHom` as a morphism of discrete representations. -/
def retainedModMap (m : ℕ) :
    levelModRep p s χ (gammaLevel ρ (p ^ n)) m ⟶ levelModRep p s χ (gammaLevel ρ (p ^ n)) m :=
  ofDiscreteModuleMap (retainedModHom p s χ n 𝒮 h𝒮 m).toAddMonoidHom.toIntLinearMap
    fun g φ ↦ (retainedModHom p s χ n 𝒮 h𝒮 m).map_smul g φ

omit [IsTopologicalGroup G] in
/-- Reduction commutes with translation by `retainedNum`. -/
theorem retainedCoeff_comp_levelReduce (m : ℕ) :
    TopRep.restrictScalarsInt.map (retainedCoeff p s χ n 𝒮 h𝒮) ≫
        levelReduce p s χ (gammaLevel ρ (p ^ n)) m =
      levelReduce p s χ (gammaLevel ρ (p ^ n)) m ≫ retainedModMap p s χ n 𝒮 h𝒮 m := by
  have := finite_tLevel (ρ := ρ) (p ^ n)
  let := Fintype.ofFinite (TLevel D (p ^ n))
  refine TopRep.hom_ext (ContIntertwiningMap.ext (ContinuousLinearMap.ext fun φ ↦ ?_))
  change (fun y ↦ PadicInt.toZModPow m (levelRingAct ρ ℤ_[p] ℤ_[p] (p ^ n)
      (GroupRing.retainedNum p n 𝒮) φ y)) =
    levelRingAct ρ (ZMod (p ^ m)) (ZMod (p ^ m)) (p ^ n) (GroupRing.retainedNum p n 𝒮)
      (fun y ↦ PadicInt.toZModPow m (φ y))
  exact (levelRingAct_comp ℤ_[p] ℤ_[p] (p ^ n)
    (PadicInt.toZModPow m : ℤ_[p] →+* ZMod (p ^ m)).toAddMonoidHom _ φ).symm

/-- Reduction on cohomology commutes with translation by `retainedNum`. -/
theorem retainedModMap_reduceH (m k : ℕ) (z : continuousCohomology k (levelRep p s χ (p ^ n))) :
    ContinuousCohomology.map (ContinuousMonoidHom.id _) (retainedModMap p s χ n 𝒮 h𝒮 m) k
        (reduceH p s χ (gammaLevel ρ (p ^ n)) m k z) =
      reduceH p s χ (gammaLevel ρ (p ^ n)) m k (ContinuousCohomology.map
        (ContinuousMonoidHom.id _) (retainedCoeff p s χ n 𝒮 h𝒮) k z) := by
  rw [reduceH, reduceH, ← CategoryTheory.comp_apply, ← ContinuousCohomology.map_id_comp,
    ← map_restrictScalarsInt_map_symm]
  erw [← retainedCoeff_comp_levelReduce, ContinuousCohomology.map_id_comp]
  rfl

omit [Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))] in
/-- Reduction is additive. -/
theorem reduceH_nsmul (H : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ H)] (m k : ℕ) (j : ℕ)
    (z : continuousCohomology k (twistPermRep p s χ H)) :
    reduceH p s χ H m k (j • z) = j • reduceH p s χ H m k z := by
  simp only [reduceH, map_nsmul]

omit [TopologicalSpace D] [IsTopologicalGroup D] [Fact p.Prime]
  [Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))] in
/-- The edge map is additive on `H²(G, M)₁`. -/
theorem edge_nsmul {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [TotallyDisconnectedSpace Q]
    {N : Subgroup Q} [N.Normal] {C : EdgeCoefficients Q N} (hN : IsClosed (N : Set Q))
    {w : continuousCohomology 2 (ofDiscreteModule ℤ Q C.M)}
    (hw : w ∈ restrictionKernel Q C.M N) (j : ℕ) : edge C (j • w) = j • edge C w := by
  induction j with
  | zero =>
    have h := edge_add hN (zero_mem (restrictionKernel Q C.M N))
      (zero_mem (restrictionKernel Q C.M N)) (C := C)
    rw [add_zero] at h
    simpa using h
  | succ j ih =>
    rw [succ_nsmul, edge_add hN (nsmul_mem hw j) hw, ih, succ_nsmul]

/-- **K1 on the edge classes `c_{n,x}`** (splitglobal.tex l.464–466, "the same holds on the edge
by functoriality"). In the setting of `retainedCoeff_spec_diffProd`, for a centre-free `Δ` and
`c_{n,x}` of geometric degree zero, the coefficient map of `retainedEdgeCoeffs` multiplies the
class `c_{n,x}` at every level `m` by `N = |T_n|`. -/
theorem retainedEdge_pairClassSystem [CompactSpace D] [CompactSpace (OuterPullback ρ)]
    [TotallyDisconnectedSpace (OuterPullback ρ)] [T2Space (OuterPullback ρ)]
    [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
    (hc : Subgroup.center D = ⊥) (hρ : Continuous ρ) (hχ : Continuous χ)
    (hq : IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ)))
    (U : OpenNormalSubgroup (Gamma ρ)) (hU : U.toSubgroup ≤ gammaLevel ρ (p ^ n))
    (as : List (TopologicalAbelianization D))
    (has : ∀ S ∈ 𝒮, ∃ a ∈ as, (a : TLevel D (p ^ n)) ∈ S)
    (x : Gamma ρ ⧸ gammaLevel ρ (p ^ n) → ℤ_[p])
    (hx : (gammaPush p (gammaLevel_le_of_dvd (ρ := ρ) (pow_dvd_pow p (Nat.sub_le n 1)))).hom
      x = 0)
    (c : metroCohomology p s χ)
    (hgeo : ContinuousCohomology.map (OuterPullback.inclHom ρ) (𝟙 _) 2
      (ContinuousCohomology.map (ContinuousMonoidHom.id _) (spec p s χ (p ^ n) U hU x) 2
        (ContinuousCohomology.map (ContinuousMonoidHom.id _)
          (rightMul p s χ (diffProd ρ p as)) 2 c)) = 0)
    (m : ℕ) :
    TauCeti.ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap (retainedEdgeCoeffs p s χ n 𝒮 h𝒮 m hρ hχ hq).u.toIntLinearMap
          fun g v ↦ (retainedEdgeCoeffs p s χ n 𝒮 h𝒮 m hρ hχ hq).u_smul g v) 1
        (pairClassSystem p s χ (p ^ n) hρ hχ hq U hU x as c m) =
      (Nat.card (TLevel D (p ^ n)) : ℤ) • pairClassSystem p s χ (p ^ n) hρ hχ hq U hU x as c m := by
  have hN : IsClosed ((geomKernel ρ : Subgroup (OuterPullback ρ)) : Set (OuterPullback ρ)) := by
    have := compactSpace_geomKernel ρ
    exact (isCompact_iff_compactSpace.mpr this).isClosed
  have hz := reduceH_mem_restrictionKernel p s χ (gammaLevel ρ (p ^ n)) hc m _ hgeo
  have e1 := edge_coeffMap hN (retainedEdgeCoeffs p s χ n 𝒮 h𝒮 m hρ hχ hq) hz
  have e2 := retainedModMap_reduceH p s χ n 𝒮 h𝒮 m 2
    (ContinuousCohomology.map (ContinuousMonoidHom.id _) (spec p s χ (p ^ n) U hU x) 2
      (ContinuousCohomology.map (ContinuousMonoidHom.id _) (rightMul p s χ (diffProd ρ p as)) 2 c))
  rw [retainedCoeff_spec_diffProd p s χ n 𝒮 h𝒮 U hU as has x hx c, Nat.cast_smul_eq_nsmul,
    reduceH_nsmul] at e2
  have e3 : TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap (retainedEdgeCoeffs p s χ n 𝒮 h𝒮 m hρ hχ hq).f.toIntLinearMap
        fun g v ↦ (retainedEdgeCoeffs p s χ n 𝒮 h𝒮 m hρ hχ hq).f_smul g v) 2
      (reduceH p s χ (gammaLevel ρ (p ^ n)) m 2
        (ContinuousCohomology.map (ContinuousMonoidHom.id _) (spec p s χ (p ^ n) U hU x) 2
          (ContinuousCohomology.map (ContinuousMonoidHom.id _)
            (rightMul p s χ (diffProd ρ p as)) 2 c))) =
      Nat.card (TLevel D (p ^ n)) • reduceH p s χ (gammaLevel ρ (p ^ n)) m 2
        (ContinuousCohomology.map (ContinuousMonoidHom.id _) (spec p s χ (p ^ n) U hU x) 2
          (ContinuousCohomology.map (ContinuousMonoidHom.id _)
            (rightMul p s χ (diffProd ρ p as)) 2 c)) := e2
  change TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap (retainedEdgeCoeffs p s χ n 𝒮 h𝒮 m hρ hχ hq).u.toIntLinearMap
        fun g v ↦ (retainedEdgeCoeffs p s χ n 𝒮 h𝒮 m hρ hχ hq).u_smul g v) 1
      (edge (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq)
        (reduceH p s χ (gammaLevel ρ (p ^ n)) m 2
          (ContinuousCohomology.map (ContinuousMonoidHom.id _) (spec p s χ (p ^ n) U hU x) 2
            (ContinuousCohomology.map (ContinuousMonoidHom.id _)
              (rightMul p s χ (diffProd ρ p as)) 2 c)))) =
    (Nat.card (TLevel D (p ^ n)) : ℤ) •
      edge (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq)
      (reduceH p s χ (gammaLevel ρ (p ^ n)) m 2
        (ContinuousCohomology.map (ContinuousMonoidHom.id _) (spec p s χ (p ^ n) U hU x) 2
          (ContinuousCohomology.map (ContinuousMonoidHom.id _)
            (rightMul p s χ (diffProd ρ p as)) 2 c)))
  rw [← e1, e3]
  exact (edge_nsmul (C := levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq) hN hz _).trans
    (natCast_zsmul _ _).symm

end Coeff

end SectionConjecture

end
