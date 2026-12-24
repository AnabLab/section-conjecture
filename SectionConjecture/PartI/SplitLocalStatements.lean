import SectionConjecture.PartI.SplitLocal

/-!
# Goals for the objects of §4 (#586)

Item L2 of the Theorem 5.1 work list (#557, #586), second part: what the draft says about the
objects defined in `LocalCoverQuotient.lean` and `SplitLocal.lean` (splitlocal.tex l.13–75).

* `exists_coverQuotient`: the quotient `C_N / H` exists for `H ⊆ J[N](Ω)` stable under
  `Aut(Ω/k)`, so `Y_n`, `Z_n` and the `D_{χ,n}` exist;
* `exists_smallE_descent`: "the rational projector `E` is defined over `k`" (l.72–74): `|W| E`
  descends to `k` when `L` and `W` are Galois stable;
* `projectorNum_mul_self` (proved): `(|W| E)² = |W| (|W| E)` over `Ω`, and `smallE_mul_self`, the
  same over `k`, which follows by injectivity of base change; so `a_n i_n = [|W|]`
  (`imageIncl_imageProj`, proved from it as for `AbelianVariety.exists_factor_of_mul_self`);
* `card_wImage` (proved): `w ↦ p^{b-1} w` identifies `W/pL` with its image in `T_{b,n}`, so
  `|W| = p^f` for the draft's `W` of dimension `f`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Pointwise

namespace SectionConjecture

namespace LocalCover

variable {K : Type} [Field K] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
  {k : Type} [Field k] [Algebra K k] (z : X.Point k) {Ω : Type} [Field Ω] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

/-- The action of `σ ∈ Aut(Ω/k)` on `J[N](Ω)`. -/
def torsionGalois (σ : Ω ≃ₐ[k] Ω) (N : ℕ) : Torsion 𝒥 Ω N →+ Torsion 𝒥 Ω N :=
  AddMonoidHom.codRestrict (((ofTC 𝒥.J).map ((σ : Ω →ₐ[k] Ω).restrictScalars K)).comp
    (Torsion 𝒥 Ω N).subtype) (Torsion 𝒥 Ω N) fun t ↦ AddSubgroup.torsionBy.nsmul_iff.mpr (by
      rw [AddMonoidHom.comp_apply, ← map_nsmul, AddSubgroup.coe_subtype, Torsion.nsmul t, map_zero])

/-- **Quotients of the local covers exist** (splitlocal.tex l.21–33 and l.52–60, where `Y_n` is the
pushout of the division torsor by the étale quotient of `𝒜[p^n]` and `Z_n = C_b ×_{Y_b} Y_n`; and
l.104–113 for `D_{χ,n}`). Let `char k = 0`, `Ω` algebraically closed, `N > 0` and `H ⊆ J[N](Ω)` a
subgroup stable under `Aut(Ω/k)`. Then `C_N / H` exists as a smooth projective geometrically
integral curve over `k`.

Proof: `C_N` is a smooth projective geometrically connected curve (`exists_smoothProjCurve`).
`H` descends to a finite étale subgroup scheme `𝓗` of `A[N]` (Galois descent; all points of
`A[N]` are defined over `k̄ ⊆ Ω` since `char k = 0`), which acts freely on `C_N` by translation.
The quotient of a quasi-projective scheme by a free action of a finite group scheme exists and
`C_N → C_N / 𝓗` is an `𝓗`-torsor (D. Mumford, *Abelian Varieties*, 1970, §12, Theorem 1; SGA 1,
Exposé V, Proposition 1.8 for finite constant groups after base change). A torsor quotient is a
quotient in the category of all schemes (descent along the fppf covering), and so is its base
change to `Ω`, where `𝓗` becomes the constant group `H`. Needs further decomposition. -/
theorem exists_coverQuotient [CharZero k] [IsAlgClosed Ω] {N : ℕ} (hN : 0 < N)
    (H : AddSubgroup (Torsion 𝒥 Ω N)) (hH : ∀ σ : Ω ≃ₐ[k] Ω, H.map (torsionGalois 𝒥 σ N) ≤ H) :
    Nonempty (CoverQuotient 𝒥 z Ω N H) := by
  sorry

end LocalCover

namespace SplitLocal

open LocalCover

variable {k : Type} [Field k] {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k}
  {O : ValuationSubring k} {𝒢 : GoodModels 𝒥 z O}
  {Ω : Type} [Field Ω] [Algebra k Ω] {V : ValuationSubring Ω}
  {hV : V.comap (algebraMap k Ω) = O} {p : ℕ} [Fact p.Prime]

variable (𝒥 p) in
/-- The action of `σ ∈ Aut(Ω/k)` on `T = T_p J(Ω)`. -/
def galoisTate (σ : Ω ≃ₐ[k] Ω) : tate 𝒥 Ω p →ₗ[ℤ_[p]] tate 𝒥 Ω p :=
  TauCeti.TateModule.mapLinearMap ((ofTC 𝒥.J).map (σ : Ω →ₐ[k] Ω))

/-- **`E` is defined over `k`** (splitlocal.tex l.72–74, "The rational projector `E` is defined
over `k`"): if `L` and `W` are stable under `Aut(Ω/k)`, then `|W| E` on `(J'_n)_Ω` is the base
change of an endomorphism of `J'_n`. For `O` henselian (in the draft `k` is a `p`-adic field) `L`
is Galois stable: torsion points are algebraic over `k`, and over `k̄` the valuation `V` is the
unique extension of `O` (compare `GoodModel.map_mem_connectedTate` for the decomposition group);
in the draft `W` is Galois stable by construction (l.37–40).

Proof: an automorphism `σ` of `Ω/k` conjugates the translation by `t` to the translation by
`σ t`, because `C_N`, `π` and the group law are defined over `k`; so it conjugates `[x]` to
`[σ x]` (`pushforwardAt_galoisConj`), and it permutes the elements `p^{b-1} w` of `T_{b,n}`.
So `|W| E` is fixed by `Aut(Ω/k)`. Homomorphisms of abelian varieties over the algebraically
closed field `Ω` are defined over `k̄` (rigidity), and those fixed by `Gal(k̄/k)` are defined over
the perfect field `k` (Galois descent; `existsUnique_baseChange_eq_of_galoisConj` for finite
extensions). Needs further decomposition. -/
theorem exists_smallE_descent [CharZero k] [IsAlgClosed Ω] {b n : ℕ}
    (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem)
    (W : Submodule ℤ_[p] (tate 𝒥 Ω p))
    (hL : ∀ σ : Ω ≃ₐ[k] Ω, ∀ t ∈ connected 𝒥 z 𝒢 hV p,
      galoisTate 𝒥 p σ t ∈ connected 𝒥 z 𝒢 hV p)
    (hW : ∀ σ : Ω ≃ₐ[k] Ω, ∀ w ∈ W, galoisTate 𝒥 p σ w ∈ W) :
    ∃ e : AbelianVariety.End 𝒥Z.J,
      AbelianVariety.End.baseChange 𝒥Z.J Ω e = projectorNum qZ 𝒥Z W := by
  sorry

/-- The deck translations act on `(J'_n)_Ω` through `T_{b,n}`: `[x + y] = [x] [y]`. -/
theorem autAction_deckQuot_add {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (𝒥Z : qZ.curve.AbelJacobiSystem) (x y : levelQuot 𝒥 z 𝒢 hV p b n) :
    𝒥Z.autAction Ω qZ.basePointΩ (Additive.toMul (deckQuot qZ (x + y))) =
      𝒥Z.autAction Ω qZ.basePointΩ (Additive.toMul (deckQuot qZ x)) *
        𝒥Z.autAction Ω qZ.basePointΩ (Additive.toMul (deckQuot qZ y)) := by
  rw [map_add, toMul_add, _root_.map_mul]

/-- **`(|W| E)² = |W| (|W| E)` over `Ω`**: `S = Σ_{x ∈ wImage} [x]` satisfies `S² = |W| S`, since
`[x][y] = [x + y]` and `wImage` is a group. If `wImage` is infinite, both sides are `0`. -/
theorem projectorNum_mul_self {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (𝒥Z : qZ.curve.AbelJacobiSystem) (W : Submodule ℤ_[p] (tate 𝒥 Ω p)) :
    projectorNum qZ 𝒥Z W * projectorNum qZ 𝒥Z W =
      Nat.card (wImage 𝒢 hV p b n W) • projectorNum qZ 𝒥Z W := by
  set G := wImage 𝒢 hV p b n W
  set a : levelQuot 𝒥 z 𝒢 hV p b n → AbelianVariety.End (𝒥Z.J.baseChange Ω) :=
    fun x ↦ 𝒥Z.autAction Ω qZ.basePointΩ (Additive.toMul (deckQuot qZ x)) with ha_def
  have ha : ∀ x y, a (x + y) = a x * a y := autAction_deckQuot_add qZ 𝒥Z
  have ha0 : a 0 = 1 := by simp only [ha_def, map_zero, toMul_zero, _root_.map_one]
  have hP : projectorNum qZ 𝒥Z W = (Nat.card G : ℤ) • 1 - ∑ᶠ x ∈ (G : Set _), a x := rfl
  rcases subsingleton_or_nontrivial (AbelianVariety.End (𝒥Z.J.baseChange Ω)) with hsub | hnt
  · exact Subsingleton.elim _ _
  by_cases hfin : (G : Set (levelQuot 𝒥 z 𝒢 hV p b n)).Finite
  · set F := hfin.toFinset
    have hcard : Nat.card G = F.card := Nat.card_eq_card_finite_toFinset hfin
    have hS : ∑ᶠ x ∈ (G : Set _), a x = ∑ x ∈ F, a x := finsum_mem_eq_finite_toFinset_sum a hfin
    have hmem : ∀ x, x ∈ F ↔ x ∈ G := fun x ↦ hfin.mem_toFinset
    have hrow : ∀ x ∈ F, a x * ∑ y ∈ F, a y = ∑ y ∈ F, a y := by
      intro x hx
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun y ↦ x + y) (fun y ↦ -x + y) ?_ ?_ ?_ ?_ ?_
      · intro y hy
        exact (hmem _).mpr (G.add_mem ((hmem x).mp hx) ((hmem y).mp hy))
      · intro y hy
        exact (hmem _).mpr (G.add_mem (G.neg_mem ((hmem x).mp hx)) ((hmem y).mp hy))
      · intro y _
        exact neg_add_cancel_left x y
      · intro y _
        exact add_neg_cancel_left x y
      · intro y _
        exact (ha x y).symm
    have hSS : (∑ y ∈ F, a y) * ∑ y ∈ F, a y = F.card • ∑ y ∈ F, a y := by
      rw [Finset.sum_mul, Finset.sum_congr rfl hrow, Finset.sum_const]
    rw [hP, hS, hcard]
    set S := ∑ y ∈ F, a y
    have hC : ((F.card : ℤ) • (1 : AbelianVariety.End (𝒥Z.J.baseChange Ω))) =
        (F.card : AbelianVariety.End (𝒥Z.J.baseChange Ω)) := by
      rw [zsmul_one, Int.cast_natCast]
    rw [nsmul_eq_mul] at hSS
    rw [hC, nsmul_eq_mul]
    rw [sub_mul, mul_sub, mul_sub, hSS, (Nat.cast_commute F.card S).eq]
    abel
  · have hinf : (G : Set (levelQuot 𝒥 z 𝒢 hV p b n)).Infinite := hfin
    have hne : ∀ x, a x ≠ 0 := by
      intro x hx
      have h1 : a x * a (-x) = 1 := by rw [← ha, add_neg_cancel, ha0]
      rw [hx, zero_mul] at h1
      exact zero_ne_one h1
    have hS : ∑ᶠ x ∈ (G : Set _), a x = 0 := by
      apply finsum_mem_eq_zero_of_infinite
      rwa [Function.support_eq_univ hne, Set.inter_univ]
    have hcard : Nat.card G = 0 := by
      have : Infinite G := hinf.to_subtype
      exact Nat.card_eq_zero_of_infinite
    rw [hP, hS, hcard]
    simp

/-- **`(|W| E)² = |W| (|W| E)`** over `k` (eq:smallE: "the sum divided by `p^f` is an average over
a subgroup"). If `smallE = 0` this is trivial. Otherwise the base change of `smallE` is
`projectorNum`, which satisfies the identity by `projectorNum_mul_self`, and base change of
endomorphisms is an injective ring homomorphism (`AbelianVariety.baseChange_injective`, #764). -/
theorem smallE_mul_self {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (𝒥Z : qZ.curve.AbelJacobiSystem) (W : Submodule ℤ_[p] (tate 𝒥 Ω p)) :
    smallE qZ 𝒥Z W * smallE qZ 𝒥Z W = Nat.card (wImage 𝒢 hV p b n W) • smallE qZ 𝒥Z W := by
  sorry

/-- **`a_n i_n = [|W|]`** on `B_n` (eq:smallE), from `smallE² = |W| smallE`: the argument of
`AbelianVariety.exists_factor_of_mul_self`, since `a_n` is surjective and `i_n` is a closed
immersion. -/
theorem imageIncl_imageProj {b n : ℕ} (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n)
    (𝒥Z : qZ.curve.AbelJacobiSystem) (W : Submodule ℤ_[p] (tate 𝒥 Ω p)) :
    imageIncl qZ 𝒥Z W ≫ imageProj qZ 𝒥Z W =
      AbelianVariety.mulBy (imageAV qZ 𝒥Z W) (Nat.card (wImage 𝒢 hV p b n W)) := by
  set a := imageProj qZ 𝒥Z W
  set i := imageIncl qZ 𝒥Z W
  set N := Nat.card (wImage 𝒢 hV p b n W)
  have hai : a ≫ i = AbelianVariety.End.toHom (smallE qZ 𝒥Z W) := imageProj_imageIncl qZ 𝒥Z W
  have ha : Surjective (AbelianVariety.Hom.toOverHom a).left := surjective_imageProj qZ 𝒥Z W
  have hi : IsClosedImmersion (AbelianVariety.Hom.toOverHom i).left :=
    isClosedImmersion_imageIncl qZ 𝒥Z W
  have hsq : a ≫ (i ≫ a) ≫ i = a ≫ AbelianVariety.mulBy (imageAV qZ 𝒥Z W) N ≫ i := by
    rw [AbelianVariety.mulBy_comp]
    calc a ≫ (i ≫ a) ≫ i = (a ≫ i) ≫ (a ≫ i) := by simp only [Category.assoc]
      _ = (a ≫ i) ≫ AbelianVariety.mulBy 𝒥Z.J N := by
        rw [hai, AbelianVariety.mulBy, ← AbelianVariety.End.toHom_mul,
          ← AbelianVariety.End.toHom_mul, Int.cast_natCast, ← nsmul_eq_mul, smallE_mul_self]
      _ = a ≫ i ≫ AbelianVariety.mulBy 𝒥Z.J N := Category.assoc _ _ _
  have hi' : (i ≫ a) ≫ i = AbelianVariety.mulBy (imageAV qZ 𝒥Z W) N ≫ i := by
    have : Surjective (AbelianVariety.Hom.toSchemeHom a) := ha
    apply AbelianVariety.Hom.ext
    have h := congrArg AbelianVariety.Hom.toSchemeHom hsq
    simp only [AbelianVariety.Hom.toSchemeHom_comp] at h ⊢
    refine ext_of_isDominant_of_isSeparated 𝒥Z.J.toOver.hom ?_
      (AbelianVariety.Hom.toSchemeHom a) ?_
    · simp only [Category.assoc, AbelianVariety.Hom.toSchemeHom_comp_hom]
    · simpa only [Category.assoc] using h
  apply AbelianVariety.Hom.ext
  have := congrArg AbelianVariety.Hom.toSchemeHom hi'
  simp only [AbelianVariety.Hom.toSchemeHom_comp] at this
  exact (cancel_mono _).mp this

omit [Fact p.Prime] in
/-- A `p`-adic Tate module has no `p`-torsion. -/
theorem tate_eq_zero_of_nsmul {A : Type*} [AddCommGroup A] {x : TauCeti.TateModule p A}
    (h : p • x = 0) : x = 0 := by
  apply TauCeti.TateModule.ext
  intro m
  rw [map_zero, ← TauCeti.TateModule.proj_succ x m]
  have h1 : TauCeti.TateModule.proj (m + 1) (p • x) = 0 := by rw [h, map_zero]
  rw [map_nsmul] at h1
  apply Subtype.ext
  rw [TauCeti.tateModuleTransition_apply]
  simpa using congrArg Subtype.val h1

/-- A `p`-adic Tate module has no `p`-power torsion. -/
theorem tate_eq_zero_of_pow_smul {A : Type*} [AddCommGroup A] {x : TauCeti.TateModule p A}
    (m : ℕ) (h : ((p : ℤ_[p]) ^ m) • x = 0) : x = 0 := by
  induction m with
  | zero => rwa [pow_zero, one_smul] at h
  | succ m ih =>
    apply ih
    apply tate_eq_zero_of_nsmul
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], smul_smul, ← pow_succ']
    exact h

/-- `L` is saturated in `T`: `T/L ⊆ U` has no `p`-power torsion. -/
theorem mem_connected_of_pow_smul {t : tate 𝒥 Ω p} (m : ℕ)
    (h : ((p : ℤ_[p]) ^ m) • t ∈ connected 𝒥 z 𝒢 hV p) : t ∈ connected 𝒥 z 𝒢 hV p := by
  have h' : 𝒢.jac.tateReduction hV p (((p : ℤ_[p]) ^ m) • t) = 0 := LinearMap.mem_ker.mp h
  rw [map_smul] at h'
  exact LinearMap.mem_ker.mpr (tate_eq_zero_of_pow_smul m h')

/-- **`|W| = p^f`** (eq:smallE, where `E = 1 − p^{-f} Σ_{w ∈ W} [p^{b-1} w]` for `W ⊆ L/pL` of
dimension `f`): for `1 ≤ b ≤ n` and `W ⊆ L`, the map `w ↦ p^{b-1} w` identifies `W/(W ∩ pL)`
with its image `wImage` in `T_{b,n}`; for `pL ⊆ W` this is `W/pL`. Its kernel is `W ∩ pL`: if `p^{b-1} w = p^b l + p^n t`, then
`p^n t ∈ L`, so `t ∈ L` because `T/L ⊆ U` has no torsion, and `w = p (l + p^{n-b} t)` because
`T` has no torsion. -/
theorem card_wImage {b n : ℕ} (hb : 1 ≤ b) (hbn : b ≤ n) (W : Submodule ℤ_[p] (tate 𝒥 Ω p))
    (hWL : W ≤ connected 𝒥 z 𝒢 hV p) :
    Nat.card (wImage 𝒢 hV p b n W) =
      Nat.card (W ⧸ ((p : ℤ_[p]) • connected 𝒥 z 𝒢 hV p).comap W.subtype) := by
  set L := connected 𝒥 z 𝒢 hV p
  set M := levelSubmodule 𝒥 z 𝒢 hV p b n
  let φ : W →ₗ[ℤ_[p]] levelQuot 𝒥 z 𝒢 hV p b n := M.mkQ ∘ₗ (((p : ℤ_[p]) ^ (b - 1)) • W.subtype)
  have hrange : LinearMap.range φ = wImage 𝒢 hV p b n W := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact Submodule.mem_map_of_mem (Submodule.smul_mem_pointwise_smul _ _ _ w.2)
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
      exact ⟨⟨w, hw⟩, rfl⟩
  have hb' : (p : ℤ_[p]) ^ (b - 1) * p = (p : ℤ_[p]) ^ b := by
    rw [← pow_succ, Nat.sub_add_cancel hb]
  have hker : LinearMap.ker φ = ((p : ℤ_[p]) • L).comap W.subtype := by
    ext w
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
    change Submodule.Quotient.mk (((p : ℤ_[p]) ^ (b - 1)) • (w : tate 𝒥 Ω p)) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · intro h
      obtain ⟨y, hy, y', hy', hyy⟩ := Submodule.mem_sup.mp h
      obtain ⟨l, hl, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
      obtain ⟨t, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy'
      have hwL : (w : tate 𝒥 Ω p) ∈ L := hWL w.2
      have htL : t ∈ L := by
        apply mem_connected_of_pow_smul n
        have : ((p : ℤ_[p]) ^ n) • t =
            ((p : ℤ_[p]) ^ (b - 1)) • (w : tate 𝒥 Ω p) - ((p : ℤ_[p]) ^ b) • l := by
          rw [← hyy, add_sub_cancel_left]
        rw [this]
        exact L.sub_mem (L.smul_mem _ hwL) (L.smul_mem _ hl)
      refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨l + ((p : ℤ_[p]) ^ (n - b)) • t, L.add_mem hl (L.smul_mem _ htL), ?_⟩
      have h0 : ((p : ℤ_[p]) ^ (b - 1)) •
          ((w : tate 𝒥 Ω p) - (p : ℤ_[p]) • (l + ((p : ℤ_[p]) ^ (n - b)) • t)) = 0 := by
        rw [smul_sub, smul_add, smul_add, smul_smul, smul_smul, smul_smul, hb', ← pow_add,
          Nat.add_sub_cancel' hbn, ← hyy, sub_self]
      exact (sub_eq_zero.mp (tate_eq_zero_of_pow_smul (b - 1) h0)).symm
    · intro h
      obtain ⟨l, hl, hw⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h
      rw [← hw, smul_smul, hb']
      exact Submodule.mem_sup_left (Submodule.smul_mem_pointwise_smul _ _ _ hl)
  rw [← hrange, ← hker]
  exact Nat.card_congr φ.quotKerEquivRange.toEquiv.symm

end SplitLocal

end SectionConjecture
