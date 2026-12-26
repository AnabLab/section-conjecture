import SectionConjecture.PartI.CentreAbel
import SectionConjecture.PartI.CoverCentres
import SectionConjecture.PartI.LocalCoverQuotient
import SectionConjecture.Standard.WeilPairingDeck

/-!
# The Kummer root in the cyclic cover

Step (E) of `SplitPieces.exists_specialKummerDivisor_of_isUnit` (`SplitKummer.lean`;
`splitlocal.tex` l.98–104): if `div a = p D` on `F_X` and the Weil pairing of `[D] ∈ J[p]` with
`p^{b-1} ker χ'` vanishes, then `a` has a `p`-th root in the function field of `D_χ = C_b / ker χ'`.

* `exists_isGalois_root`: a finite Galois extension containing a given one and a Kummer root;
* `SplitPieces.exists_root_of_weilPairing_eq_zero`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace SectionConjecture

open Polynomial IntermediateField in
/-- **A Galois extension containing a Kummer root.** Let `F_C / F_D` be finite Galois, in
characteristic `0`, `n ≠ 0` and `a ∈ F_D`. Then a finite Galois extension `L / F_D` contains a
copy of `F_C` and an `n`-th root of `a`: the splitting field of `g · (X^n - a)`, with `g` the
minimal polynomial of a primitive element of `F_C`. -/
theorem exists_isGalois_root {FD FC : Type} [Field FD] [Field FC] [CharZero FD] [Algebra FD FC]
    [FiniteDimensional FD FC] {n : ℕ} (hn : n ≠ 0) (a : FD) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra FD L), FiniteDimensional FD L ∧ IsGalois FD L ∧
      Nonempty (FC →ₐ[FD] L) ∧ ∃ u : L, u ^ n = algebraMap FD L a := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element FD FC
  have hint : IsIntegral FD α := .of_finite FD α
  set g := minpoly FD α
  have hg0 : g ≠ 0 := minpoly.ne_zero hint
  have hk0 : (X ^ n - C a : FD[X]) ≠ 0 := X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn) a
  set f := g * (X ^ n - C a)
  have hf0 : f ≠ 0 := mul_ne_zero hg0 hk0
  let L := SplittingField f
  have hs : Splits (f.map (algebraMap FD L)) := SplittingField.splits f
  have hfm : f.map (algebraMap FD L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap FD L).injective).mpr hf0
  have hgs : Splits (g.map (algebraMap FD L)) :=
    hs.of_dvd hfm (Polynomial.map_dvd _ (dvd_mul_right g _))
  have hks : Splits ((X ^ n - C a : FD[X]).map (algebraMap FD L)) :=
    hs.of_dvd hfm (Polynomial.map_dvd _ (dvd_mul_left _ g))
  obtain ⟨y, hy⟩ := hgs.exists_eval_eq_zero (by
    rw [degree_map]
    exact (minpoly.degree_pos hint).ne')
  obtain ⟨u, hu⟩ := hks.exists_eval_eq_zero (by
    rw [degree_map, degree_X_pow_sub_C (Nat.pos_of_ne_zero hn)]
    exact_mod_cast hn)
  have hyr : y ∈ g.aroots L := by
    rw [mem_aroots]
    exact ⟨hg0, by rwa [aeval_def, eval₂_eq_eval_map]⟩
  let φ : FD⟮α⟯ →ₐ[FD] L := (IntermediateField.algHomAdjoinIntegralEquiv FD hint).symm ⟨y, hyr⟩
  let e : FC ≃ₐ[FD] FD⟮α⟯ :=
    ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv).symm
  have : Algebra.IsSeparable FD L := Algebra.IsSeparable.of_integral FD L
  refine ⟨L, inferInstance, inferInstance, inferInstance, IsGalois.mk, ⟨φ.comp e.toAlgHom⟩, u, ?_⟩
  simpa [sub_eq_zero] using hu

end SectionConjecture

namespace SectionConjecture.SplitPieces

open LocalCover SplitLocal

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **A Kummer class orthogonal to `ker χ'` is split by `D_χ`** (`splitlocal.tex` l.98–104).
Let `F_X ⊆ F_{D_χ}` be the function fields over `ℂ_p` of `X` and of `D_χ = C_b / ker χ'`, `α` the
Abel–Jacobi values at the centres of the places of `F_X` (`centreAbel`, Abel data by `hα`), and
`a ∈ F_X` with `div a = p D`, where `P = Σ_α D ∈ J[p]`. If `e_p(p^{b-1} s, P) = 0` for every
`s ∈ ker χ'`, then `a` is a `p`-th power in `F_{D_χ}`.

Proof. Let `F_C ⊇ F_{D_χ}` be the function field of `(C_b)_{ℂ_p}`, which is Galois over `F_{D_χ}`
with every automorphism a translation by some `t ∈ ker χ'`
(`CoverQuotient.exists_galois_translateT`), and `L` a finite Galois extension of `F_{D_χ}`
containing `F_C` and a `p`-th root `u` of `a` (`exists_isGalois_root`). Let `β(R) ∈ J(ℂ_p)` be the
Jacobian coordinate of the centre on `(C_b)_{ℂ_p}` of a place `R` of `L`. Then `β` kills principal
divisors (`SplitLocal.abelSum_jacCoord_principal`), `p^b β(R) = α(R|_{F_X})`
(`SplitLocal.centreAbel_restrict`), and `β(τ R) = β(R) - t` when `Spec τ` acts on `(C_b)_{ℂ_p}`
as the translation by `t` (`placeCentre_deckPlace`, `SplitLocal.jacCoord_toBase_translateT`). By
the deck formula (`Standard.apply_root_eq_of_weilPairing_eq_zero`, with `m = p^{b-1}`, `n = p`),
every `τ ∈ Gal(L/F_{D_χ})` fixes `u`, so `u ∈ F_{D_χ}`. -/
theorem exists_root_of_weilPairing_eq_zero (K : IntermediateField k ℂ_[p])
    {X : SmoothProjCurve K} {𝒥 : X.AbelJacobiSystem} {z : X.Point K} {b : ℕ} (hb : 1 ≤ b)
    (χ' : Torsion 𝒥 ℂ_[p] (p ^ b) →+ ZMod (p ^ b))
    (qχ : CoverQuotient 𝒥 z ℂ_[p] (p ^ b) χ'.ker)
    {FX : Type} [Field FX] [Algebra ℂ_[p] FX] (hFX : TauCeti.IsFunctionField ℂ_[p] FX)
    (ηX : SAV.spec ℂ_[p] FX ⟶ X.baseChange ℂ_[p]) (hηX : Flat ηX.left ∧ Mono ηX.left)
    (ab : Standard.AbelIso hFX ((ofTC 𝒥.J).Point ℂ_[p]))
    (hα : ∀ Q, ab.α Q = centreAbel 𝒥 z hFX ηX Q)
    {FDχ : Type} [Field FDχ] [Algebra ℂ_[p] FDχ] [Algebra FX FDχ] [IsScalarTower ℂ_[p] FX FDχ]
    (ηχ : SAV.spec ℂ_[p] FDχ ⟶ qχ.curve.baseChange ℂ_[p]) (hηχ : Flat ηχ.left ∧ Mono ηχ.left)
    (hχX : ηχ ≫ (baseChangeOver K ℂ_[p]).map (qχ.toCurve ≫ (curveSelfIso (X := X)).hom) =
      SAV.specMap (IsScalarTower.toAlgHom ℂ_[p] FX FDχ) ≫ ηX)
    [NeZero ((p : ℕ) : ℂ_[p])] {a : FXˣ} {D : TauCeti.Divisor ℂ_[p] FX}
    (ha : TauCeti.Divisor.principal hFX a = (p : ℤ) • D)
    (P : AddSubgroup.torsionBy ((ofTC 𝒥.J).Point ℂ_[p]) (p : ℤ))
    (hP : (P : (ofTC 𝒥.J).Point ℂ_[p]) = AbelKummer.abelSum ab.α D)
    (h : ∀ s : Torsion 𝒥 ℂ_[p] (p ^ b), χ' s = 0 →
      ∀ x : AddSubgroup.torsionBy ((ofTC 𝒥.J).Point ℂ_[p]) (p : ℤ),
        (x : (ofTC 𝒥.J).Point ℂ_[p]) = p ^ (b - 1) • (s : (ofTC 𝒥.J).Point ℂ_[p]) →
          ab.weilPairing p x P = 0) :
    ∃ y : FDχ, y ^ p = algebraMap FX FDχ a := by
  obtain ⟨_, _⟩ := hηX
  obtain ⟨_, _⟩ := hηχ
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpb : 0 < p ^ b := pow_pos (Nat.pos_of_ne_zero hp0) b
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero FDχ := charZero_of_injective_algebraMap (algebraMap ℂ_[p] FDχ).injective
  obtain ⟨FC, _, _, _, _, ηC, hC, _, _, _, hσ⟩ := qχ.exists_galois_translateT hpb ηX ηχ hχX
  obtain ⟨L, _, _, _, _, ⟨ι⟩, u, hu⟩ :=
    exists_isGalois_root (FD := FDχ) (FC := FC) hp0 (algebraMap FX FDχ a)
  -- the algebra structures on `L`
  let : Algebra FC L := ι.toRingHom.toAlgebra
  have : IsScalarTower FDχ FC L := IsScalarTower.of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  let : Algebra ℂ_[p] L := ((algebraMap FDχ L).comp (algebraMap ℂ_[p] FDχ)).toAlgebra
  have : IsScalarTower ℂ_[p] FDχ L := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra FX L := ((algebraMap FDχ L).comp (algebraMap FX FDχ)).toAlgebra
  have : IsScalarTower FX FDχ L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower ℂ_[p] FX L := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap FDχ L (algebraMap ℂ_[p] FDχ c) =
      algebraMap FDχ L (algebraMap FX FDχ (algebraMap ℂ_[p] FX c))
    rw [← IsScalarTower.algebraMap_apply ℂ_[p] FX FDχ]
  have : FiniteDimensional FX L := Module.Finite.trans FDχ L
  have hL : TauCeti.IsFunctionField ℂ_[p] L := hFX.finite_extension
  have : IsProper ((baseChangeOver K ℂ_[p]).obj (cover 𝒥 z (p ^ b))).hom :=
    isProper_cover_baseChange 𝒥 z ℂ_[p] hpb
  -- the generic point of `C_b` over `L`
  let ηL : SAV.spec ℂ_[p] L ⟶ (baseChangeOver K ℂ_[p]).obj (cover 𝒥 z (p ^ b)) :=
    SAV.specMap (ι.restrictScalars ℂ_[p]) ≫ ηC
  have hηL : ηL ≫ (baseChangeOver K ℂ_[p]).map (toCurve 𝒥 z (p ^ b) ≫
      (curveSelfIso (X := X)).hom) = SAV.specMap (IsScalarTower.toAlgHom ℂ_[p] FX L) ≫ ηX := by
    simp only [ηL, Category.assoc]
    rw [← qχ.π_toCurve_assoc, Functor.map_comp, reassoc_of% hC, hχX, ← Category.assoc,
      ← Category.assoc, ← SAV.specMap_comp, ← SAV.specMap_comp]
    exact congrArg (SAV.specMap · ≫ ηX) (AlgHom.ext fun x ↦ ι.commutes (algebraMap FX FDχ x))
  -- the Jacobian coordinates `β` of the centres
  let β : TauCeti.Place ℂ_[p] L → (ofTC 𝒥.J).Point ℂ_[p] :=
    fun R ↦ jacCoord 𝒥 z (toBase (placeCentre hL ηL R))
  have hβ (R : TauCeti.Place ℂ_[p] L) :
      ab.α (R.restrict ℂ_[p] FX) = (p ^ (b - 1) * p) • β R + 0 := by
    rw [add_zero, hα, centreAbel_restrict hFX ηX hL ηL hηL R, ← pow_succ, Nat.sub_add_cancel hb]
  have hβp (w : Lˣ) : AbelKummer.abelSum β (TauCeti.Divisor.principal hL w) = 0 :=
    abelSum_jacCoord_principal hL ηL w
  have hD : TauCeti.Divisor.degree D = 0 := by
    have h1 := TauCeti.Divisor.degree_principal hFX a
    rw [ha, TauCeti.Divisor.degree_zsmul] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hp0)
  -- every automorphism of `L / F_{D_χ}` fixes the root `u`
  have hfix (τ' : L ≃ₐ[FDχ] L) : τ' u = u := by
    obtain ⟨t, ht, hgt⟩ := hσ (τ'.restrictNormal FC)
    let τ : L ≃ₐ[FX] L := τ'.restrictScalars FX
    let e : (baseChangeOver K ℂ_[p]).obj (cover 𝒥 z (p ^ b)) ≅
        (baseChangeOver K ℂ_[p]).obj (cover 𝒥 z (p ^ b)) :=
      { hom := translateT 𝒥 z t
        inv := translateT 𝒥 z (-t)
        hom_inv_id := by rw [translateT_add, add_neg_cancel, translateT_zero]
        inv_hom_id := by rw [translateT_add, neg_add_cancel, translateT_zero] }
    have hg : SAV.specMap ((τ : L →ₐ[FX] L).restrictScalars ℂ_[p]) ≫ ηL = ηL ≫ e.hom := by
      have hc : ((τ : L →ₐ[FX] L).restrictScalars ℂ_[p]).comp (ι.restrictScalars ℂ_[p]) =
          (ι.restrictScalars ℂ_[p]).comp
            ((τ'.restrictNormal FC : FC →ₐ[FDχ] FC).restrictScalars ℂ_[p]) :=
        AlgHom.ext fun x ↦ (AlgEquiv.restrictNormal_commutes τ' FC x).symm
      change SAV.specMap _ ≫ SAV.specMap (ι.restrictScalars ℂ_[p]) ≫ ηC =
        (SAV.specMap (ι.restrictScalars ℂ_[p]) ≫ ηC) ≫ translateT 𝒥 z t
      rw [← Category.assoc, ← SAV.specMap_comp, hc, SAV.specMap_comp, Category.assoc, hgt,
        Category.assoc]
    have hτ (R : TauCeti.Place ℂ_[p] L) : β (Standard.deckPlace τ R) =
        β R + ((-t : Torsion 𝒥 ℂ_[p] (p ^ b)) : (ofTC 𝒥.J).Point ℂ_[p]) := by
      simp only [β]
      rw [placeCentre_deckPlace hL ηL τ e hg R]
      exact jacCoord_toBase_translateT _ (-t)
    let x : AddSubgroup.torsionBy ((ofTC 𝒥.J).Point ℂ_[p]) (p : ℤ) :=
      ⟨p ^ (b - 1) • ((-t : Torsion 𝒥 ℂ_[p] (p ^ b)) : (ofTC 𝒥.J).Point ℂ_[p]),
        AddSubgroup.torsionBy.nsmul_iff.mpr (by
          rw [smul_smul, ← pow_succ', Nat.sub_add_cancel hb]
          exact Torsion.nsmul (-t))⟩
    have h0 : ab.weilPairing p x P = 0 :=
      h (-t) (by rw [map_neg, AddMonoidHom.mem_ker.mp ht, neg_zero]) x rfl
    exact Standard.apply_root_eq_of_weilPairing_eq_zero hL ab β 0 hβ hβp τ _ hτ hD ha hu rfl hP h0
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed u).mpr hfix)
  refine ⟨y, (algebraMap FDχ L).injective ?_⟩
  rw [map_pow, hy, hu]


end SectionConjecture.SplitPieces
