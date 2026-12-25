import SectionConjecture.PartI.SplitIsogeny
import SectionConjecture.PartI.RowCoverPullback
import SectionConjecture.PartI.BoundedDifferent
import SectionConjecture.PartI.SplitSpecialFibreGlue
import SectionConjecture.Standard.MultiplicativeTate
import SectionConjecture.Standard.PoincareFactorization

/-!
# The cyclic cover `D_χ` of a row and `D_{χ,n} = D_χ ×_X Y_n` (#1817)

Draft §4, `splitlocal.tex` l.98–113, the first steps of the proof of
`SplitPieces.exists_specialFibre_splitting_row`, and the last one (l.151–156): "Choose one
representative `χ` per unit orbit of rows `L/p^bL → ℤ/p^b` nonzero modulo `p` on `W`. Extend it to
`T_b` using any module splitting. Let `D_χ → X` be the cyclic cover for this extension. […] Let
`D_{χ,n} = D_χ ×_X Y_n`, `q_χ : Z_n → D_{χ,n}`. In the map from `T` to `ℤ/p^b ⊕ U/p^nU` the first
coordinate is still onto on `L`. Consequently the product is geometrically connected, and `q_χ`
realizes the quotient by `ker χ`."

Here `T_b = J[p^b](ℂ_p) = T/p^bT`, and the covers are quotients of the local covers `C_N` by groups
of translations (`CoverQuotient`): `D_χ = C_b / ker χ'` for the extension `χ' : T_b → ℤ/p^b` of a
row `χ₀ : L → ℤ/p^b`, `Y_n = C_n / L_n` (`YQuotient`) and `D_{χ,n} = C_n / rowSubgroup χ` for the
row `χ` of `A = L/p^bL ⊆ T_{b,n}` that restricts to `χ₀`.

* `isPullback_rowCover` (l.104–113): `D_{χ,n} = D_χ ×_X Y_n` for a selected row (the extension
  `χ'` exists by `SplitPieces.exists_row_extension`, l.99–100);
* `GoodModel.exists_pow_comp_eq_comp_of_points` (l.151–156): on a geometric special fibre, the
  central factor `ε` factors through `G₀` up to isogeny once it does on `κ̄`-points, by Poincaré
  reducibility (`Standard.exists_pow_comp_eq_comp_of_points`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Pointwise MonObj

namespace SectionConjecture

section SpecialFibre

variable {k : Type} [Field k] {O : ValuationSubring k}

open MonoidalCategory in
open scoped CategoryTheory.Obj in
/-- **The central factor factors through `G₀` up to isogeny** (splitlocal.tex l.151–156): on the
geometric special fibre `𝒜₀` of a good model, let `ε` be an endomorphism with
`Σ_{i ∈ s} u_i + ε = 1` for homomorphisms `u_i` (so `ε` is a homomorphism), and let `G` be an
endomorphism of `𝒜` whose reduction `G₀` contains the image of `ε` on `κ̄`-points. Then
`ε [d] = ρ G₀` for some `ρ` and `d > 0`, by Poincaré reducibility
(`Standard.exists_pow_comp_eq_comp_of_points`). -/
theorem _root_.SAV.AbVar.GoodModel.exists_pow_comp_eq_comp_of_points {A : SAV.AbVar k}
    (𝒜 : A.GoodModel O) {I : Type*} (s : Finset I)
    {u : I → (𝒜.specialFibre ⟶ 𝒜.specialFibre)} (hu : ∀ i, IsMonHom (u i))
    {ε : 𝒜.specialFibre ⟶ 𝒜.specialFibre} (hε : (∏ i ∈ s, u i) * ε = 𝟙 _)
    {G : 𝒜.sch ⟶ 𝒜.sch} [IsMonHom G]
    (h : ∀ x : 𝟙_ (Over (Spec (.of (AlgebraicClosure (IsLocalRing.ResidueField O))))) ⟶
        𝒜.specialFibre,
      ∃ y : 𝟙_ (Over (Spec (.of (AlgebraicClosure (IsLocalRing.ResidueField O))))) ⟶
          𝒜.specialFibre,
        x ≫ ε = y ≫ (Over.pullback (specialPoint O)).map G) :
    ∃ (ρ : 𝒜.specialFibre ⟶ 𝒜.specialFibre) (d : ℕ), 0 < d ∧
      ((𝟙 𝒜.specialFibre) ^ d) ≫ ε = ρ ≫ (Over.pullback (specialPoint O)).map G := by
  have := 𝒜.isMonHom_of_prod_mul_eq_id s hu hε
  have : Smooth 𝒜.specialFibre.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd 𝒜.sch.hom (specialPoint O)))
  have : IsProper 𝒜.specialFibre.hom :=
    inferInstanceAs (IsProper (Limits.pullback.snd 𝒜.sch.hom (specialPoint O)))
  have : GeometricallyConnected 𝒜.specialFibre.hom :=
    inferInstanceAs (GeometricallyConnected (Limits.pullback.snd 𝒜.sch.hom (specialPoint O)))
  obtain ⟨ρ, d, -, hd, hρ⟩ := Standard.exists_pow_comp_eq_comp_of_points ε
    ((Over.pullback (specialPoint O)).map G) h
  exact ⟨ρ, d, hd, hρ⟩

end SpecialFibre

namespace SplitPieces

open LocalCover SplitLocal SplitIsog CpExt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **`D_{χ,n} = D_χ ×_X Y_n`** (splitlocal.tex l.104–113). Let `χ' : J[p^b](ℂ_p) → ℤ/p^b`
extend a row `χ₀ : L → ℤ/p^b`, and let `χ` be the row of `A = L/p^bL ⊆ T_{b,n}` that restricts to
`χ₀`, selected by `W = T_mult + pL`, for some `n ≥ b`. For quotients
`D_{χ,n} = C_n / rowSubgroup χ`, `D_χ = C_b / ker χ'` and `Y_n = C_n / L_n`, the square of
`D_{χ,n} → Y_n`, `D_{χ,n} → D_χ` (induced by `C_n → C_b`, `u ↦ p^{n-b} u`), `Y_n → X` and
`D_χ → X` is a pullback. The case `n = b` is included.

Why it is true: as quotients of `C_n` by subgroups of `G = J[p^n](ℂ_p) = T/p^nT`,
`D_χ = C_n / H₁` with `H₁` the preimage of `ker χ'` under `p^{n-b} : J[p^n] → J[p^b]`,
`Y_n = C_n / L_n` and `D_{χ,n} = C_n / (H₁ ∩ L_n)`: `rowSubgroup χ` is the image of `ker χ₀ ⊆ L`,
and an element of `L` lies in `H₁` exactly when `χ₀` kills it. A selected row takes a unit value
on some `a ∈ A` (it is nonzero on some `p^{b-1} a`), so `χ₀` is onto, and so is `χ'` on the image
of `L`; hence `H₁ + L_n = G` ("In the map from `T` to `ℤ/p^b ⊕ U/p^nU` the first coordinate is
still onto on `L`. Consequently the product is geometrically connected, and `q_χ` realizes the
quotient by `ker χ`", l.108–113). The map from `C_n / (H₁ ∩ L_n)` to the fibre product of
`C_n / H₁` and `C_n / L_n` over `C_n / G = X` is a map of finite étale covers of `X`
(characteristic `0`). Over `ℂ_p` it is bijective on geometric fibres, since
`G / (H₁ ∩ L_n) → G / H₁ × G / L_n` is bijective when `H₁ + L_n = G`; hence it is an isomorphism,
already over `K`.

This needs further decomposition. -/
theorem isPullback_rowCover (K : IntermediateField k ℂ_[p]) {X : SmoothProjCurve K}
    {𝒥 : X.AbelJacobiSystem} {z : X.Point K}
    {𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p]))} {b n : ℕ} (hn : b ≤ n)
    {χ₀ : connected 𝒥 z 𝒢 (comap_padicComplexInt p) p →+ ZMod (p ^ b)}
    {χ' : Torsion 𝒥 ℂ_[p] (p ^ b) →+ ZMod (p ^ b)}
    (hχ' : ∀ x : connected 𝒥 z 𝒢 (comap_padicComplexInt p) p,
      χ' (torsionPoint 𝒥 p b x) = χ₀ x)
    {χ : Row 𝒢 (comap_padicComplexInt p) p b n}
    (hχ : ∀ x : connected 𝒥 z 𝒢 (comap_padicComplexInt p) p,
      χ ⟨(levelSubmodule 𝒥 z 𝒢 (comap_padicComplexInt p) p b n).mkQ x,
        Submodule.mem_map_of_mem x.2⟩ = χ₀ x)
    (hsel : RowCharacters.IsSelected (wSel 𝒢 (comap_padicComplexInt p) p b n
      (Standard.multTate (ofTC 𝒥.J) (PadicComplexInt p) p ⊔
        (p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p)) χ)
    (qD : CoverQuotient 𝒥 z ℂ_[p] (p ^ n) (rowSubgroup χ))
    (qχ : CoverQuotient 𝒥 z ℂ_[p] (p ^ b) χ'.ker)
    (qY : YQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p n)
    (h₁ : (rowSubgroup χ).map (torsionMap 𝒥 (mul_one (p ^ n)).symm) ≤
      subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n)
    (h₂ : (rowSubgroup χ).map (torsionMap 𝒥 (pow_mul_pow_sub p hn).symm) ≤ χ'.ker) :
    IsPullback (qD.map qY (mul_one (p ^ n)).symm h₁) (qD.map qχ (pow_mul_pow_sub p hn).symm h₂)
      qY.toCurve qχ.toCurve := by
  have : CharZero K := RingHom.charZero (algebraMap K ℂ_[p])
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let L := connected 𝒥 z 𝒢 (comap_padicComplexInt p) p
  -- `p^{n-b}` takes `l mod p^n` to `l mod p^b`
  have hmap (l : tate 𝒥 ℂ_[p] p) : torsionMap 𝒥 (pow_mul_pow_sub p hn).symm
      (torsionPoint 𝒥 p n l) = torsionPoint 𝒥 p b l :=
    Subtype.ext ((coe_torsionMap _ _).trans
      (TauCeti.TateModule.coe_proj_eq_pow_sub_nsmul l hn).symm)
  -- `L_n ∩ (p^{n-b})⁻¹ ker χ' ⊆ rowSubgroup χ`: on `L`, `χ' ∘ p^{n-b}` is `χ₀`
  have hker : ∀ t ∈ subgroupOf 𝒥 p L n,
      torsionMap 𝒥 (pow_mul_pow_sub p hn).symm t ∈ χ'.ker → t ∈ rowSubgroup χ := by
    rintro _ ⟨l, hl, rfl⟩ h0
    have h0' : χ₀ ⟨l, hl⟩ = 0 := by
      rw [← hχ' ⟨l, hl⟩, ← hmap]
      exact h0
    exact ⟨l, ⟨⟨_, Submodule.mem_map_of_mem hl⟩, (hχ ⟨l, hl⟩).trans h0', rfl⟩, rfl⟩
  -- `p^{n-b} L_n + ker χ' = J[p^b]`: `χ₀` takes the value `1`
  obtain ⟨l₀, hl₀⟩ := SplitIsog.exists_rowChar_eq_one hn hsel
  have hsurj : ∀ s : Torsion 𝒥 ℂ_[p] (p ^ b), ∃ t ∈ subgroupOf 𝒥 p L n,
      s - torsionMap 𝒥 (pow_mul_pow_sub p hn).symm t ∈ χ'.ker := by
    intro s
    refine ⟨(χ' s).val • torsionPoint 𝒥 p n l₀,
      AddSubgroup.nsmul_mem _ (AddSubgroup.mem_map_of_mem _ l₀.2) _, ?_⟩
    rw [AddMonoidHom.mem_ker, map_sub, map_nsmul, map_nsmul, hmap, hχ', ← hχ, hl₀,
      nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, sub_self]
  exact isPullback_toCurve_of_coverQuotient (pow_pos hp n) (pow_mul_pow_sub p hn).symm
    (qY.map_torsionGalois_le (pow_pos hp n)) (qχ.map_torsionGalois_le (pow_pos hp b)) hker hsurj
    qD qY qχ
    (by rw [CoverQuotient.π_map, LocalCover.map_one, Category.id_comp])
    (CoverQuotient.π_map _ _ _ _)

end SplitPieces

end SectionConjecture
