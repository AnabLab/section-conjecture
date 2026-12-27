import SectionConjecture.PartI.SplitIsogeny
import SectionConjecture.PartI.SplitResidueSteps
import SectionConjecture.PartI.BoundedDifferent
import SectionConjecture.PartI.MetroResidueDisk
import SectionConjecture.Standard.GoodReductionValuations
import SectionConjecture.Standard.MultiplicativeTate

/-!
# The residue valuations of the covers `D_{χ,n}` (steps (b), (b′), (c) of #1977)

`exists_residueValuations_of_isPullback` collects what draft §3 (`metrodisks.tex`) and the pullback
along the étale tower (`splitlocal.tex` l.115–146) say about the reduction of the covers
`D_{χ,n} = D_χ ×_X Y_n` of one row, in the language of valuations:
* a finite set `ws` of type-II valuations of the function field `F` of `D_{χ,n}` over `ℂ_p`, with
  `Σ_{w ∈ ws} g(κ(w)) = g(F)`, all defined over every finite `E ⊇ E₀` (one `E₀` for all `n`);
* a central `w₀ ∈ ws` fixed by the deck translations of `L_n`, which act trivially on `κ(w₀)`;
* for every other `w ∈ ws` an isomorphism of `κ(w)` with the residue field of one of finitely many
  valuations of the function field of `D_χ`, fixed before `n`.

Together with S1 (`Standard.exists_goodModel_specialFibre_splitting`) this gives
`SplitPieces.exists_specialFibre_splitting_of_isPullback` (#1977).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TauCeti.AlgebraicGeometry
open scoped Pointwise

namespace SectionConjecture

namespace SplitPieces

open LocalCover SplitLocal SplitIsog SmoothProjCurve CpExt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]

set_option maxHeartbeats 400000 in
/-- **The residue valuations of the covers of one row** (steps (b), (b′), (c) of #1977;
`splitlocal.tex` l.115–146, `metrodisks.tex` l.80–215). Setting of
`exists_specialFibre_splitting_of_isPullback`: `K ⊆ ℂ_p` finite over `k`, `χ₀ : L → ℤ/p^b` a row,
`χ'` an extension of `χ₀` to `J[p^b](ℂ_p)`, and `D_χ = C_b / ker χ'` its cyclic cover of `X`, with
function field `F_{D_χ}` over `ℂ_p`.

There are a finite `E₀ ⊆ ℂ_p` over `k` and a finite set `ws_N` of valuations of `F_{D_χ}` over
`𝒪_{ℂ_p}`, whose residue fields are function fields over `κ = 𝔽̄_p` of `p`-rank `0`, such that
the following holds for every finite `E ⊇ K, E₀` in `ℂ_p`, every `n ≥ b`, every selected row `χ`
restricting to `χ₀`, and all quotients `D_{χ,n} = C_n / rowSubgroup χ` and `Y_n = C_n / L_n` with
`D_{χ,n} = D_χ ×_X Y_n`. Let `F_K` and `F` be the function fields of `D_{χ,n}` over `K` and
over `ℂ_p`, through compatible generic points, and `F_E ⊆ F` the one over `E`. Then there is a
finite set `ws` of valuations of `F` over `𝒪_{ℂ_p}` such that:
* their residue fields are function fields over `κ`, with `Σ_{w ∈ ws} g(κ(w)) = g(F)`, and
  `g(F) ≥ 2`;
* each `w ∈ ws` is defined over `E` (`Standard.IsDefinedOver`);
* there is a central `w₀ ∈ ws`; every other `w ∈ ws` has `κ(w) ≅ κ(v)` for some `v ∈ ws_N`;
* every deck translation by `t ∈ L_n` acts on `F` by an automorphism `τ` that fixes `w₀` and acts
  trivially on `κ(w₀)`.

Proof (the steps of the plan on #1977):
* (b) `F_{D_χ} = F_X(f^{1/p^b})` by Kummer theory, with `f` a unit at the valuation `O_X` of the
  special fibre of the good model of `X` and `f̄` not a `p`-th power, since the selected row has
  nonzero special Kummer class modulo `p` (the definition of `W`). D3
  (`exists_residueCurves_kummer`) gives the residue valuations `ws_χ` of `F_{D_χ}`: a central
  `w₀` over `O_X` and the others, of `p`-rank `0`, which form `ws_N`. Its input `hgenus` is
  `Standard.genus_residueField_eq_of_isSpecialFibreValuation` (#1031).
* (b′) D3's valuations are defined over a finite `E₀`: each is an extension of `O_X` or of the
  Gauss point of a disk, and over each of these the residue degrees add up to `p^b`. With the disk
  data in a finite extension, the fundamental inequality forces `e = 1`, and density gives the
  residues.
* (c) D4 (`exists_residueCurves_pullback`, #1012, #1065) for the étale pullback along
  `𝒴_n → 𝒳` (`exists_finiteEtaleCover`): the valuations `ws` of `F`, defined over the same `E`,
  with `w₀` the only valuation over `O_{Y_n}` and `κ(w₀)` purely inseparable over `κ(O_{Y_n})`.
  Every other `w ∈ ws` lies over some `v ∈ ws_N` with `κ(w) ≅ κ(v)`.
* The deck translations by `L_n` fix `F_{Y_n} ⊆ F`, since `D_{χ,n} → Y_n` is invariant under
  them. So they fix `w₀`, the only valuation over `O_{Y_n}`, and act trivially on `κ(w₀)`, which
  is purely inseparable over `κ(O_{Y_n})`.
* `g(F) ≥ g(X) ≥ 2` by Riemann–Hurwitz.

For rows that are not selected the statement is vacuous.

Proof: from `exists_kummer_of_isSelected` ((b)), D3 (`exists_residueCurves_kummer`),
`exists_isDefinedOver_of_finite` ((b′)) and `exists_residueValuations_of_level` ((c)). -/
theorem exists_residueValuations_of_isPullback (K : IntermediateField k ℂ_[p])
    [FiniteDimensional k K] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) (z : X.Point K)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (hp : 2 * (ofTC 𝒥.J).dimNat < p)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap K ℂ_[p]))) (hf : 0 < 𝒢.jac.pRank p)
    {b : ℕ} (hb : 1 ≤ b)
    (hsplit : ∀ σ : ℂ_[p] ≃ₐ[K] ℂ_[p], ∀ t : tate 𝒥 ℂ_[p] p,
      galoisTate 𝒥 p σ t - t ∈ ((p : ℤ_[p]) ^ b) • (⊤ : Submodule ℤ_[p] (tate 𝒥 ℂ_[p] p)))
    (χ₀ : connected 𝒥 z 𝒢 (comap_padicComplexInt p) p →+ ZMod (p ^ b))
    (χ' : Torsion 𝒥 ℂ_[p] (p ^ b) →+ ZMod (p ^ b))
    (hχ' : ∀ x : connected 𝒥 z 𝒢 (comap_padicComplexInt p) p,
      χ' (torsionPoint 𝒥 p b x) = χ₀ x)
    (qχ : CoverQuotient 𝒥 z ℂ_[p] (p ^ b) χ'.ker)
    {FDχ : Type} [Field FDχ] [Algebra ℂ_[p] FDχ]
    (ηχ : SAV.spec ℂ_[p] FDχ ⟶ qχ.curve.baseChange ℂ_[p]) (hηχ : Flat ηχ.left ∧ Mono ηχ.left) :
    ∃ E₀ : IntermediateField k ℂ_[p], FiniteDimensional k E₀ ∧
    ∃ wsN : Finset (OverInt p FDχ),
      (∀ v ∈ wsN, TauCeti.IsFunctionField (κ p) (ResidueField v.1)) ∧
      (∀ v ∈ wsN, ∀ hv : TauCeti.IsFunctionField (κ p) (ResidueField v.1),
        Standard.funFieldPRank p hv = 0) ∧
      ∀ (E : IntermediateField k ℂ_[p]) (_ : FiniteDimensional k E) (_ : Algebra K E)
        (_ : IsScalarTower K E ℂ_[p]), E₀ ≤ E →
      ∀ n (hn : b ≤ n) (χ : Row 𝒢 (comap_padicComplexInt p) p b n),
        (∀ x : connected 𝒥 z 𝒢 (comap_padicComplexInt p) p,
          χ ⟨(levelSubmodule 𝒥 z 𝒢 (comap_padicComplexInt p) p b n).mkQ x,
            Submodule.mem_map_of_mem x.2⟩ = χ₀ x) →
        RowCharacters.IsSelected (wSel 𝒢 (comap_padicComplexInt p) p b n
          (Standard.multTate (ofTC 𝒥.J) (PadicComplexInt p) p ⊔
            (p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p)) χ →
        ∀ (qD : CoverQuotient 𝒥 z ℂ_[p] (p ^ n) (rowSubgroup χ))
          (qY : YQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p n)
          (h₁ : (rowSubgroup χ).map (torsionMap 𝒥 (mul_one (p ^ n)).symm) ≤
            subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n)
          (h₂ : (rowSubgroup χ).map (torsionMap 𝒥 (pow_mul_pow_sub p hn).symm) ≤ χ'.ker),
          IsPullback (qD.map qY (mul_one (p ^ n)).symm h₁)
            (qD.map qχ (pow_mul_pow_sub p hn).symm h₂) qY.toCurve qχ.toCurve →
        ∀ {FK : Type} [Field FK] [Algebra K FK] (_ : IsCurveFunctionField K FK)
          (ηK : SAV.spec K FK ⟶ qD.curve.toOver) (_ : Flat ηK.left ∧ Mono ηK.left)
          {F : Type} [Field F] [Algebra ℂ_[p] F] [Algebra FK F] [IsScalarTower K FK F]
          (_ : IsCurveFunctionField ℂ_[p] F)
          (_ : IntermediateField.adjoin ℂ_[p] (Set.range (algebraMap FK F)) = ⊤)
          (ηΩ : SAV.spec ℂ_[p] F ⟶ qD.curve.baseChange ℂ_[p]) (_ : Flat ηΩ.left ∧ Mono ηΩ.left)
          (_ : ηΩ.left ≫ pullback.fst _ _ =
            Spec.map (CommRingCat.ofHom (algebraMap FK F)) ≫ ηK.left)
          {FE : Type} [Field FE] [Algebra E FE] [Algebra FE F] [IsScalarTower E FE F]
          (_ : Set.range (algebraMap FE F) =
            (Subfield.closure (Set.range (algebraMap FK F) ∪ Set.range (algebraMap E F)) :
              Set F)),
        ∃ ws : Finset (OverInt p F), ∃ w₀ ∈ ws,
          (∀ w ∈ ws, TauCeti.IsFunctionField (κ p) (ResidueField w.1)) ∧
          ∑ w ∈ ws, TauCeti.genus (κ p) (ResidueField w.1) = TauCeti.genus ℂ_[p] F ∧
          2 ≤ TauCeti.genus ℂ_[p] F ∧
          (∀ w ∈ ws, Standard.IsDefinedOver E FE w.1 w.2) ∧
          (∀ w ∈ ws, w ≠ w₀ →
            ∃ v ∈ wsN, Nonempty (ResidueField w.1 ≃ₐ[κ p] ResidueField v.1)) ∧
          ∀ t ∈ subgroupOf 𝒥 p (connected 𝒥 z 𝒢 (comap_padicComplexInt p) p) n,
            ∃ τF : F ≃ₐ[ℂ_[p]] F,
              ηΩ ≫ (qD.deck (Multiplicative.ofAdd t)).hom = SAV.specMap τF.toAlgHom ≫ ηΩ ∧
              w₀.1.comap (τF : F →+* F) = w₀.1 ∧
              ∀ x ∈ w₀.1, w₀.1.valuation (τF x - x) < 1 := by
  classical
  have : IsScalarTower ℚ_[p] K ℂ_[p] := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional ℚ_[p] K := Module.Finite.trans k K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  -- the case split on the existence of a selected row restricting to `χ₀`
  by_cases hex : ∃ n, b ≤ n ∧ ∃ χ : Row 𝒢 (comap_padicComplexInt p) p b n,
      (∀ x : connected 𝒥 z 𝒢 (comap_padicComplexInt p) p,
        χ ⟨(levelSubmodule 𝒥 z 𝒢 (comap_padicComplexInt p) p b n).mkQ x,
          Submodule.mem_map_of_mem x.2⟩ = χ₀ x) ∧
      RowCharacters.IsSelected (wSel 𝒢 (comap_padicComplexInt p) p b n
        (Standard.multTate (ofTC 𝒥.J) (PadicComplexInt p) p ⊔
          (p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p)) χ
  swap
  · refine ⟨⊥, inferInstance, ∅, by simp, by simp, ?_⟩
    intro E _ _ _ _ n hn χ hres hsel
    exact absurd ⟨n, hn, χ, hres, hsel⟩ hex
  have hp2 : p ≠ 2 := by omega
  -- `X` over `ℂ_p`, its good model `𝒳` and the valuation `O_X` of the special fibre
  obtain ⟨-, -, -, FX, _, _, -, -, ηX, -, hFX, -, -, -, hηX, -⟩ :=
    X.exists_functionField_baseChange ℂ_[p]
  have hFXt : TauCeti.IsFunctionField ℂ_[p] FX :=
    (X.baseChangeCurve ℂ_[p]).isFunctionField_of_flat_mono ηX hηX
  let 𝒳 : (X.baseChangeCurve ℂ_[p]).GoodModel (PadicComplexInt p) :=
    𝒢.curve.toPadicComplexInt (X.baseChangeCurve ℂ_[p]) (Iso.refl _)
  obtain ⟨OX, hOX, hOX0⟩ := GoodModel.exists_isSpecialFibreValuation hFXt 𝒳 ηX hηX
  have hgX := Standard.genus_residueField_eq_of_isSpecialFibreValuation hFXt 𝒳 ηX hηX OX hOX hOX0
  have hgenX : TauCeti.genus ℂ_[p] FX = (ofTC 𝒥.J).dimNat := by
    rw [← genus_eq_tauCeti, ← JacobianGenus.dimNat_eq_genus hFX (X.baseChangeCurve ℂ_[p]) ηX hηX
      (𝒥.baseChange ℂ_[p])]
    exact SAVGoodModel.dimNat_baseChange_jacobian 𝒥
  -- `D_χ`: its function field over `K`, and `F_X → F_{D_χ}`
  obtain ⟨FKχ, _, _, _, _, ηKχ, hFKχ, hFDχ, hgenχ, hηKχ, hχK⟩ :=
    qχ.curve.exists_baseField ηχ hηχ
  have hsχ : Surjective qχ.toCurve.left :=
    qχ.surjective_toCurve (pow_pos (Fact.out : p.Prime).pos b)
  have hiso : IsIso (curveSelfIso (X := X)).hom.left :=
    inferInstanceAs (IsIso ((Over.forget _).map (curveSelfIso (X := X)).hom))
  let gχ : (qχ.curve.baseChangeCurve ℂ_[p]).toOver ⟶ (X.baseChangeCurve ℂ_[p]).toOver :=
    (baseChangeOver K ℂ_[p]).map (qχ.toCurve ≫ (curveSelfIso (X := X)).hom)
  have : Surjective gχ.left := by
    have : Surjective (qχ.toCurve ≫ (curveSelfIso (X := X)).hom).left := by
      rw [Over.comp_left]; infer_instance
    exact MorphismProperty.of_isPullback (isPullback_overPullback_map _ _) this
  have hφχ' := @exists_algHom_of_surjective ℂ_[p] _ (qχ.curve.baseChangeCurve ℂ_[p])
    (X.baseChangeCurve ℂ_[p]) gχ this FDχ FX _ _ _ _ ηχ hηχ ηX hηX
  obtain ⟨φχ, hφχ⟩ := hφχ'
  let : Algebra FX FDχ := φχ.toRingHom.toAlgebra
  have : IsScalarTower ℂ_[p] FX FDχ :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (φχ.commutes c).symm
  -- (b) and D3
  have hb' := exists_kummer_of_isSelected p K 𝒢 hf hb hsplit χ₀ χ' hχ' qχ hex hFXt ηX hηX OX
    hOX ηχ hηχ hφχ
  obtain ⟨f, hfX, hdiv, hnp, pb, hu, hdim⟩ := hb'
  have hD3 := exists_residueCurves_kummer p hFXt OX (X.baseChangeCurve ℂ_[p]) 𝒳 ηX hηX hOX hOX0
    hgX (by rw [hgenX]; exact hp) f hfX hdiv hnp pb hu hdim
  obtain ⟨ws, hwsF, hwsg, w₀, hw₀, hw₀X, -, hws0⟩ := hD3
  -- (b′)
  have hb'' := exists_isDefinedOver_of_finite p K hFKχ hFDχ hgenχ ws hwsF
  obtain ⟨E₀, hE₀, hdefE⟩ := hb''
  have hgFX : 2 ≤ TauCeti.genus ℂ_[p] FX := by rw [hgenX]; exact hg
  refine ⟨E₀, hE₀, ws.erase w₀, fun v hv ↦ hwsF v (Finset.mem_of_mem_erase hv),
    fun v hv ↦ hws0 v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv), ?_⟩
  intro E hE _ _ hE₀E n hn χ hres hsel qD qY h₁ h₂ hpb FK _ _ hFK ηK hηK F _ _ _ _ hF hgen ηΩ
    hηΩ hΩK FE _ _ _ _ hFE
  -- D4 at level `n`
  have hn' := exists_residueValuations_of_level p K hp2 E ηX hηX hFX hgFX OX hOX hOX0 hgX hn qχ
    qD qY h₁ h₂ hpb ηKχ hηKχ ηχ hηχ hFDχ hχK hφχ ηK hηK hF ηΩ hηΩ hΩK hFE f hfX hnp pb hu hdim ws
    hwsF hwsg w₀ hw₀ hw₀X hws0 (hdefE E hE hE₀E)
  obtain ⟨ws', w₀', hw₀', hF', hsum', hg', hdef', hiso', hdeck'⟩ := hn'
  refine ⟨ws', w₀', hw₀', hF', hsum', hg', hdef', fun w hw hne ↦ ?_, hdeck'⟩
  obtain ⟨v, hv, hvne, he⟩ := hiso' w hw hne
  exact ⟨v, Finset.mem_erase.mpr ⟨hvne, hv⟩, he⟩

end SplitPieces

end SectionConjecture
