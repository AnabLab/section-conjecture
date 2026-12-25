import SectionConjecture.Standard.GoodReductionDescent.Semilinear

/-!
# Sections over the generic fibre which extend to the model

Let `𝒵` be a good model of `A_T` over a discrete valuation ring `R` of `T`, and `M` a line bundle on
`𝒵` with a section `s'` which does not vanish at the generic point `η` of the special fibre.

* `exists_extension_iff`: a section `τ` of `M` over `A_T` extends to `𝒵` if and only if the rational
  function `τ / s'` is regular at `η`.
* `exists_extension_twist`: if `(M, s')` restricts to the pullback of a line bundle with a section
  on `A`, the sections of `M` over `A_T` which extend to `𝒵` are stable under the semilinear action
  of the automorphisms of `T` over `k` that preserve `R`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open IsLocalRing (closedPoint)
open LineBundle Scheme

namespace SectionConjecture.Standard.GoodReductionDescent

theorem rawMap_rawMap {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (s : Z.Raw) :
    f.rawMap (g.rawMap s) = (f ≫ g).rawMap s := by
  rw [Scheme.Hom.comp_rawMap]
  rfl

theorem lineMap_lineMap {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (L : Z.Line) :
    f.lineMap (g.lineMap L) = (f ≫ g).lineMap L := by
  rw [Scheme.Hom.comp_lineMap]
  rfl

theorem rawMap_apply_congr {X Y : Scheme.{0}} (f : X ⟶ Y) {x : X} {y : Y} (h : f x = y)
    {a b : Y.Raw} (e : a y = b y) : f.rawMap a x = f.rawMap b x := by
  subst h
  exact congrArg (f.mapOs x) e

section Extend

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {Z : Scheme.{0}} (f : Z ⟶ Spec (.of R)) [Smooth f] [GeometricallyConnected f] [IsIntegral Z]
  [AlgebraicGeometry.IsNoetherian Z]

omit [GeometricallyConnected f] in
/-- **Extension of sections.** -/
theorem exists_extension_iff {η : Z} (hη : f η = closedPoint R)
    (hηg : ∀ x, f x = closedPoint R → η ⤳ x) {Y : Scheme.{0}} [IsIntegral Y] (j : Y ⟶ Z)
    [IsOpenImmersion j] (hj : ∀ x, x ∈ Set.range j ↔ f x ≠ closedPoint R) {M : Z.Line}
    {s' : Z.Raw} (hs' : M.Reg s') (hsη : IsUnit (s' η)) {τ : Y.Raw} (hτ : (j.lineMap M).Reg τ) :
    (∃ τ' : Z.Raw, M.Reg τ' ∧ j.rawMap τ' = τ) ↔
      ∃ h : Z.Raw, Z.RegAt η h ∧
        (j.rawMap h * j.rawMap s') (genericPoint Y) = τ (genericPoint Y) := by
  have hg : j (genericPoint Y) = genericPoint Z := genericPoint_eq_of_isOpenImmersion j
  constructor
  · rintro ⟨τ', hτ', rfl⟩
    obtain ⟨t, ht, hst⟩ := (hs' η).exists_inv hsη
    let t' : Z.Raw := t
    have ht' : (1 : Z.Line).RegAt η (τ' * t') := by
      have := (hτ' η).mul ht
      rwa [mul_inv_cancel] at this
    refine ⟨τ' * t', RegAt.scheme ht', ?_⟩
    obtain ⟨U, hU, hUo, hηU⟩ := eventually_nhds_iff.mp hst
    have h1 := hU (j (genericPoint Y)) (by
      rw [hg]
      exact (genericPoint_specializes η).mem_open hUo hηU)
    rw [← map_mul]
    refine congrArg (j.mapOs (genericPoint Y)) ?_
    have h2 : s' (j (genericPoint Y)) * t' (j (genericPoint Y)) = 1 := h1
    change τ' (j (genericPoint Y)) * t' (j (genericPoint Y)) * s' (j (genericPoint Y)) = τ' _
    rw [mul_assoc, mul_comm (t' _), h2, mul_one]
  · rintro ⟨h, hh, he⟩
    obtain ⟨t, ht, rfl⟩ := exists_of_reg_pull j hτ
    have h1 : (h * s') (genericPoint Z) = t (genericPoint Z) := by
      rw [← hg]
      apply (j.bijective_mapOs_of_flat_mono (genericPoint Y)).injective
      rw [← map_mul] at he
      exact he
    obtain ⟨τ', hτ', hg'⟩ := exists_section_of_fiber (L := M) (fun x ↦
        (inferInstance : IsNoetherianRing (Z.presheaf.stalk x))) (isIntegrallyClosed_stalk f)
      (Z.genericValue t) (fun x hx ↦ by
        by_cases hx0 : f x = closedPoint R
        · have hc : Order.coheight x = 1 :=
            WithBot.coe_injective <| (ringKrullDim_stalk_eq_coheight x).symm.trans
              (IsDiscreteValuationRing.ringKrullDim_eq_one (R := Z.Os x))
          obtain rfl := eq_of_coheight hη hηg hx0 hc
          refine ⟨(h * s') x, ?_⟩
          have h2 : M.RegAt x (h * s') := (hs' x).left_mul' hh
          rw [← h2.fiberValue]
          exact congrArg (M.fiberValue x) h1
        · exact ⟨t x, (ht ((hj x).mpr hx0)).fiberValue.symm⟩)
    refine ⟨τ', hτ', eq_of_genericValue (hτ'.pull j) hτ ?_⟩
    refine congrArg (j.mapOs (genericPoint Y)) ?_
    rw [hg]
    exact hg'

omit [GeometricallyConnected f] in
/-- Stability of the sections which extend under an endomorphism of `Z` that fixes `η` and preserves
`(M, s')` on the open subscheme. -/
theorem exists_extension_map {η : Z} (hη : f η = closedPoint R)
    (hηg : ∀ x, f x = closedPoint R → η ⤳ x) {Y : Scheme.{0}} [IsIntegral Y] (j : Y ⟶ Z)
    [IsOpenImmersion j] (hj : ∀ x, x ∈ Set.range j ↔ f x ≠ closedPoint R) {M : Z.Line}
    {s' : Z.Raw} (hs' : M.Reg s') (hsη : IsUnit (s' η)) {φ : Z ⟶ Z} {β : Y ⟶ Y}
    [IsOpenImmersion β] (hφ : j ≫ φ = β ≫ j) (hφη : φ η = η)
    (hβM : β.lineMap (j.lineMap M) = j.lineMap M) (hβs : β.rawMap (j.rawMap s') = j.rawMap s')
    {τ : Y.Raw} (h : ∃ τ', M.Reg τ' ∧ j.rawMap τ' = τ) :
    ∃ τ', M.Reg τ' ∧ j.rawMap τ' = β.rawMap τ := by
  have hτ : (j.lineMap M).Reg τ := by
    obtain ⟨τ', h3, rfl⟩ := h
    exact h3.pull j
  have hβτ : (j.lineMap M).Reg (β.rawMap τ) := hβM ▸ hτ.pull β
  have hβg : β (genericPoint Y) = genericPoint Y := genericPoint_eq_of_isOpenImmersion β
  obtain ⟨g, hg, hge⟩ := (exists_extension_iff f hη hηg j hj hs' hsη hτ).mp h
  refine (exists_extension_iff f hη hηg j hj hs' hsη hβτ).mpr ⟨φ.rawMap g, ?_, ?_⟩
  · have h5 : Z.RegAt (φ η) g := hφη.symm ▸ hg
    exact Scheme.RegAt.map (f := φ) η h5
  · have h3 : j.rawMap (φ.rawMap g) = β.rawMap (j.rawMap g) := by
      rw [rawMap_rawMap, rawMap_rawMap, hφ]
    have h4 : j.rawMap (φ.rawMap g) * j.rawMap s' = β.rawMap (j.rawMap g * j.rawMap s') := by
      rw [map_mul, h3, hβs]
    rw [h4]
    exact rawMap_apply_congr β hβg hge

end Extend

variable {k : Type} [Field k] {T : Type} [Field T] [Algebra k T] {A : SAV.AbVar k}
  {R : ValuationSubring T} [IsDiscreteValuationRing R] (𝒵 : (A.baseChange T).GoodModel R)

/-- **Stability under the semilinear action.** -/
theorem exists_extension_twist {η : 𝒵.sch.left} (hη : 𝒵.sch.hom η = closedPoint R)
    (hηg : ∀ x, 𝒵.sch.hom x = closedPoint R → η ⤳ x)
    {L : A.sch.left.Line} {s₀ : A.sch.left.Raw} {M : 𝒵.sch.left.Line} {s' : 𝒵.sch.left.Raw}
    (hs' : M.Reg s') (hsη : IsUnit (s' η))
    (hM : (genericInclusion 𝒵).lineMap M = (proj A T).lineMap L)
    (hs : (genericInclusion 𝒵).rawMap s' = (proj A T).rawMap s₀)
    (s : T ≃ₐ[k] T) (hsR : ∀ x, s x ∈ R ↔ x ∈ R) {τ : (A.baseChange T).sch.left.Raw}
    (h : ∃ τ', M.Reg τ' ∧ (genericInclusion 𝒵).rawMap τ' = τ) :
    ∃ τ', M.Reg τ' ∧ (genericInclusion 𝒵).rawMap τ' = (twist A s).rawMap τ := by
  have := isNoetherian_model 𝒵
  have := isIntegral_model 𝒵
  have := (A.baseChange T).integral
  have : IsIntegral (A.baseChange T).sch.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (A.baseChange T).sch.hom
  obtain ⟨φ, h1, h2⟩ := exists_twist_extension 𝒵 s hsR
  have hφη := apply_specialPoint 𝒵 s hsR h1 h2 hη hηg
  have : IsIso (twist A s) := ⟨twist A s.symm, twist_twist_symm s, twist_twist_symm s.symm⟩
  exact exists_extension_map 𝒵.sch.hom hη hηg (genericInclusion 𝒵) (mem_range_genericInclusion 𝒵)
    hs' hsη h1 hφη (by rw [hM, lineMap_lineMap, twist_proj])
    (by rw [hs, rawMap_rawMap, twist_proj]) h

end SectionConjecture.Standard.GoodReductionDescent
