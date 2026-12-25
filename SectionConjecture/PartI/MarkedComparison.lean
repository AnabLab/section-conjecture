import SectionConjecture.PartI.LocalComparison
import SectionConjecture.PartI.LocalTower

/-!
# Comparing specializations of marked factors

Draft §8, Lemma 8.2 (`lem:graph`). Choose a representative of the section
which induces the specified twist on the field of definition. Pull the
original residue map back along it. Conjugation compares the decomposition
lifts modulo the closed geometric commutator, so the two reductions of any
abelian point defined over the extended function field agree.
-/

noncomputable section

namespace SectionConjecture.PartI

open IsDedekindDomain _root_.ValuationSubring
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar)
open scoped _root_.NumberField Pointwise

attribute [local instance] MarkedConstantExtension.field MarkedConstantExtension.algebra
attribute [local instance] MarkedPlace.alg MarkedPlace.tower

variable {K F L : Type} [Field K] [Field F] [Algebra K F] [Field L]

/-- A Galois twist over the original function field acts on the extended function
field through its restriction to the embedded coefficients, as in draft §8
(`lem:graph`). -/
theorem MarkedConstantExtension.apply_eq_of_res_eq {j : L →+* Kbar K F}
    (B : MarkedConstantExtension j) {a g : Gal(Ω F / F)}
    (h : ∀ t : L, res K F a (j t) = res K F g (j t)) (x : B.fieldType) :
    a (B.e.symm (algebraMap B.fieldType (Ω B.fieldType) x)) =
      g (B.e.symm (algebraMap B.fieldType (Ω B.fieldType) x)) := by
  have hle : ((Kbar K F).val.toRingHom.comp j).fieldRange ⊔ (algebraMap F (Ω F)).fieldRange ≤
      a.toRingHom.eqLocusField g.toRingHom := by
    refine sup_le ?_ ?_
    · rintro _ ⟨t, rfl⟩
      change a (j t : Ω F) = g (j t : Ω F)
      rw [← res_apply_coe K F a, ← res_apply_coe K F g, h]
    · rintro _ ⟨y, rfl⟩
      change a (algebraMap F (Ω F) y) = g (algebraMap F (Ω F) y)
      rw [AlgEquiv.commutes, AlgEquiv.commutes]
  apply hle
  rw [← B.base_range]
  exact ⟨algebraMap B.fieldType (Ω B.fieldType) x, ⟨x, rfl⟩, rfl⟩

variable [NumberField K] [NumberField L]

/-- Agreement over the marked coefficient field extends to agreement on the algebraic
constants after choosing a representative of the abelian section. The new representative
preserves the original twist on the marked coefficient field of draft §8 (`lem:graph`). -/
theorem exists_markedPlace_align {j : L →+* Kbar K F}
    (jK : K →+* L) (hj : ∀ a, j (jK a) = algebraMap K (Kbar K F) a)
    (B : MarkedConstantExtension j)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    (hres : ∀ γ, pi1Res K F (f γ) = γ)
    {φL : AlgebraicClosure L ≃ₐ[L] Kbar L B.fieldType} {fL : GK L B.fieldType → Pi1 L B.fieldType}
    {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
    (Z : MarkedPlace φ f (SAV.Place.finite v)) (T : MarkedPlace φL fL (SAV.Place.finite w))
    (D : AlgebraicClosure (SAV.Place.finite v).Completion ≃+*
      AlgebraicClosure (SAV.Place.finite w).Completion) (g : Gal(Ω F / F))
    (h : ∀ t : L, D (Z.r (Z.c (res K F g (j t)))) = T.r (T.c (B.w (j t)))) :
    ∃ a : Gal(Ω F / F), (a : Pi1 K F) = f (res K F a) ∧
      (∀ t : L, res K F a (j t) = res K F g (j t)) ∧
      ∀ x : Kbar K F, D (Z.r (Z.c (res K F a x))) = T.r (T.c (B.w x)) := by
  let N := AlgebraicClosure (SAV.Place.finite w).Completion
  let u : Kbar K F →+* N := D.toRingHom.comp (Z.r.toRingHom.comp Z.c.toRingHom)
  let t : Kbar K F →+* N := T.r.toRingHom.comp (T.c.toRingHom.comp B.w.toRingHom)
  have hconst (x : K) : t (algebraMap K (Kbar K F) x) = u (algebraMap K (Kbar K F) x) := by
    have hx := (h (jK x)).symm
    rw [hj, AlgEquiv.commutes] at hx
    exact hx
  let : Algebra (Kbar K F) N := u.toAlgebra
  let : Algebra K N := (u.comp (algebraMap K (Kbar K F))).toAlgebra
  have : IsScalarTower K (Kbar K F) N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let t' : Kbar K F →ₐ[K] N := ⟨t, hconst⟩
  let e := Normal.algHomEquivAut (E := Kbar K F) K N
  let γ := e t'
  have hγ (x : Kbar K F) : u (γ x) = t x := DFunLike.congr_fun (e.symm_apply_apply t') x
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (f γ)
  have hγa : res K F a = γ := (congrArg (pi1Res K F) ha).trans (hres γ)
  refine ⟨a, ?_, ?_, ?_⟩
  · rwa [hγa]
  · intro l
    rw [hγa]
    apply u.injective
    exact (hγ (j l)).trans (h l).symm
  · intro x
    rw [hγa]
    exact hγ x

private theorem markedPlace_const_action
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {v : SAV.Place K} (Z : MarkedPlace φ f v) (g : SAV.GK v.Completion) (x : Kbar K F) :
    Z.r (Z.c ((φ.autCongr ((v.lift K).res g)) x)) = g (Z.r (Z.c x)) := by
  obtain ⟨y, rfl⟩ := φ.surjective x
  change Z.r (Z.c (φ (((v.lift K).res g) (φ.symm (φ y))))) = g (Z.r (Z.c (φ y)))
  rw [φ.symm_apply_apply, Z.on_constants, Z.on_constants]
  exact (v.lift K).res_spec g y

/-- Aligned residue embeddings intertwine the two local Galois actions on the
global constants, with the original twist as conjugator. Draft §8, `lem:graph`. -/
theorem MarkedConstantExtension.conj_on_constants {j : L →+* Kbar K F}
    (B : MarkedConstantExtension j)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {φL : AlgebraicClosure L ≃ₐ[L] Kbar L B.fieldType} {fL : GK L B.fieldType → Pi1 L B.fieldType}
    {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
    (Z : MarkedPlace φ f (SAV.Place.finite v)) (T : MarkedPlace φL fL (SAV.Place.finite w))
    (D : AlgebraicClosure (SAV.Place.finite v).Completion ≃+*
      AlgebraicClosure (SAV.Place.finite w).Completion) (a : Gal(Ω F / F))
    (h : ∀ x : Kbar K F, D (Z.r (Z.c (res K F a x))) = T.r (T.c (B.w x)))
    (g : SAV.GK (SAV.Place.finite w).Completion) (g' : SAV.GK (SAV.Place.finite v).Completion)
    (hg : ∀ x, D (g' x) = g (D x)) :
    res K F a * B.γ (φL.autCongr (((SAV.Place.finite w).lift L).res g)) =
      φ.autCongr (((SAV.Place.finite v).lift K).res g') * res K F a := by
  let dL := φL.autCongr (((SAV.Place.finite w).lift L).res g)
  let dK := φ.autCongr (((SAV.Place.finite v).lift K).res g')
  let u := D.toRingHom.comp (Z.r.toRingHom.comp Z.c.toRingHom)
  apply AlgEquiv.ext
  intro x
  apply u.injective
  change D (Z.r (Z.c (res K F a (B.γ dL x)))) = D (Z.r (Z.c (dK (res K F a x))))
  calc
    _ = T.r (T.c (B.w (B.γ dL x))) := h _
    _ = T.r (T.c (dL (B.w x))) := by rw [B.γ_apply]
    _ = g (T.r (T.c (B.w x))) := markedPlace_const_action T g _
    _ = g (D (Z.r (Z.c (res K F a x)))) := congrArg g (h x).symm
    _ = D (g' (Z.r (Z.c (res K F a x)))) := (hg _).symm
    _ = _ := congrArg D (markedPlace_const_action Z g' _).symm

/-- Pull a marked residue map back along the comparison of algebraic closures in draft §8,
`lem:graph`. A prescribed embedding of the constants gives the algebra structure over the
coefficient field. The pullback retains the value formula, maximality, and equivariance for
conjugated decomposition lifts. -/
theorem MarkedConstantExtension.exists_pullback_residue_of_constants
    {j : L →+* Kbar K F} (B : MarkedConstantExtension j)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {v : HeightOneSpectrum (𝓞 K)} (Z : MarkedPlace φ f (SAV.Place.finite v))
    (hZ : Z.HasMaximalDomain)
    {w : HeightOneSpectrum (𝓞 L)}
    (c₀ : Kbar L B.fieldType →ₐ[L] AlgebraicClosure (SAV.Place.finite w).Completion)
    (D : AlgebraicClosure (SAV.Place.finite v).Completion ≃+*
      AlgebraicClosure (SAV.Place.finite w).Completion)
    (a : Gal(Ω F / F))
    (h : ∀ x : Kbar K F, D (Z.r (Z.c (res K F a x))) = c₀ (B.w x)) :
    let V := Z.W.comap (a.toRingHom.comp B.e.symm.toRingHom)
    ∃ (_ : Algebra L V) (_ : IsScalarTower L V (Ω B.fieldType))
      (s : V →ₐ[L] AlgebraicClosure (SAV.Place.finite w).Completion)
      (cV : Kbar L B.fieldType →ₐ[L] V),
      (∀ z : V, s z ≠ 0 → (z : Ω B.fieldType)⁻¹ ∈ V) ∧
        (∀ x, (cV x : Ω B.fieldType) = x) ∧
        (∀ x, c₀ x = s (cV x)) ∧
        (∀ z : V, s z = D (Z.r ⟨(a.toRingHom.comp B.e.symm.toRingHom) z, z.property⟩)) ∧
        ∀ (g : SAV.GK (SAV.Place.finite w).Completion)
          (g' : SAV.GK (SAV.Place.finite v).Completion),
          (∀ x, D (g' x) = g (D x)) → ∀ u : decompositionSubgroup F Z.W,
          (∀ x, Z.r (u • x) = g' (Z.r x)) → ∀ τ : Gal(Ω B.fieldType / B.fieldType),
          B.j τ = a⁻¹ * u.val * a → ∃ hτ : τ ∈ decompositionSubgroup B.fieldType V,
            ∀ z : V, s ((⟨τ, hτ⟩ : decompositionSubgroup B.fieldType V) • z) = g (s z) := by
  let e := a.toRingHom.comp B.e.symm.toRingHom
  let V := Z.W.comap e
  have he (x : Kbar K F) : e (B.w x : Ω B.fieldType) = (res K F a x : Ω F) := by
    change a (B.e.symm (B.w x : Ω B.fieldType)) = (res K F a x : Ω F)
    rw [← B.e_constants, B.e.symm_apply_apply, res_apply_coe]
  have hV (x : Kbar L B.fieldType) : (x : Ω B.fieldType) ∈ V := by
    obtain ⟨y, rfl⟩ := B.w.surjective x
    change e (B.w y : Ω B.fieldType) ∈ Z.W
    rw [he, ← Z.coe_c]
    exact (Z.c (res K F a y)).property
  have hbase (x : L) : algebraMap L (Ω B.fieldType) x ∈ V :=
    hV (algebraMap L (Kbar L B.fieldType) x)
  let alg : Algebra L V := ((algebraMap L (Ω B.fieldType)).codRestrict V.toSubring hbase).toAlgebra
  let tower : IsScalarTower L V (Ω B.fieldType) := .of_algebraMap_eq fun _ ↦ rfl
  let cV : Kbar L B.fieldType →ₐ[L] V :=
    ⟨(Kbar L B.fieldType).val.toRingHom.codRestrict V.toSubring hV, fun _ ↦ Subtype.ext rfl⟩
  let liftToZ : V →+* Z.W := (e.comp V.subtype).codRestrict Z.W.toSubring fun z ↦ z.property
  let s₀ := D.toRingHom.comp (Z.r.toRingHom.comp liftToZ)
  have hc (x : Kbar L B.fieldType) : s₀ (cV x) = c₀ x := by
    obtain ⟨y, rfl⟩ := B.w.surjective x
    have hl : liftToZ (cV (B.w y)) = Z.c (res K F a y) :=
      Subtype.ext ((he y).trans (Z.coe_c (res K F a y)).symm)
    change D (Z.r (liftToZ (cV (B.w y)))) = c₀ (B.w y)
    rw [hl, h]
  let s : V →ₐ[L] AlgebraicClosure (SAV.Place.finite w).Completion :=
    ⟨s₀, fun x ↦ by
      change s₀ (algebraMap L V x) = _
      rw [← cV.commutes, hc, c₀.commutes]⟩
  refine ⟨alg, tower, s, cV, ?_, fun _ ↦ rfl, fun x ↦ (hc x).symm, fun _ ↦ rfl, ?_⟩
  · intro z hz
    have hn : Z.r (liftToZ z) ≠ 0 := by
      intro hzero
      apply hz
      change D (Z.r (liftToZ z)) = 0
      rw [hzero, map_zero]
    have hz' := hZ (liftToZ z) hn
    change e ((z : Ω B.fieldType)⁻¹) ∈ Z.W
    rw [map_inv₀]
    exact hz'
  · intro g g' hD u hu τ hτ
    have hequiv (x : Ω B.fieldType) : e (τ x) = u.val (e x) := by
      have hτx : B.e.symm (τ x) = B.j τ (B.e.symm x) := B.e.injective (by
        rw [B.j_apply, B.e.apply_symm_apply, B.e.apply_symm_apply])
      change a (B.e.symm (τ x)) = u.val (a (B.e.symm x))
      rw [hτx, hτ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv,
        AlgEquiv.apply_symm_apply]
    have hstabZ : u.val • Z.W = Z.W := MulAction.mem_stabilizer_iff.mp u.property
    have hpres (x : Ω B.fieldType) : τ x ∈ V ↔ x ∈ V := by
      change e (τ x) ∈ Z.W ↔ e x ∈ Z.W
      rw [hequiv]
      simpa only [hstabZ, AlgEquiv.smul_def] using
        (smul_mem_pointwise_smul_iff (g := u.val) (x := e x) (S := Z.W))
    have hstab : τ ∈ decompositionSubgroup B.fieldType V := by
      apply MulAction.mem_stabilizer_iff.mpr
      ext x
      rw [mem_pointwise_smul_iff_inv_smul_mem]
      change (τ⁻¹ : Gal(Ω B.fieldType / B.fieldType)) x ∈ V ↔ x ∈ V
      simpa only [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] using (hpres (τ⁻¹ x)).symm
    refine ⟨hstab, fun z ↦ ?_⟩
    have hl : liftToZ ((⟨τ, hstab⟩ : decompositionSubgroup B.fieldType V) • z) =
        u • liftToZ z := Subtype.ext (hequiv (z : Ω B.fieldType))
    change D (Z.r (liftToZ ((⟨τ, hstab⟩ : decompositionSubgroup B.fieldType V) • z))) =
      g (D (Z.r (liftToZ z)))
    rw [hl, hu, hD]

/-- For twists with the same action on algebraic constants, membership in the original marked
graph is evaluated on the coefficient extension by the pulled-back residue map. This is the
comparison of residue graphs in draft §8, `lem:graph`. -/
theorem MarkedConstantExtension.mem_twistedMarkedGraph_iff_pullback
    {i : L →+* Kbar K F} (B : MarkedConstantExtension i)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {v : HeightOneSpectrum (𝓞 K)} (Z : MarkedPlace φ f (SAV.Place.finite v))
    {w : HeightOneSpectrum (𝓞 L)}
    (D : AlgebraicClosure (SAV.Place.finite v).Completion ≃+*
      AlgebraicClosure (SAV.Place.finite w).Completion)
    (a g : Gal(Ω F / F)) (hag : res K F a = res K F g)
    {p : ℕ} [Fact p.Prime]
    (β₀ : AlgebraicClosure (SAV.Place.finite v).Completion →+* Qpbar p)
    (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p)
    (hβ : ∀ t, β (D t) = β₀ t) :
    let V := Z.W.comap (a.toRingHom.comp B.e.symm.toRingHom)
    ∀ [Algebra L V] (s : V →ₐ[L] AlgebraicClosure (SAV.Place.finite w).Completion),
      (∀ u : V, s u = D (Z.r ⟨(a.toRingHom.comp B.e.symm.toRingHom) u, u.property⟩)) →
      ∀ {x : Ω F}, x ∈ geomField K F → ∀ {y : B.fieldType},
        B.e x = algebraMap B.fieldType (Ω B.fieldType) y →
        ∀ z, (x, z) ∈ twistedMarkedGraph Z g β₀ ↔
          ∃ h : algebraMap B.fieldType (Ω B.fieldType) y ∈ V, β (s ⟨_, h⟩) = z := by
  dsimp only
  intro alg s hs x hx y hxy z
  have hagx : a x = g x := by
    have hle : geomField K F ≤ a.toRingHom.eqLocusField g.toRingHom := by
      refine sup_le ?_ ?_
      · intro t ht
        rw [RingHom.mem_eqLocusField]
        change a (⟨t, ht⟩ : Kbar K F) = g (⟨t, ht⟩ : Kbar K F)
        rw [← res_apply_coe, ← res_apply_coe, hag]
      · rintro _ ⟨t, rfl⟩
        change a (algebraMap F (Ω F) t) = g (algebraMap F (Ω F) t)
        rw [AlgEquiv.commutes, AlgEquiv.commutes]
    exact hle hx
  let V := Z.W.comap (a.toRingHom.comp B.e.symm.toRingHom)
  let t := algebraMap B.fieldType (Ω B.fieldType) y
  have ht : a (B.e.symm t) = g x := by
    change a (B.e.symm (algebraMap B.fieldType (Ω B.fieldType) y)) = g x
    rw [← hxy, B.e.symm_apply_apply, hagx]
  have hmem : t ∈ V ↔ g x ∈ Z.W := by
    change a (B.e.symm t) ∈ Z.W ↔ _
    rw [ht]
  have hval (h : t ∈ V) (h' : g x ∈ Z.W) : β (s ⟨t, h⟩) = β₀ (Z.r ⟨g x, h'⟩) := by
    rw [hs, hβ]
    exact congrArg (β₀ ∘ Z.r) (Subtype.ext ht)
  change (x ∈ geomField K F ∧ ∃ h : g x ∈ Z.W, β₀ (Z.r ⟨g x, h⟩) = z) ↔
    ∃ h : t ∈ V, β (s ⟨t, h⟩) = z
  constructor
  · rintro ⟨_, h, hr⟩
    exact ⟨hmem.mpr h, (hval _ h).trans hr⟩
  · rintro ⟨h, hr⟩
    exact ⟨hx, hmem.mp h, (hval h _).symm.trans hr⟩

/-- Pull a twisted marked residue map back to the coefficient extension. Agreement
on the geometric constants gives the algebra structure over the coefficient field.
The pulled-back residue map is maximal and respects conjugated decomposition lifts.
This is the local base change in draft §8, `lem:graph`. -/
theorem MarkedConstantExtension.exists_pullback_residue
    {j : L →+* Kbar K F} (B : MarkedConstantExtension j)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {v : HeightOneSpectrum (𝓞 K)} (Z : MarkedPlace φ f (SAV.Place.finite v))
    (hZ : Z.HasMaximalDomain)
    {φL : AlgebraicClosure L ≃ₐ[L] Kbar L B.fieldType}
    {fL : GK L B.fieldType → Pi1 L B.fieldType}
    {w : HeightOneSpectrum (𝓞 L)} (T : MarkedPlace φL fL (SAV.Place.finite w))
    (D : AlgebraicClosure (SAV.Place.finite v).Completion ≃+*
      AlgebraicClosure (SAV.Place.finite w).Completion)
    (a : Gal(Ω F / F))
    (h : ∀ x : Kbar K F, D (Z.r (Z.c (res K F a x))) = T.r (T.c (B.w x))) :
    let V := Z.W.comap (a.toRingHom.comp B.e.symm.toRingHom)
    ∃ (_ : Algebra L V) (_ : IsScalarTower L V (Ω B.fieldType))
      (s : V →ₐ[L] AlgebraicClosure (SAV.Place.finite w).Completion)
      (cV : Kbar L B.fieldType →ₐ[L] V),
      (∀ z : V, s z ≠ 0 → (z : Ω B.fieldType)⁻¹ ∈ V) ∧
        (∀ x, (cV x : Ω B.fieldType) = x) ∧
        (∀ x, T.r (T.c x) = s (cV x)) ∧
        ∀ (g : SAV.GK (SAV.Place.finite w).Completion)
          (g' : SAV.GK (SAV.Place.finite v).Completion),
          (∀ x, D (g' x) = g (D x)) → ∀ u : decompositionSubgroup F Z.W,
          (∀ x, Z.r (u • x) = g' (Z.r x)) → ∀ τ : Gal(Ω B.fieldType / B.fieldType),
          B.j τ = a⁻¹ * u.val * a → ∃ hτ : τ ∈ decompositionSubgroup B.fieldType V,
            ∀ z : V, s ((⟨τ, hτ⟩ : decompositionSubgroup B.fieldType V) • z) = g (s z) := by
  obtain ⟨alg, tower, s, cV, hmax, hcoe, hc, _, htrans⟩ :=
    B.exists_pullback_residue_of_constants Z hZ (T.r.comp T.c) D a h
  exact ⟨alg, tower, s, cV, hmax, hcoe, hc, htrans⟩

/-- Pull a mark back along a constant extension and a compatible comparison of
local algebraic closures. The residue map and its maximal domain pull back
along the field equivalence, and the decomposition lifts restrict to the new
section. This is the base extension of marks in draft §8, `lem:graph`. -/
theorem MarkedConstantExtension.exists_pullback_mark
    {i : L →+* Kbar K F} (B : MarkedConstantExtension i)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {v : HeightOneSpectrum (𝓞 K)} (Z : MarkedPlace φ f (SAV.Place.finite v))
    (hZ : Z.HasMaximalDomain)
    {φL : AlgebraicClosure L ≃ₐ[L] Kbar L B.fieldType}
    {fL : GK L B.fieldType → Pi1 L B.fieldType}
    (hfL : ∀ g, B.ι (fL g) = f (B.γ g))
    {w : HeightOneSpectrum (𝓞 L)}
    (D : AlgebraicClosure (SAV.Place.finite v).Completion ≃+*
      AlgebraicClosure (SAV.Place.finite w).Completion)
    (hφ : ∀ x : AlgebraicClosure K, D (((SAV.Place.finite v).lift K).top x) =
      ((SAV.Place.finite w).lift L).top (φL.symm (B.w (φ x))))
    (hg : ∀ g : SAV.GK (SAV.Place.finite w).Completion,
      ∃ g' : SAV.GK (SAV.Place.finite v).Completion, ∀ x, D (g' x) = g (D x)) :
    ∃ T : MarkedPlace φL fL (SAV.Place.finite w), T.HasMaximalDomain ∧
      ∃ he : ∀ x : Ω F, x ∈ Z.W ↔ B.e x ∈ T.W, ∀ (x : Ω F) (hx : x ∈ Z.W),
        D (Z.r ⟨x, hx⟩) = T.r ⟨B.e x, (he x).mp hx⟩ := by
  let V := Z.W.comap ((1 : Gal(Ω F / F)).toRingHom.comp B.e.symm.toRingHom)
  let u := D.toRingHom.comp (Z.r.toRingHom.comp Z.c.toRingHom)
  let vL := (SAV.Place.finite w).lift L
  have hu (x : Kbar K F) : u x = vL.top (φL.symm (B.w x)) := by
    obtain ⟨y, rfl⟩ := φ.surjective x
    change D (Z.r (Z.c (φ y))) = vL.top (φL.symm (B.w (φ y)))
    rw [Z.on_constants]
    exact hφ y
  have h (x : Kbar K F) : D (Z.r (Z.c (res K F (1 : Gal(Ω F / F)) x))) =
      (vL.top.comp φL.symm.toAlgHom) (B.w x) := by
    rw [map_one]
    exact hu x
  obtain ⟨alg, tower, s, cV, hmax, hcoe, hc, hvalue, htrans⟩ :=
    B.exists_pullback_residue_of_constants Z hZ (vL.top.comp φL.symm.toAlgHom) D 1 h
  have heq : ∀ g : SAV.GK (SAV.Place.finite w).Completion,
      ∃ τ : decompositionSubgroup B.fieldType V,
        (τ.val : Pi1 L B.fieldType) = fL (φL.autCongr (vL.res g)) ∧
          ∀ z : V, s (τ • z) = g (s z) := by
    intro g
    obtain ⟨g', hD⟩ := hg g
    obtain ⟨σ, hσq, hσ⟩ := Z.equivariant g'
    let dL := φL.autCongr (vL.res g)
    let dK := φ.autCongr (((SAV.Place.finite v).lift K).res g')
    have hcomp (x : Kbar K F) : u (B.γ dL x) = g (u x) := by
      rw [hu, hu, B.γ_apply]
      change vL.top (φL.symm (φL (vL.res g (φL.symm (B.w x))))) =
        g (vL.top (φL.symm (B.w x)))
      rw [φL.symm_apply_apply]
      exact vL.res_spec g _
    have hcomp' (x : Kbar K F) : u (dK x) = g (u x) := by
      change D (Z.r (Z.c (dK x))) = g (D (Z.r (Z.c x)))
      rw [markedPlace_const_action Z g', hD]
    have hd : dK = B.γ dL :=
      AlgEquiv.ext fun x ↦ u.injective ((hcomp' x).trans (hcomp x).symm)
    have hres : res K F σ.val = B.γ dL := by
      apply AlgEquiv.ext
      intro x
      apply u.injective
      have hl : Z.c (res K F σ.val x) = σ • Z.c x := by
        apply Subtype.ext
        change (Z.c (res K F σ.val x) : Ω F) = σ.val (Z.c x : Ω F)
        rw [Z.coe_c, Z.coe_c, res_apply_coe]
      change D (Z.r (Z.c (res K F σ.val x))) = u (B.γ dL x)
      rw [hl, hσ, hD, hcomp]
      rfl
    have hmem : σ.val ∈ B.j.range := by
      rw [B.j_range, Subgroup.mem_comap, hres]
      exact ⟨dL, rfl⟩
    obtain ⟨τ, hτ⟩ := hmem
    have hq : (τ : Pi1 L B.fieldType) = fL dL := by
      apply B.ι_injective
      rw [← B.ι_apply, hτ, hσq, hfL, ← hd]
    obtain ⟨hstab, hτr⟩ := htrans g g' hD σ hσ τ (by simpa only [inv_one, one_mul, mul_one] using hτ)
    exact ⟨⟨τ, hstab⟩, hq, hτr⟩
  let T : MarkedPlace φL fL (SAV.Place.finite w) :=
    { W := V
      alg := alg
      tower := tower
      r := s
      c := cV
      coe_c := hcoe
      on_constants := fun x ↦ ((hc (φL x)).symm).trans
        (congrArg vL.top (φL.symm_apply_apply x))
      equivariant := heq }
  have hdom (x : Ω F) : x ∈ Z.W ↔ B.e x ∈ T.W := by
    change x ∈ Z.W ↔ B.e.symm (B.e x) ∈ Z.W
    rw [B.e.symm_apply_apply]
  refine ⟨T, hmax, hdom, fun x hx ↦ ?_⟩
  change D (Z.r ⟨x, hx⟩) = s ⟨B.e x, (hdom x).mp hx⟩
  rw [hvalue]
  exact congrArg (D ∘ Z.r) (Subtype.ext (B.e.symm_apply_apply x).symm)

section
variable {j : L →+* Kbar K F} (B : MarkedConstantExtension j)

/-- Conjugate a lift over the original field by a representative of the
section. If the action on the constants comes from the coefficient field,
the conjugate restricts to that field and agrees with the given lift there
in the geometric abelianization. -/
theorem MarkedConstantExtension.exists_restricted_conjugate
    {f : GK K F → Pi1 K F} (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    {fL : GK L B.fieldType → Pi1 L B.fieldType} (hfL : ∀ g, B.ι (fL g) = f (B.γ g))
    (γ η : GK K F) (δ : GK L B.fieldType) (he : γ * B.γ δ = η * γ)
    (a u : Gal(Ω F / F)) (ha : (a : Pi1 K F) = f γ) (hu : (u : Pi1 K F) = f η)
    (σ : Gal(Ω B.fieldType / B.fieldType)) (hσ : (σ : Pi1 L B.fieldType) = fL δ) :
    ∃ τ : Gal(Ω B.fieldType / B.fieldType), B.j τ = a⁻¹ * u * a ∧
      ((σ * τ⁻¹ : Gal(Ω B.fieldType / B.fieldType)) : Pi1 L B.fieldType) ∈
        (⁅(pi1Res L B.fieldType).ker, (pi1Res L B.fieldType).ker⁆ :
          Subgroup (Pi1 L B.fieldType)).topologicalClosure := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero B.fieldType :=
    charZero_of_injective_algebraMap (algebraMap L B.fieldType).injective
  have : IsClosed (inertiaKernel K F : Set Gal(Ω F / F)) := Subgroup.isClosed_topologicalClosure _
  have hr (g : GK K F) (x : Gal(Ω F / F)) (hx : (x : Pi1 K F) = f g) : res K F x = g :=
    (congrArg (pi1Res K F) hx).trans (hres g)
  have he' : γ⁻¹ * η * γ = B.γ δ := by rw [mul_assoc, ← he, inv_mul_cancel_left]
  have hmem : a⁻¹ * u * a ∈ B.j.range := by
    rw [B.j_range, Subgroup.mem_comap, map_mul, map_mul, map_inv, hr _ _ ha, hr _ _ hu, he']
    exact ⟨δ, rfl⟩
  obtain ⟨τ, hτ⟩ := hmem
  refine ⟨τ, hτ, ?_⟩
  let Δ := (pi1Res K F).ker
  let N := (⁅Δ, Δ⁆ : Subgroup (Pi1 K F)).topologicalClosure
  have : N.Normal := Subgroup.is_normal_topologicalClosure _
  let q := QuotientGroup.mk' N
  have hm (g h : GK K F) : q (f (g * h)) = q (f g) * q (f h) := by
    have hz : q (f (g * h) * (f g * f h)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hab g h)
    rwa [map_mul, map_inv, mul_inv_eq_one, map_mul] at hz
  have heq : q (f γ) * q (f (B.γ δ)) = q (f η) * q (f γ) := by rw [← hm, he, hm]
  let D := (pi1Res L B.fieldType).ker
  let H := (⁅D, D⁆ : Subgroup (Pi1 L B.fieldType))
  have hmap : H.map B.ι.toMonoidHom = ⁅Δ, Δ⁆ := by
    rw [show H = ⁅D, D⁆ from rfl, Subgroup.map_commutator, B.ι_geometric]
  let x := ((σ * τ⁻¹ : Gal(Ω B.fieldType / B.fieldType)) : Pi1 L B.fieldType)
  have hx : B.ι x ∈ closure (B.ι '' (H : Set (Pi1 L B.fieldType))) := by
    change B.ι x ∈ (H.map B.ι.toMonoidHom).topologicalClosure
    rw [hmap]
    apply (QuotientGroup.eq_one_iff _).mp
    change q (B.ι x) = 1
    have hτ' : B.ι (τ : Pi1 L B.fieldType) = (f γ)⁻¹ * f η * f γ := by
      rw [← B.ι_apply, hτ, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        ha, hu]
    rw [show x = (σ : Pi1 L B.fieldType) * (τ : Pi1 L B.fieldType)⁻¹ from rfl,
      map_mul, map_inv, hσ, hfL, hτ', map_mul, map_inv, mul_inv_eq_one,
      map_mul, map_mul, map_inv, mul_assoc, ← heq, inv_mul_cancel_left]
  obtain ⟨y, hy, hxy⟩ := B.ι.continuous.isClosedMap.closure_image_subset
    (H : Set (Pi1 L B.fieldType)) hx
  change x ∈ H.topologicalClosure
  exact B.ι_injective hxy ▸ hy

end

/-- Comparison of the two reductions in draft §8, `lem:graph`. After matching
the embeddings of the constants, the local lifts agree modulo the closed
geometric commutator. Division of the generic abelian point then gives equal
specializations. The new twist agrees with the original on the compositum. -/
theorem MarkedConstantExtension.exists_aligned_reduction
    {j : L →+* Kbar K F} (B : MarkedConstantExtension j)
    (κ : K →+* L) (hκ : ∀ t : K, j (κ t) = algebraMap K (Kbar K F) t)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    {φL : AlgebraicClosure L ≃ₐ[L] Kbar L B.fieldType} {fL : GK L B.fieldType → Pi1 L B.fieldType}
    (hfL : ∀ g, B.ι (fL g) = f (B.γ g))
    {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 L)}
    (Z : MarkedPlace φ f (SAV.Place.finite v)) (hZ : Z.HasMaximalDomain)
    (T : MarkedPlace φL fL (SAV.Place.finite w))
    (g : Gal(Ω F / F)) {p : Nat.Primes} {e : Kbar K F →+* Qpbar p}
    (he : CompatibleLocalEmbedding j p w e)
    {β : AlgebraicClosure (SAV.Place.finite v).Completion →+* Qpbar p}
    (hβ : IsIntegralLocalEmbedding v β)
    (hG : ∀ x : Kbar K F, ((x : Ω F), e x) ∈ twistedMarkedGraph Z g β) :
    ∃ a : Gal(Ω F / F), (∀ t : L, res K F a (j t) = res K F g (j t)) ∧
      let V := Z.W.comap (a.toRingHom.comp B.e.symm.toRingHom)
      ∃ (_ : Algebra L V) (_ : IsScalarTower L V (Ω B.fieldType))
        (r : V →ₐ[L] AlgebraicClosure (SAV.Place.finite w).Completion),
        (∀ z : V, r z ≠ 0 → (z : Ω B.fieldType)⁻¹ ∈ V) ∧
        ∀ (A : SAV.AbVar L) (x : A.Point B.fieldType),
          PointKummer.reduce A T.r (A.map (IsScalarTower.toAlgHom L B.fieldType (Ω B.fieldType)) x) =
            PointKummer.reduce A r (A.map (IsScalarTower.toAlgHom L B.fieldType (Ω B.fieldType)) x) := by
  obtain ⟨D, hD, hgal⟩ := exists_equiv_of_aligned_graph κ hκ B Z T g he hβ hG
  obtain ⟨a, ha, hag, hc⟩ := exists_markedPlace_align κ hκ B hres Z T D g hD
  obtain ⟨alg, tower, r, c, hm, hc', heq, htrans⟩ :=
    B.exists_pullback_residue Z hZ T D a hc
  refine ⟨a, hag, alg, tower, r, hm, fun A x ↦ ?_⟩
  refine PointKummer.eq_reduce_of_mod_commutator A x T.r r T.c c T.coe_c hc' heq
    (pi1Res L B.fieldType).ker (fun _ h ↦ h) (fun s ↦ ?_)
    (AV.Local.eq_zero_of_forall_nsmul_local (G := A))
  obtain ⟨s', hs⟩ := hgal s
  obtain ⟨σ, hσ, hσr⟩ := T.equivariant s
  obtain ⟨u, hu, hur⟩ := Z.equivariant s'
  have he := B.conj_on_constants Z T D a hc s s' hs
  obtain ⟨τ, hτ, hστ⟩ :=
    B.exists_restricted_conjugate hres hab hfL _ _ _ he a u.val ha hu σ.val hσ
  obtain ⟨hτV, hτr⟩ := htrans s s' hs u hur τ hτ
  exact ⟨σ, ⟨τ, hτV⟩, hστ, hσr, hτr⟩

end SectionConjecture.PartI
