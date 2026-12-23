import SectionConjecture.PartI.MarkedGraphs
import SectionConjecture.PartI.GeometricValues
import SectionConjecture.PartI.CurveRestriction
import SectionConjecture.PartI.IntegralLocal

/-!
# Simultaneous values of local marks

Normalize the domain at each place by localization. At a split embedding
compare the constants in the chosen local closure. A Galois twist over the
function field gives the required embedding of all the geometric constants.
-/

noncomputable section

namespace SectionConjecture

open IsDedekindDomain _root_.ValuationSubring
open scoped Pointwise _root_.NumberField

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
variable {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

/-- A marked residue map extends to a place by localizing its domain at
its kernel. The decomposition lifts of the original mark lift the action
on the new domain with the same residue equivariance. -/
theorem MarkedPlace.exists_maximalDomain {v : SAV.Place K} (Z : MarkedPlace φ f v) :
    ∃ Z' : MarkedPlace φ f v, Z'.HasMaximalDomain := by
  let P := RingHom.ker Z.r.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  let W := Z.W.ofPrime P
  let i : Z.W →+* W := algebraMap Z.W W
  let : Algebra K W := (i.comp (algebraMap K Z.W)).toAlgebra
  let : IsScalarTower K Z.W W := .of_algebraMap_eq fun _ ↦ rfl
  let : IsScalarTower K W (Ω F) := .of_algebraMap_eq fun a ↦ by
    change algebraMap K (Ω F) a = (algebraMap K Z.W a : Ω F)
    exact IsScalarTower.algebraMap_apply K Z.W (Ω F) a
  have hunit (b : P.primeCompl) : IsUnit (Z.r b.val) :=
    isUnit_iff_ne_zero.mpr b.property
  let r₁ : W →+* AlgebraicClosure v.Completion := IsLocalization.lift (M := P.primeCompl) hunit
  have hr₁ (x : Z.W) : r₁ (i x) = Z.r x := IsLocalization.lift_eq hunit x
  let r : W →ₐ[K] AlgebraicClosure v.Completion :=
    ⟨r₁, fun a ↦ (hr₁ (algebraMap K Z.W a)).trans (Z.r.commutes a)⟩
  let c : Kbar K F →ₐ[K] W := (IsScalarTower.toAlgHom K Z.W W).comp Z.c
  have hmax (z : W) (hz : r z ≠ 0) : (z : Ω F)⁻¹ ∈ W := by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj P.primeCompl z
    have ha : a ∈ P.primeCompl := by
      change Z.r a ≠ 0
      intro hzero
      have h := congrArg r₁ hab
      change r₁ (z * i b) = r₁ (i a) at h
      rw [map_mul, hr₁, hr₁, hzero] at h
      exact mul_ne_zero hz (isUnit_iff_ne_zero.mp (hunit b)) h
    have huz : IsUnit z := by
      apply isUnit_of_mul_isUnit_left (y := i b)
      rw [hab]
      exact IsLocalization.map_units W (⟨a, ha⟩ : P.primeCompl)
    have hval : W.valuation (z : Ω F) = 1 := (W.valuation_eq_one_iff z).mp huz
    exact (W.valuation_le_one_iff _).mp (by rw [map_inv₀, hval, inv_one])
  let t (τ : decompositionSubgroup F Z.W) := MulSemiringAction.toRingHom
    (decompositionSubgroup F Z.W) Z.W τ
  let loc (τ : decompositionSubgroup F Z.W) (hτ : P.primeCompl ≤ P.primeCompl.comap (t τ)) :
      W →+* W :=
    IsLocalization.map (M := P.primeCompl) (T := P.primeCompl) W (t τ) hτ
  have loc_eq (τ : decompositionSubgroup F Z.W) (hτ : P.primeCompl ≤ P.primeCompl.comap (t τ))
      (x : Z.W) : loc τ hτ (i x) = i (t τ x) :=
    IsLocalization.map_eq (Q := W) (g := t τ) hτ x
  have loc_coe (τ : decompositionSubgroup F Z.W) (hτ : P.primeCompl ≤ P.primeCompl.comap (t τ))
      (z : W) : (loc τ hτ z : Ω F) = τ.val z := by
    have h : W.subtype.comp (loc τ hτ) = τ.val.toRingHom.comp W.subtype := by
      apply IsLocalization.ringHom_ext P.primeCompl
      apply RingHom.ext
      intro x
      change (loc τ hτ (i x) : Ω F) = τ.val x
      rw [loc_eq]
      rfl
    exact DFunLike.congr_fun h z
  refine ⟨⟨W, r, c, Z.coe_c, ?_, ?_⟩, hmax⟩
  · intro a
    exact (hr₁ (Z.c (φ a))).trans (Z.on_constants a)
  · intro g
    obtain ⟨τ, hπ, hτr⟩ := Z.equivariant g
    have hzero (a : Z.W) : Z.r (τ • a) = 0 ↔ Z.r a = 0 := by
      rw [hτr]
      exact map_eq_zero_iff g g.injective
    have hτ : P.primeCompl ≤ P.primeCompl.comap (t τ) := by
      intro a ha
      change Z.r a ≠ 0 at ha
      exact fun he ↦ ha ((hzero a).mp he)
    have hτ' : P.primeCompl ≤ P.primeCompl.comap (t τ⁻¹) := by
      intro a ha
      change Z.r a ≠ 0 at ha
      intro he
      apply ha
      have h := (hzero (τ⁻¹ • a)).mpr he
      rwa [smul_inv_smul] at h
    have hW : τ.val • W = W := by
      ext x
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      constructor
      · intro hx
        have h := (loc τ hτ ⟨τ.val⁻¹ x, hx⟩).property
        rw [loc_coe] at h
        simpa only [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] using h
      · intro hx
        have h := (loc τ⁻¹ hτ' ⟨x, hx⟩).property
        rwa [loc_coe] at h
    let ρ : decompositionSubgroup F W := ⟨τ.val, MulAction.mem_stabilizer_iff.mpr hW⟩
    have hlift : r.toRingHom.comp (loc τ hτ) = g.toRingHom.comp r.toRingHom := by
      apply IsLocalization.ringHom_ext P.primeCompl
      apply RingHom.ext
      intro x
      change r₁ (loc τ hτ (i x)) = g (r₁ (i x))
      rw [loc_eq, hr₁, hr₁]
      exact hτr x
    refine ⟨ρ, hπ, fun z ↦ ?_⟩
    have hρ (z : W) : (ρ • z : W) = loc τ hτ z := Subtype.ext (loc_coe τ hτ z).symm
    rw [hρ]
    exact DFunLike.congr_fun hlift z

end SectionConjecture

namespace SectionConjecture.PartI

open IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar)
open scoped _root_.NumberField

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]

/-- At the embedding of a split coordinate in draft Lemma 8.2 (`lem:graph`), a
local embedding agreeing on the ground field can be aligned on all geometric
constants by a Galois twist over the curve function field. -/
theorem exists_aligned_markedResidueGraph_of_local_embedding
    (hF : IsCurveFunctionField K F) (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (f : GK K F → Pi1 K F)
    (hmax : ∀ w : HeightOneSpectrum (𝓞 K), ∃ Z : MarkedPlace φ f (SAV.Place.finite w),
      Z.HasMaximalDomain)
    (p : Nat.Primes) (j : Kbar K F →+* Qpbar p)
    (w : HeightOneSpectrum (𝓞 K))
    (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p)
    (hβ : IsIntegralLocalEmbedding w β)
    (hbase : ∀ a : K, β (algebraMap (SAV.Place.finite w).Completion _
      (algebraMap K (SAV.Place.finite w).Completion a)) = j (algebraMap K (Kbar K F) a)) :
    ∃ G ∈ markedResidueGraphs φ f p, ∀ a : Kbar K F, ((a : Ω F), j a) ∈ G := by
  let v := SAV.Place.finite w
  let b : Kbar K F →+* Qpbar p := β.comp ((v.lift K).top.comp φ.symm.toAlgHom).toRingHom
  have hb (a : K) : j (algebraMap K (Kbar K F) a) = b (algebraMap K (Kbar K F) a) := by
    change _ = β ((v.lift K).top (φ.symm (algebraMap K (Kbar K F) a)))
    rw [φ.symm.commutes, (v.lift K).comm]
    exact (hbase a).symm
  let ψ := IsAlgClosure.equiv K (Kbar K K) (Kbar K F)
  obtain ⟨δ, hδ⟩ := exists_aut_of_agree (j.comp ψ.toRingHom) (b.comp ψ.toRingHom) (by
    intro a
    change j (ψ (algebraMap K (Kbar K K) a)) = b (ψ (algebraMap K (Kbar K K) a))
    rw [ψ.commutes]
    exact hb a)
  obtain ⟨g, hg⟩ := surjective_res_of_curve hF (ψ.autCongr δ)
  have hgj (a : Kbar K F) : j a = b (res K F g a) := by
    rw [hg]
    change j a = b (ψ (δ (ψ.symm a)))
    have hh := hδ (ψ.symm a)
    change j (ψ (ψ.symm a)) = b (ψ (δ (ψ.symm a))) at hh
    simpa only [ψ.apply_symm_apply] using hh
  obtain ⟨Z, hZ⟩ := hmax w
  refine ⟨twistedMarkedGraph Z g β, ⟨w, Z, g, β, hZ, hβ, rfl⟩, ?_⟩
  intro a
  let c := res K F g a
  have hc : g (a : Ω F) = (c : Ω F) := (res_apply_coe K F g a).symm
  have hz : g (a : Ω F) ∈ Z.W := by
    rw [hc, ← Z.coe_c c]
    exact (Z.c c).property
  refine ⟨(le_sup_left : (Kbar K F).toSubfield ≤ geomField K F) a.property, hz, ?_⟩
  change β (Z.r ⟨g (a : Ω F), hz⟩) = j a
  have heq : (⟨g (a : Ω F), hz⟩ : Z.W) = Z.c c :=
    Subtype.ext (hc.trans (Z.coe_c c).symm)
  rw [heq]
  calc
    β (Z.r (Z.c c)) = β ((v.lift K).top (φ.symm c)) := by
      exact congrArg β (by simpa only [φ.apply_symm_apply] using Z.on_constants (φ.symm c))
    _ = j a := (hgj a).symm

/-- Each conjugate coordinate at a split embedding appears in the family of
marked residue graphs in draft Lemma 8.2 (`lem:graph`). The local input
provides an integral embedding above the split embedding on `K`. -/
theorem exists_aligned_markedResidueGraph_of_split_embedding
    (hF : IsCurveFunctionField K F) (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (f : GK K F → Pi1 K F)
    (hmax : ∀ w : HeightOneSpectrum (𝓞 K), ∃ Z : MarkedPlace φ f (SAV.Place.finite w),
      Z.HasMaximalDomain)
    (p : Nat.Primes) (e : Kbar K F →+* Qpbar p) (he : SplitsConjugates p e)
    (τ : RingAut (Kbar K F)) :
    ∃ G ∈ markedResidueGraphs φ f p, ∀ a : Kbar K F, ((a : Ω F), e (τ a)) ∈ G := by
  let j := e.comp τ.toRingHom
  obtain ⟨w, β, hβ, hbase⟩ := exists_integralLocalEmbedding_of_split_embedding p j (he τ)
  exact exists_aligned_markedResidueGraph_of_local_embedding hF φ f hmax p j w β hβ hbase

/-- One geometric mark for every conjugate coordinate at a fixed embedding
(draft §8, `lem:graph`). All the coordinates use the same local field. -/
structure MarkedTuple (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (f : GK K F → Pi1 K F) (p : Nat.Primes) (e : Kbar K F →+* Qpbar p) where
  /-- The graph at each coordinate. -/
  value : RingAut (Kbar K F) → Set (Ω F × Qpbar p)
  /-- Each coordinate comes from a mark. -/
  marked : ∀ τ, value τ ∈ markedResidueGraphs φ f p
  /-- The embedding on the constants specifies the coordinate. -/
  constants : ∀ τ (a : Kbar K F), ((a : Ω F), e (τ a)) ∈ value τ

variable {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {p : Nat.Primes} {e : Kbar K F →+* Qpbar p}

/-- A point condition reads off the geometric place in one coordinate.
For a graph condition, pulling back that coordinate must give a mark. -/
def MarkedTuple.Satisfies (t : MarkedTuple φ f p e) : MarkCondition K F → Prop
  | .point τ W => ∀ x ∈ geomField K F, x ∈ W ↔ ∃ z, (x, z) ∈ t.value τ
  | .graph τ σ => (Prod.map σ id) ⁻¹' t.value τ ∈ markedResidueGraphs φ f p

/-- The selected coordinate gives the witness for a point or graph comparison. -/
theorem MarkedTuple.holds (t : MarkedTuple φ f p e) {D : MarkCondition K F}
    (h : t.Satisfies D) : D.Holds φ f p e := by
  cases D with
  | point τ _ | graph τ _ => exact ⟨t.value τ, t.marked τ, t.constants τ, h⟩

/-- At every split prime all conjugate marks can be taken simultaneously
at the prescribed embeddings, as used in Lemma 8.2 (`lem:graph`). -/
theorem exists_markedTuple (hF : IsCurveFunctionField K F)
    (hmax : ∀ w : HeightOneSpectrum (𝓞 K), ∃ Z : MarkedPlace φ f (SAV.Place.finite w),
      Z.HasMaximalDomain)
    (he : SplitsConjugates p e) : Nonempty (MarkedTuple φ f p e) := by
  choose G hG hconstants using
    exists_aligned_markedResidueGraph_of_split_embedding hF φ f hmax p e he
  exact ⟨G, hG, hconstants⟩

end SectionConjecture.PartI
