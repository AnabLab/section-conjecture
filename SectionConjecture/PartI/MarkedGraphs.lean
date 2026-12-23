import Mathlib.Algebra.Ring.Action.End
import Mathlib.FieldTheory.Fixed
import SectionConjecture.PartI.CompleteSplit
import SectionConjecture.PartI.PointKummer

/-!
# The group preserving the family of local marks

Draft §8, Lemma 8.2 (`lem:graph`). A mark gives a partially defined value
map on the geometric function field. Keep the whole graph of this map.
For a transcendental mark the domain alone is the whole field and does
not determine its values.

The group preserving the marks acts on the geometric function field.
Its fixed constants inside the original number field are the field used
for the product of conjugate curves in the cutoff argument.
-/

noncomputable section

namespace SectionConjecture

open _root_.ValuationSubring
open scoped Pointwise

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- A place on the global algebraic closure, with a value map into a local algebraic
closure, as used for specialization of the division towers in Proposition 9.1
(`prop:pairtest`). The restriction of the valuation to the global field may be trivial. -/
structure MarkedPlace [NumberField K] (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (f : GK K F → Pi1 K F) (v : SAV.Place K) where
  W : ValuationSubring (Ω F)
  [alg : Algebra K W]
  [tower : IsScalarTower K W (Ω F)]
  r : W →ₐ[K] AlgebraicClosure v.Completion
  c : Kbar K F →ₐ[K] W
  coe_c : ∀ x, (c x : Ω F) = x
  on_constants : ∀ x, r (c (φ x)) = (v.lift K).top x
  equivariant : ∀ g : SAV.GK v.Completion, ∃ τ : decompositionSubgroup F W,
    (τ.val : Pi1 K F) = f (φ.autCongr ((v.lift K).res g)) ∧ ∀ z : W, r (τ • z) = g (r z)

end SectionConjecture

namespace SectionConjecture.PartI

/-- The subfield of the original constants fixed by an ambient group of
automorphisms, as in the degree drop in draft Lemma 8.2 (`lem:graph`). -/
def fixedConstantsField (K : Type*) {E : Type*} [Field K] [CharZero K] [Field E]
    [Algebra K E] (H : Subgroup (RingAut E)) : IntermediateField ℚ K :=
  let S := (FixedPoints.subfield H E).comap (algebraMap K E)
  S.toIntermediateField (fun q => SubfieldClass.ratCast_mem S q)

/-- Membership in the smaller field is pointwise invariance of the image
of a constant under the ambient group. -/
@[simp] theorem mem_fixedConstantsField_iff (K : Type*) {E : Type*} [Field K] [CharZero K]
    [Field E] [Algebra K E] (H : Subgroup (RingAut E)) (a : K) :
    a ∈ fixedConstantsField K H ↔ ∀ σ ∈ H, σ (algebraMap K E a) = algebraMap K E a := by
  change algebraMap K E a ∈ MulAction.fixedPoints H E ↔ _
  rw [MulAction.mem_fixedPoints]
  exact Subtype.forall

/-- A graph automorphism moving a constant forces the fixed constants to have
strictly smaller rational degree in draft Lemma 8.2 (`lem:graph`). The fixed
constants form a number field by the intermediate field instance. -/
theorem finrank_fixedConstantsField_lt (K : Type*) {E : Type*} [Field K] [NumberField K]
    [Field E] [Algebra K E] (H : Subgroup (RingAut E))
    (hmove : ∃ σ ∈ H, ∃ a : K, σ (algebraMap K E a) ≠ algebraMap K E a) :
    Module.finrank ℚ (fixedConstantsField K H) < Module.finrank ℚ K := by
  obtain ⟨σ, hσ, a, ha⟩ := hmove
  let S := (fixedConstantsField K H).toSubalgebra.toSubmodule
  have hS : S ≠ ⊤ := by
    intro ht
    have hm : a ∈ S := ht.symm ▸ Submodule.mem_top
    exact ha ((mem_fixedConstantsField_iff K H a).mp hm σ hσ)
  exact Submodule.finrank_lt hS


open IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar integers)
open scoped _root_.NumberField

variable (K F : Type) [Field K] [Field F] [Algebra K F]

/-- The geometric function field in draft §8, Lemma 8.2 (`lem:graph`). -/
abbrev geomField : Subfield (Ω F) :=
  (Kbar K F).toSubfield ⊔ (algebraMap F (Ω F)).fieldRange

variable {K F}

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

/-- An evaluation on a valuation subring is a place when every element of
nonzero value has its inverse in the domain. -/
def _root_.SectionConjecture.MarkedPlace.HasMaximalDomain [NumberField K]
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {v : SAV.Place K} (Z : MarkedPlace φ f v) : Prop :=
  ∀ z : Z.W, Z.r z ≠ 0 → (z : Ω F)⁻¹ ∈ Z.W

/-- The local comparison of residue values in draft §8 preserves the integers
of the completion. -/
def IsIntegralLocalEmbedding [NumberField K] (w : HeightOneSpectrum (𝓞 K))
    {p : ℕ} [Fact p.Prime] (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p) :
    Prop :=
  ∀ a : w.adicCompletion K, a ∈ w.adicCompletionIntegers K →
    β (algebraMap (SAV.Place.finite w).Completion _ a) ∈ integers (Qpbar p)

/-- The graph of the value map of a mark on the geometric function field
after a Galois twist and comparison of local coefficient fields. Its
first projection records the entire domain, which is the whole geometric
field for a transcendental mark. -/
def twistedMarkedGraph [NumberField K] {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} {w : HeightOneSpectrum (𝓞 K)}
    (Z : MarkedPlace φ f (SAV.Place.finite w)) (g : Gal(Ω F / F)) {p : ℕ} [Fact p.Prime]
    (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p) :
    Set (Ω F × Qpbar p) :=
  {z | z.1 ∈ geomField K F ∧ ∃ hz : g z.1 ∈ Z.W, β (Z.r ⟨g z.1, hz⟩) = z.2}

/-- Equality of residue graphs compares their domains as well as their values. -/
theorem exists_mem_twistedMarkedGraph_iff [NumberField K] {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} {w : HeightOneSpectrum (𝓞 K)}
    (Z : MarkedPlace φ f (SAV.Place.finite w)) (g : Gal(Ω F / F)) {p : ℕ} [Fact p.Prime]
    (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p) (x : Ω F) :
    (∃ y, (x, y) ∈ twistedMarkedGraph Z g β) ↔ x ∈ geomField K F ∧ g x ∈ Z.W := by
  constructor
  · rintro ⟨y, hx, hgx, _⟩
    exact ⟨hx, hgx⟩
  · rintro ⟨hx, hgx⟩
    exact ⟨β (Z.r ⟨g x, hgx⟩), hx, hgx, rfl⟩

/-- The residue graphs at a rational prime, allowing every Galois twist and
integral local embedding. The graphs have the maximal domains of genuine places. -/
def markedResidueGraphs [NumberField K] (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (f : GK K F → Pi1 K F) (p : ℕ) [Fact p.Prime] : Set (Set (Ω F × Qpbar p)) :=
  {G | ∃ (w : HeightOneSpectrum (𝓞 K)) (Z : MarkedPlace φ f (SAV.Place.finite w))
    (g : Gal(Ω F / F)) (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p),
    Z.HasMaximalDomain ∧ IsIntegralLocalEmbedding w β ∧ G = twistedMarkedGraph Z g β}

/-- An automorphism preserving the geometric field and permuting the family
of marks at every odd rational prime. Pullback on the first coordinate
compares values and maximal domains on the geometric field. -/
def IsMarkGraph [NumberField K] (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (f : GK K F → Pi1 K F) (σ : RingAut (Ω F)) : Prop :=
  (∀ x, x ∈ geomField K F ↔ σ x ∈ geomField K F) ∧
    ∀ (p : ℕ) [Fact p.Prime], Odd p → ∀ G : Set (Ω F × Qpbar p),
      G ∈ markedResidueGraphs φ f p ↔ (Prod.map σ id) ⁻¹' G ∈ markedResidueGraphs φ f p

private theorem preimage_markGraph_symm {Y : Type*} (σ : RingAut (Ω F))
    (G : Set (Ω F × Y)) :
    (Prod.map σ id) ⁻¹' ((Prod.map (σ⁻¹ : RingAut (Ω F)) id) ⁻¹' G) = G := by
  ext ⟨x, y⟩
  change ((σ⁻¹ : RingAut (Ω F)) (σ x), y) ∈ G ↔ (x, y) ∈ G
  rw [RingAut.inv_apply, RingEquiv.symm_apply_apply]

/-- The subgroup of automorphisms preserving the geometric function field and
the geometric marks, as used in draft §8, Lemma 8.2 (`lem:graph`). -/
def markGraphSubgroup [NumberField K] (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (f : GK K F → Pi1 K F) : Subgroup (RingAut (Ω F)) where
  carrier := {σ | IsMarkGraph φ f σ}
  one_mem' := ⟨fun _ ↦ Iff.rfl, fun _ _ _ _ ↦ Iff.rfl⟩
  mul_mem' := by
    intro σ τ hσ hτ
    change IsMarkGraph φ f σ at hσ
    change IsMarkGraph φ f τ at hτ
    refine ⟨fun x ↦ (hτ.1 x).trans (hσ.1 (τ x)), fun p _ hodd G ↦ ?_⟩
    exact (hσ.2 p hodd G).trans (hτ.2 p hodd ((Prod.map σ id) ⁻¹' G))
  inv_mem' := by
    intro σ hσ
    change IsMarkGraph φ f σ at hσ
    refine ⟨fun x ↦ ?_, fun p _ hodd G ↦ ?_⟩
    · simpa only [RingAut.inv_apply, RingEquiv.apply_symm_apply] using (hσ.1 (σ⁻¹ x)).symm
    · simpa only [preimage_markGraph_symm] using
        (hσ.2 p hodd ((Prod.map (σ⁻¹ : RingAut (Ω F)) id) ⁻¹' G)).symm

/-- A Galois automorphism over the function field preserves its compositum
with the geometric constants. -/
theorem geomField_stable (σ : Gal(Ω F / F)) {x : Ω F} (hx : x ∈ geomField K F) :
    σ x ∈ geomField K F := by
  have hle : geomField K F ≤ (geomField K F).comap σ.toRingHom := by
    refine sup_le ?_ ?_
    · intro z hz
      let c : Kbar K F := ⟨z, hz⟩
      change σ (c : Ω F) ∈ geomField K F
      rw [← res_apply_coe K F σ c]
      exact (le_sup_left : (Kbar K F).toSubfield ≤ geomField K F) (res K F σ c).2
    · rintro _ ⟨a, rfl⟩
      change σ (algebraMap F (Ω F) a) ∈ geomField K F
      rw [AlgEquiv.commutes]
      exact (le_sup_right : (algebraMap F (Ω F)).fieldRange ≤ geomField K F)
        (RingHom.mem_fieldRange.mpr ⟨a, rfl⟩)
  exact hle hx

private theorem geomField_stable_iff (σ : Gal(Ω F / F)) (x : Ω F) :
    x ∈ geomField K F ↔ σ x ∈ geomField K F := by
  refine ⟨geomField_stable σ, fun h ↦ ?_⟩
  simpa only [AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply] using geomField_stable σ⁻¹ h

private theorem preimage_twistedMarkedGraph_galois [NumberField K]
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} {w : HeightOneSpectrum (𝓞 K)}
    (Z : MarkedPlace φ f (SAV.Place.finite w)) (g σ : Gal(Ω F / F)) {p : ℕ} [Fact p.Prime]
    (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p) :
    (Prod.map σ.toRingEquiv id) ⁻¹' twistedMarkedGraph Z g β = twistedMarkedGraph Z (g * σ) β := by
  ext ⟨x, y⟩
  change (σ x ∈ geomField K F ∧ ∃ hx : g (σ x) ∈ Z.W, β (Z.r ⟨g (σ x), hx⟩) = y) ↔
    (x ∈ geomField K F ∧ ∃ hx : g (σ x) ∈ Z.W, β (Z.r ⟨g (σ x), hx⟩) = y)
  rw [geomField_stable_iff σ x]

private theorem preimage_mem_markedResidueGraphs [NumberField K]
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime]
    (σ : Gal(Ω F / F)) {G : Set (Ω F × Qpbar p)} (hG : G ∈ markedResidueGraphs φ f p) :
    (Prod.map σ.toRingEquiv id) ⁻¹' G ∈ markedResidueGraphs φ f p := by
  obtain ⟨w, Z, g, β, hZ, hβ, rfl⟩ := hG
  exact ⟨w, Z, g * σ, β, hZ, hβ, preimage_twistedMarkedGraph_galois Z g σ β⟩

/-- The canonical Galois group over the function field is contained in the
marked subgroup. It permutes the twists of each local mark. -/
theorem mem_markGraphSubgroup_galois [NumberField K] (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (f : GK K F → Pi1 K F) (σ : Gal(Ω F / F)) :
    σ.toRingEquiv ∈ markGraphSubgroup φ f := by
  change IsMarkGraph φ f σ.toRingEquiv
  refine ⟨geomField_stable_iff σ, fun p _ _ G ↦ ⟨preimage_mem_markedResidueGraphs σ, ?_⟩⟩
  intro hG
  have h := preimage_mem_markedResidueGraphs σ⁻¹ hG
  change (Prod.map (σ.toRingEquiv⁻¹ : RingAut (Ω F)) id) ⁻¹' ((Prod.map σ.toRingEquiv id) ⁻¹' G) ∈
    markedResidueGraphs φ f p at h
  have he := preimage_markGraph_symm (σ.toRingEquiv⁻¹) G
  rw [inv_inv] at he
  rwa [he] at h

/-- The two kinds of exceptional loci in draft §6 and Lemma 8.2 (`lem:graph`).
The automorphism `τ` selects a conjugate coordinate. In the graph case `σ`
identifies another coordinate with it on geometric function fields. -/
inductive MarkCondition (K F : Type) [Field K] [Field F] [Algebra K F] where
  | point (τ : RingAut (Kbar K F)) (W : ValuationSubring (Ω F))
  | graph (τ : RingAut (Kbar K F)) (σ : RingAut (Ω F))

variable [NumberField K] (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (f : GK K F → Pi1 K F)

/-- A split embedding at the testing prime, with all conjugates of the
coefficient field in the p-adic numbers. -/
def SplitsConjugates (p : Nat.Primes) (e : Kbar K F →+* Qpbar p) : Prop :=
  ∀ (τ : RingAut (Kbar K F)) (a : K), ∃ t : ℚ_[p.val],
    e (τ (algebraMap K (Kbar K F) a)) = algebraMap ℚ_[p.val] (Qpbar p) t

/-- At the embedding `e`, a point condition prescribes the domain of the
geometric place. A graph condition prescribes the whole pullback of its
residue map, including the values at transcendental marks. -/
def MarkCondition.Holds (p : Nat.Primes) (e : Kbar K F →+* Qpbar p) :
    MarkCondition K F → Prop
  | .point τ W =>
    ∃ G ∈ markedResidueGraphs φ f p, (∀ a : Kbar K F, ((a : Ω F), e (τ a)) ∈ G) ∧
      ∀ x ∈ geomField K F, x ∈ W ↔ ∃ z, (x, z) ∈ G
  | .graph τ σ =>
    ∃ G ∈ markedResidueGraphs φ f p, (∀ a : Kbar K F, ((a : Ω F), e (τ a)) ∈ G) ∧
      (Prod.map σ id) ⁻¹' G ∈ markedResidueGraphs φ f p

/-- At the field `E` the point must be geometric and the two coordinates
of a graph must be distinct. -/
def MarkCondition.Allowed (E : IntermediateField ℚ K) : MarkCondition K F → Prop
  | .point _ W => (∀ c : Kbar K F, (c : Ω F) ∈ W) ∧ ∃ a : F, algebraMap F (Ω F) a ∉ W
  | .graph _ σ => (∀ x, x ∈ geomField K F ↔ σ x ∈ geomField K F) ∧
      ∃ a ∈ E, σ (algebraMap K (Ω F) a) ≠ algebraMap K (Ω F) a

end SectionConjecture.PartI
