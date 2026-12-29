import SectionConjecture.Phase2.NodeArcExtension
import SectionConjecture.Standard.NodeCircuit

/-!
# Lifting a split chart to the geometric field

For §4, `lem:stable-edge-root`, of *The p-adic section conjecture*
(6 October 2026). The local ring contains the valuation ring of the
constants. The two component valuations restrict to that valuation ring
and distinguish the first parameter from every algebraic constant.
-/

namespace SectionConjecture.Phase2.DeepLevels

open Standard.NodeExpansion
open scoped NNReal unitInterval IntermediateField

variable {k C K L R : Type} [Field k] [Field C] [Field K] [Field L]
    [CommRing R] [Algebra R K] [Algebra k K] {V : ValuationSubring k}
    {δ : k} {ρ : ℝ≥0} {N : SplitNode R K}

/-- Conditions on the local chart over the smaller constants. Only
residue representatives are needed for the expansion. -/
structure OverBase (N : SplitNode R K) (V : ValuationSubring k) (δ : k) : Prop where
  mul : algebraMap N.A K (N.u * N.w) = algebraMap k K δ
  contains : ∀ a ∈ V, ∃ b : N.A, algebraMap k K a = algebraMap N.A K b
  residues : ∀ a : N.A, ∃ (c : k) (b e : N.A), algebraMap N.A K a =
    algebraMap k K c + algebraMap N.A K N.u * algebraMap N.A K b +
      algebraMap N.A K N.w * algebraMap N.A K e

namespace OverBase

variable (B : OverBase N V δ) (hr : IsCoatom V) (hρ : 0 < ρ) (hρ' : ρ < 1)

include B hr in
/-- Every point of the arc lies above the original valuation ring. -/
theorem restrict (t : I) (a : k) :
    N.path hρ hρ' t (algebraMap k K a) ≤ 1 ↔ a ∈ V := by
  let v := N.path hρ hρ' t
  have hle : V ≤ (v.comap (algebraMap k K)).valuationSubring := by
    intro y hy
    obtain ⟨b, hb⟩ := B.contains y hy
    rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, hb]
    rw [show v = arc N.params N.maximal K hρ hρ' t from rfl, arc, fractionValuation_map]
    exact valuation_le_one _ N.params N.maximal b
  have hne : (v.comap (algebraMap k K)).valuationSubring ≠ ⊤ := by
    intro he
    have h : δ⁻¹ ∈ (v.comap (algebraMap k K)).valuationSubring := by rw [he]; trivial
    rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, map_inv₀, ← B.mul,
      show v = arc N.params N.maximal K hρ hρ' t from rfl, map_inv₀, arc_mul] at h
    exact ((one_lt_inv₀ hρ).mpr hρ').not_ge h
  have he := (hr.le_iff.mp hle).resolve_left hne
  exact SetLike.ext_iff.mp he a

variable [Algebra k C] [Algebra.IsAlgebraic k C] [Algebra k L] [Algebra C L]
    [IsScalarTower k C L] [Algebra K L] [IsScalarTower k K L] [IsGalois K L]
    [HenselianLocalRing V] {O : ValuationSubring C}

include B hr hρ hρ' in
/-- Prolong the two component valuations separately. The inverse of
the first parameter is integral at just one of them, whereas integrality
of a constant is independent of the chosen prolongation. -/
theorem transcendental [IsAlgClosed C] (hO : O.comap (algebraMap k C) = V) :
    Transcendental C (algebraMap K L (algebraMap N.A K N.u)) := by
  let x := algebraMap K L (algebraMap N.A K N.u)
  intro hx
  have : Algebra.IsAlgebraic C C⟮x⟯ := IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
  have mem := IntermediateField.mem_adjoin_simple_self C x
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic C⟮x⟯] at mem
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp mem
  have read (t : I) : (ρ ^ (t : ℝ))⁻¹ ≤ 1 ↔ c⁻¹ ∈ O := by
    have hn : ∃ y, 1 < arc N.params N.maximal K hρ hρ' t y := by
      refine ⟨(algebraMap N.A K (N.u * N.w))⁻¹, ?_⟩
      rw [map_inv₀, arc_mul]
      exact (one_lt_inv₀ hρ).mpr hρ'
    obtain ⟨w, hw⟩ := Standard.ValuationInterpolation.exists_prolongation L _ hn
    have hwC (a : k) : w (algebraMap k L a) ≤ 1 ↔ a ∈ V := by
      rw [IsScalarTower.algebraMap_apply k K L, hw]
      exact B.restrict hr hρ hρ' t a
    rw [← consts_of_henselian_prolongation hO hwC, map_inv₀, hc, map_inv₀]
    change _ ↔ (w (algebraMap K L (algebraMap N.A K N.u)))⁻¹ ≤ 1
    rw [hw, arc_left]
  have h0 : c⁻¹ ∈ O := (read 0).mp (by simp)
  have h1 := (read 1).mpr h0
  change (ρ ^ (1 : ℝ))⁻¹ ≤ 1 at h1
  rw [NNReal.rpow_one] at h1
  exact ((one_lt_inv₀ hρ).mpr hρ').not_ge h1

include B hr in
/-- The geometric arc needs only the compositum condition on the
fields. Every fraction of the local ring belongs to the field spanned
by its image, so the same compositum works at every node. -/
theorem lift [IsAlgClosed C] (hO : O.comap (algebraMap k C) = V)
    (hT : HasTorsionValues O (algebraMap k C δ)) (hδ : (algebraMap k C δ)⁻¹ ∉ O)
    (hspan : IntermediateField.adjoin C (Set.range (algebraMap K L)) = ⊤) :
    ∃ v : I → Valuation L ℝ≥0,
      (∀ t, Standard.ValuationInterpolation.InvariantLift (N.path hρ hρ' t) (v t)) ∧
      (∀ a, Continuous fun t ↦ v t a) ∧
      (∀ t c, v t (algebraMap C L c) ≤ 1 ↔ c ∈ O) ∧
      ∀ t, v t (algebraMap C L (algebraMap k C δ)) = ρ := by
  have span : IntermediateField.adjoin C
      (Set.range ((algebraMap K L).comp (algebraMap N.A K))) = ⊤ := by
    apply top_unique
    rw [← hspan]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := N.A) x
    rw [map_div₀]
    exact div_mem (IntermediateField.subset_adjoin C _ ⟨a, rfl⟩)
      (IntermediateField.subset_adjoin C _ ⟨b, rfl⟩)
  obtain ⟨v, hv, cont, -, constants, normalized, -⟩ :=
    exists_continuous_prolongation N.params N.maximal hρ hρ' B.mul hT hδ B.residues span
      (B.transcendental hr hρ hρ' hO) hO (B.restrict hr hρ hρ')
  exact ⟨v, hv, cont, constants, normalized⟩

end OverBase
end SectionConjecture.Phase2.DeepLevels
