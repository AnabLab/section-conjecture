import SectionConjecture.Phase2.Patching.Constants
import SectionConjecture.Phase2.Patching.Disks
import SectionConjecture.Phase2.Patching.Geometric
import SectionConjecture.Phase2.Patching.Gluing
import SectionConjecture.PartI.Horizontal

/-!
# Disks about the ramified places

The disks about the ramified geometric places and the constants of the gluing step of §3
(`prop:patching`) of *The p-adic section conjecture* (6 October 2026), in the notation of the
geometric function field.
-/

namespace SectionConjecture.Phase2

open Standard
open _root_.ValuationSubring

/-- The disk functions of `exists_disk_functions` form a disk system (see *The p-adic section
conjecture*, 6 October 2026, §3, `prop:patching`). -/
theorem exists_isDiskSystem {K C X : Type} [Field K] [NontriviallyNormedField C] [Algebra K C]
    [Field X] [Algebra K X] [IsAlgClosed K] [CharZero K]
    [WeilCurves.FunctionField.IsFunctionField K X]
    {β : Type} [Finite β] (P : β → WeilCurves.FunctionField.Place K X) (hP : Function.Injective P)
    (τ υ : β → X) (hτ0 : ∀ Q, τ Q ≠ 0) (hτ : ∀ Q, τ Q ∈ (P Q).1.nonunits)
    (hυ : ∀ Q, υ Q ∈ (P Q).1.nonunits) {ϖ : K} (hϖ0 : ϖ ≠ 0) (hϖ : ‖algebraMap K C ϖ‖ < 1) :
    ∃ L : β → ℕ, ∀ π : β → K, (∀ Q, π Q ≠ 0) →
      (∀ Q, ‖algebraMap K C (π Q)‖ ≤ ‖algebraMap K C ϖ‖ ^ L Q) →
        ∃ x : β → X, IsDiskSystem K C P τ υ ϖ π x := by
  let Z (Q : β) : Set (WeilCurves.FunctionField.Place K X) :=
    {R | R ≠ P Q ∧ (R ∈ Set.range P ∨ ¬ (τ Q ∈ R.1 ∧ (τ Q)⁻¹ ∈ R.1))}
  have hZ (Q : β) : (Z Q).Finite := by
    refine ((Set.finite_range P).union
      (WeilCurves.FunctionField.Place.finite_setOf_ord_ne_zero (k := K) (τ Q))).subset ?_
    rintro R ⟨-, h | h⟩
    · exact .inl h
    · refine .inr fun h0 ↦ h ⟨R.mem_of_ord_nonneg h0.ge, R.mem_of_ord_nonneg ?_⟩
      rw [R.ord_inv, h0, neg_zero]
  obtain ⟨L, hL⟩ := exists_disk_functions (C := C) P hP τ υ hτ0 hτ hυ Z hZ (fun Q h ↦ h.1 rfl)
    hϖ0 hϖ
  refine ⟨L, fun π hπ0 hπ ↦ ?_⟩
  obtain ⟨x, h1, h2, h3, h4⟩ := hL π hπ0 hπ
  exact ⟨x, h1, h2, fun Q R hR h ↦ h3 Q R ⟨hR, h⟩, fun V hV Q h ↦ ⟨(h4 V hV Q h).1,
    (h4 V hV Q h).2.1⟩, fun V hV Q h ↦ (h4 V hV Q h.ge).2.2.1 h, fun V hV Q h ↦ by
      rcases h.eq_or_lt with h' | h'
      exacts [((h4 V hV Q h).2.2.1 h'.symm).le, ((h4 V hV Q h).2.2.2 h').le]⟩

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

attribute [local instance] constantsAlgebra isScalarTower_constants

/-- A valuation ring of `Ω` over a place of `F` induces a place of each intermediate curve. -/
theorem exists_place_of_liesOver {L : Type} [Field L] [Algebra (Kbar k F) L] [Algebra F L]
    [Algebra L (Ω F)] [IsScalarTower (Kbar k F) L (Ω F)] [IsScalarTower F L (Ω F)]
    [WeilCurves.FunctionField.IsFunctionField (Kbar k F) L] {V : ValuationSubring (Ω F)}
    {P : Place k F} (hV : LiesOver k F V P) :
    ∃ Q : WeilCurves.FunctionField.Place (Kbar k F) L, V.comap (algebraMap L (Ω F)) = Q.1 := by
  refine ⟨⟨V.comap (algebraMap L (Ω F)), fun htop ↦ ?_, fun c ↦ ?_⟩, rfl⟩
  · obtain ⟨z, hz0, hz⟩ := P.exists_ord_one_ne_zero
    have hm : algebraMap F L z⁻¹ ∈ V.comap (algebraMap L (Ω F)) := htop ▸ trivial
    change algebraMap L (Ω F) (algebraMap F L z⁻¹) ∈ V at hm
    rw [← IsScalarTower.algebraMap_apply] at hm
    have h := (hV z⁻¹).mp hm
    rw [P.ord_inv hz0, hz] at h
    exact (h.resolve_left (inv_ne_zero hz0)).not_gt (by decide)
  · change algebraMap L (Ω F) (algebraMap (Kbar k F) L c) ∈ V
    rw [← IsScalarTower.algebraMap_apply]
    exact coe_mem_of_liesOver hV c

/-- The residue field at a valuation ring over a place of `F` consists of the constants. -/
theorem exists_sub_mem_nonunits_of_liesOver [CharZero k] (hF : IsCurveFunctionField k F)
    {V : ValuationSubring (Ω F)} {P : Place k F} (hV : LiesOver k F V P) {x : Ω F} (hx : x ∈ V) :
    ∃ c : Kbar k F, x - c ∈ V.nonunits := by
  have : CharZero (Kbar k F) :=
    charZero_of_injective_algebraMap (algebraMap k (Kbar k F)).injective
  have : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  have : Algebra.IsAlgebraic K₀ (Ω F) := Algebra.IsAlgebraic.tower_top (K := F) K₀
  let L : IntermediateField K₀ (Ω F) := IntermediateField.adjoin K₀ {x}
  have : FiniteDimensional K₀ L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have := (isCurveFunctionField_of_finite_adjoin hF L).isFunctionField
  have : IsScalarTower (Kbar k F) L (Ω F) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F L (Ω F) := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨Q, hQ⟩ := exists_place_of_liesOver (L := L) hV
  let y : L := ⟨x, IntermediateField.mem_adjoin_simple_self K₀ x⟩
  have hQV (z : L) : (z : Ω F) ∈ V ↔ z ∈ Q.1 := by rw [← hQ]; rfl
  obtain ⟨c, hc⟩ := FreeCoverRigidity.exists_sub_mem_nonunits Q ((hQV y).mp hx)
  refine ⟨c, ?_⟩
  rw [mem_nonunits_iff_or] at hc ⊢
  rcases hc with h | h
  · exact .inl (congrArg Subtype.val h)
  · exact .inr fun h' ↦ h ((hQV _).mp h')

/-- **The algebraic constants in `ℂ_p`.** The absolute value of `ℂ_p` induces the valuation of `W`
on the algebraic constants (see *The p-adic section conjecture*, 6 October 2026, §3,
`prop:patching`). -/
theorem exists_constants_norm (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    (W : ValuationSubring (Ω F))
    (hW : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∉ W) :
    ∃ κ : Kbar k F →+* ℂ_[p], DenseRange κ ∧ ‖κ p‖ = 1 / (p : ℝ) ∧
      ∀ (c : Kbar k F) (n : ℤ), ‖κ c‖ ≤ ‖κ p‖ ^ n ↔
        W.valuation (c : Ω F) ≤ W.valuation (p : Ω F) ^ n := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  have : CharZero (Kbar k F) :=
    charZero_of_injective_algebraMap (algebraMap k (Kbar k F)).injective
  have : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  let : Algebra ℚ_[p] (Kbar k F) := ((algebraMap k (Kbar k F)).comp (algebraMap ℚ_[p] k)).toAlgebra
  have : IsScalarTower ℚ_[p] k (Kbar k F) := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic ℚ_[p] k := Algebra.IsAlgebraic.of_finite ℚ_[p] k
  have : Algebra.IsAlgebraic ℚ_[p] (Kbar k F) := Algebra.IsAlgebraic.trans ℚ_[p] k (Kbar k F)
  obtain ⟨κ, h1, h2, h3⟩ := exists_constants_embedding (p := p)
    (W.comap (algebraMap (Kbar k F) (Ω F))) hW fun h ↦ hp (by
      have h' : algebraMap (Kbar k F) (Ω F) (p : Kbar k F)⁻¹ ∈ W := h
      rwa [map_inv₀, map_natCast] at h')
  refine ⟨κ, h1, h3, fun c n ↦ ?_⟩
  have hp0 : (p : Kbar k F) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpΩ : (p : Ω F) ≠ 0 := by simpa using (algebraMap (Kbar k F) (Ω F)).injective.ne hp0
  have h4 := h2 (c * (p : Kbar k F) ^ (-n))
  rw [map_mul, map_zpow₀, norm_mul, norm_zpow, zpow_neg, ← div_eq_mul_inv,
    div_le_one₀ (zpow_pos (by simpa using hp0) n)] at h4
  rw [h4]
  change algebraMap (Kbar k F) (Ω F) _ ∈ W ↔ _
  rw [← W.valuation_le_one_iff, map_mul, map_zpow₀, map_mul, map_zpow₀, zpow_neg,
    ← div_eq_mul_inv, map_natCast, div_le_one₀ (zpow_pos ((Valuation.pos_iff _).mpr hpΩ) n)]
  rfl

end SectionConjecture.Phase2
