import SectionConjecture.LogBound.SeedEstimates.ScalarDesk
import SectionConjecture.LogBound.TorusCharts.ScalarAnchors
import SectionConjecture.LogBound.PeriodFlags.JetDescent
import OAI.AlgebraicGeometry.AbelianScheme.TateComparison.CountableResidueFields
import OAI.NumberTheory.Transcendence.Fields.CountableImages
import Mathlib.Algebra.AlgebraicCard

/-!
# The ordinary scalar diagram and its jet coefficients on the occupied open

For #2719 and #2721. Retain the given list of regular functions and the
numerators and denominators of the logarithmic derivatives. One rational
chart now supports both the anchored coordinate families and the generic
mark used by the diagram. The smaller field reads the original jet rows
at all orders by `JetOver.jets`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusCharts.ScalarOpen

open SAV AV Vertical Vertical.Family MvPolynomial MarkedCharts PeriodFlags Function
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open SeedEstimates.CircleSeed.GeometricTree.Ordinary

private theorem retain_fractions {A E ι : Type} [CommRing A] [Field E]
    [Algebra A E] [IsFractionRing A E] [Finite ι] (t : ι → E) :
    ∃ s : Set A, s.Finite ∧ ∀ {F : Type} [Field F] (σ : F →+* E),
      (∀ a ∈ s, algebraMap A E a ∈ Set.range σ) → ∀ i, t i ∈ Set.range σ := by
  choose p q _ h using fun i => IsFractionRing.div_surjective A (t i)
  refine ⟨Set.range p ∪ Set.range q, (Set.finite_range _).union (Set.finite_range _), ?_⟩
  intro F _ σ hs i
  obtain ⟨x, hx⟩ := hs (p i) (Or.inl (Set.mem_range_self _))
  obtain ⟨y, hy⟩ := hs (q i) (Or.inr (Set.mem_range_self _))
  exact ⟨x / y, by rw [map_div₀, hx, hy, h]⟩

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {n : ℕ} {V : Universal G n} (U : ScalarOpen V.family)
    {E : Type} [Field E] [CharZero E] [Algebra k E]
    [Algebra (MvPolynomial (Fin n) U.C.R) E] [IsScalarTower k (MvPolynomial (Fin n) U.C.R) E]
    [IsFractionRing (MvPolynomial (Fin n) U.C.R) E]

local notation "R₀" => MvPolynomial (Fin n) U.C.R
local notation "B₀" => Localization.Away U.h

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [CharZero E]
    [Algebra k E] [IsScalarTower k R₀ E] in
theorem toField_injective (hh : U.h ≠ 0) :
    Injective (U.toField hh (IsFractionRing.injective R₀ E)) := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers U.h)]
  intro x y
  refine ⟨fun e => congrArg _ e, fun e => ?_⟩
  rw [toField_algebraMap, toField_algebraMap] at e
  rw [IsFractionRing.injective R₀ E e]

/-- One chart, a generic marking and an embedding into the original
function field. The Kummer anchor at the algebraic centre and the
generic jet coordinates are tied by the same bijective ring map. -/
def HasJetDesk {T : V.family.B k} (o : U.At T) (σ₀ : k →+* ℂ) (τ : E →+* ℂ)
    (F₀ : IntermediateField ℚ k) (s : Set B₀) (S : FlagData E (n + (model G).dim)) : Prop :=
  let f := eval₂Hom (algebraMap k B₀) (fun j => ((U.atCentre o).y j).val)
  let toE := U.toField (show U.h ≠ 0 from fun h => o.regular (by rw [h, map_zero]))
    (IsFractionRing.injective R₀ E)
  ∃ (A : RationalChart f) (_ : F₀ ≤ A.F) (H : Hall) (e : H.A ≃+* A.R),
    s ⊆ Set.range A.incl ∧ H.E = A.field σ₀ ∧
    (∀ a : H.A, H.eval H.zero a = σ₀ ((U.atCentre o).centre (A.incl (e a)))) ∧
    ∃ (y : Fin (n + (model G).dim) → H.Aˣ) (hy : ∀ j, y j ≠ 1) (hi : Complex.I ∈ H.E),
      (∀ j, e (y j) = A.chart (X j)) ∧
      (∀ j, A.incl (e (y j)) = ((U.atCentre o).y j).val) ∧
      (∀ (a : Fin (n + (model G).dim) → ℂ) (ha : ∀ j, Complex.exp (a j) = H.eval H.zero (y j)),
        KummerPanel.FamilyAnchors y hy hi a ha) ∧
      ∃ (F : IntermediateField ℚ ℂ) (D : Desk F) (σ : F →+* E) (u : Pass D H)
        (t : FlagData F (n + (model G).dim)),
        Bijective u.ψ ∧ (letI := D.val.toAlgebra; IsFractionRing D.A F) ∧
        (∀ a, σ (D.val (u.ψ a)) = toE (A.incl (e a))) ∧ (∀ a, τ (σ a) = a.val) ∧
        (∀ j, t.y j = D.val (u.ψ (y j))) ∧ JetOver σ t S

set_option maxHeartbeats 800000 in
theorem jet_desk {T : V.family.B k} (o : U.At T) (σ₀ : k →+* ℂ) (τ : E →+* ℂ)
    (hτ : ∀ c, τ (algebraMap k E c) = σ₀ c)
    (F₀ : IntermediateField ℚ k) [FiniteDimensional ℚ F₀]
    (s : Set B₀) (hs : s.Finite) (b : Module.Basis (Fin (n + (model G).dim)) k V.E.total.ratLie) :
    letI := U.domain o
    letI : Algebra.IsAlgebraic R₀ E :=
      IsFractionRing.comap_isAlgebraic_iff.mpr (inferInstance : Algebra.IsAlgebraic E E)
    U.HasJetDesk o σ₀ τ F₀ s
      (U.flagData (fun h => o.regular (by rw [h, map_zero])) (IsFractionRing.injective R₀ E) b) := by
  have := U.domain o
  have : Algebra.IsAlgebraic R₀ E :=
    IsFractionRing.comap_isAlgebraic_iff.mpr (inferInstance : Algebra.IsAlgebraic E E)
  let hh : U.h ≠ 0 := fun h => o.regular (by rw [h, map_zero])
  let inj := IsFractionRing.injective R₀ E
  let S := U.flagData hh inj b
  let inc := U.toField hh inj
  obtain ⟨m, hm, keep⟩ := retain_fractions (A := R₀) (fun p : Fin (n + (model G).dim) × Fin (n + (model G).dim) => S.dlog (S.δ p.1) p.2)
  obtain ⟨A, hf, H, e, range, he, hc, eval, y, hy, hi, ey, ay, anchors⟩ :=
    U.family_anchors_with o σ₀ F₀ (s ∪ algebraMap R₀ B₀ '' m) (hs.union (hm.image _))
  let f := inc.comp (A.incl.comp e.toRingHom)
  have hconst (a : H.E) : τ (f (algebraMap H.E H.A a)) = a.val := by
    obtain ⟨c, hσ, ec⟩ := hc a
    change τ (inc (A.incl (e _))) = _
    rw [ec, IsScalarTower.algebraMap_apply k R₀ B₀, toField_algebraMap,
      ← IsScalarTower.algebraMap_apply k R₀ E, hτ, hσ]
  obtain ⟨F, D, σ, u, bij, frac, val, agree⟩ := generic_desk H f
    ((U.toField_injective hh).comp (A.inj.comp e.injective)) τ hconst
  have mem (a : R₀) (ha : a ∈ m) : algebraMap R₀ E a ∈ Set.range σ := by
    obtain ⟨z, hz⟩ := range (Or.inr (Set.mem_image_of_mem _ ha))
    refine ⟨D.val (u.ψ (e.symm z)), ?_⟩
    rw [val]
    change inc (A.incl (e (e.symm z))) = _
    rw [e.apply_symm_apply, hz, toField_algebraMap]
  have hg (j i : Fin (n + (model G).dim)) : S.dlog (S.δ j) i ∈ Set.range σ := keep σ mem (j, i)
  choose g hlog using hg
  have hcoord (i : Fin (n + (model G).dim)) : σ (D.val (u.ψ (y i))) = S.y i := by
    rw [val]
    change inc (A.incl (e (y i))) = U.coords E i
    rw [ay, atCentre_unit, toField_algebraMap]
    rfl
  obtain ⟨t, ht, overJet⟩ := JetOver.descend S (U.coords_independent hh inj)
    σ _ hcoord g hlog
  exact ⟨A, hf, H, e, fun _ h => range (Or.inl h), he, eval, y, hy, hi, ey, ay,
    anchors, F, D, σ, u, t, bij, frac, val, agree, fun i => congrFun ht i, overJet⟩

open OAI.AlgebraicGeometry.AbelianScheme.TateComparison
open OAI.NumberTheory.Transcendence.Fields

include U in
omit [IsAlgClosed k] [IsScalarTower k R₀ E] in
/-- There is a generic embedding above the specified embedding of the
algebraic constants. No choice of mark, jet order or test list enters it. -/
theorem extend_scalars (σ₀ : k →+* ℂ) :
    ∃ τ : E →+* ℂ, ∀ c, τ (algebraMap k E c) = σ₀ c := by
  have : Countable k := by
    apply Set.countable_univ_iff.mp
    exact (Algebraic.countable ℚ k).mono fun a _ => Algebra.IsAlgebraic.isAlgebraic a
  have : Algebra.FiniteType k R₀ :=
    Algebra.FiniteType.trans (S := U.C.R) inferInstance inferInstance
  have := CountableResidueFields.countable_finiteType k R₀
  have := CountableResidueFields.countable_localization R₀ E (nonZeroDivisors R₀)
  obtain ⟨f⟩ := CountableComplexEmbedding.countable_field_has_complex_embedding E
  obtain ⟨α, hα⟩ := conjugate_of_countable (f.comp (algebraMap k E)) σ₀
    (Set.countable_range _) (fun c => by simp)
  exact ⟨α.toRingHom.comp f, hα⟩

end SectionConjecture.LogBound.TorusCharts.ScalarOpen

namespace SectionConjecture.LogBound.PeriodFlags

open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open SeedEstimates.CircleSeed.GeometricTree.Ordinary

variable {F E : Type} [Field F] [Field E] [CharZero F] [CharZero E] {h d R : ℕ}

/-- The embedded flag itself agrees at all steps, including the two
constant ranges and the case of no nontrivial jet levels. -/
theorem JetOver.flag_scale {σ : F →+* E} {t : FlagData F h} {S : FlagData E h}
    (a : JetOver σ t S) (d R : ℕ) :
    (flag t d R).vecScale σ = flag S d R := by
  funext j
  change vecSpan σ (flag t d R j) = _
  by_cases low : j ≤ -(R : ℤ)
  · simp [flag, low, vecSpan_top]
  by_cases high : 0 < j
  · simp [flag, low, high, vecSpan_bot]
  let i := (j + R).toNat
  have hi : 1 ≤ i := by dsimp [i]; omega
  have hr : i ≤ R := by dsimp [i]; omega
  rw [show j = (i : ℤ) - R by dsimp [i]; omega, flag_eq_ker t d R hi hr,
    flag_eq_ker S d R hi hr, vecSpan_ker, a.jets]

/-- Read the generic target of the very same chart that is used at
the ordinary centres, in the original function field. -/
theorem JetOver.chart_eq {K : IntermediateField ℚ ℂ} {σ : K →+* E}
    {t : FlagData K h} {S : FlagData E h} (a : JetOver σ t S)
    {g : FrameData t d R} {D : Desk K} (c : JetChart g D) :
    c.target (σ.comp D.val) = flag S d R := by
  rw [← a.flag_scale d R, ← c.generic, JetChart.target, JetChart.target, ModuleFlag.scale_frame]
  rfl

end SectionConjecture.LogBound.PeriodFlags
