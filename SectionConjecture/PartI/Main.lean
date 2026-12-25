import Mathlib.GroupTheory.Abelianization.Finite
import Mathlib.RingTheory.Localization.BaseChange
import SectionConjecture.AbelianVarieties.Tate
import SectionConjecture.AbelianVarieties.Local.Recurrence
import SectionConjecture.AbelianVarieties.Subvariety.Projectors
import SectionConjecture.Curves.GenusComparison
import SectionConjecture.Curves.Hurwitz
import SectionConjecture.Inputs.OpenAI
import SectionConjecture.Inputs.Classical
import SectionConjecture.LogBound.Kummer.Constants
import SectionConjecture.LogBound.Statement
import SectionConjecture.NumberField.OddDecomposition
import SectionConjecture.PartI.Avoid
import SectionConjecture.PartI.ConstantGenus
import SectionConjecture.PartI.FiniteLogTest
import SectionConjecture.PartI.Pic0FG
import SectionConjecture.PartI.PointKummer
import SectionConjecture.PartI.PointSection
import SectionConjecture.PartI.GeometricBaseChange
import SectionConjecture.PartI.GeometricFixedPoints
import SectionConjecture.PartI.PointedRestriction
import SectionConjecture.PartI.GeometricRestriction
import SectionConjecture.PartI.InertiaLift
import SectionConjecture.PartI.FreeEtale
import SectionConjecture.PartI.LocalConstants
import SectionConjecture.PartI.Restriction
import SectionConjecture.PartI.SplitAvoidance
import SectionConjecture.PartI.JointLogs
import SectionConjecture.PartI.GeometricValues
import SectionConjecture.PartI.OmissionLevel
import SectionConjecture.PartI.CompleteSplit
import SectionConjecture.PartI.MarkedTuple
import SectionConjecture.PartI.MarkCurveDescent
import SectionConjecture.PartI.LevelResidue
import SectionConjecture.PartI.DescentPi1
import SectionConjecture.PartI.MarkTransport
import SectionConjecture.PartI.MarkRigidity
import SectionConjecture.PartI.MarkedValuation
import SectionConjecture.PartI.TowerSpace
import SectionConjecture.PartI.CoordEndo
import SectionConjecture.PartI.FactorDeck
import SectionConjecture.PartI.DeckFibres
import SectionConjecture.PartI.AbelAut
import SectionConjecture.PartI.MarkedTests
import SectionConjecture.PartI.MarkedComparison
import SectionConjecture.PartI.CompletionSubgroup
import SectionConjecture.PartI.MarkLift
import SectionConjecture.PartI.MarkResiduePullback
import SectionConjecture.PartI.AbelPoint
import SectionConjecture.PartI.PointField
import SectionConjecture.PartI.AbelBaseChange
import SectionConjecture.PartI.LocalTower
import SectionConjecture.PartI.UnramifiedRadicals
import SectionConjecture.PartI.RadicalDivisor
import SectionConjecture.PartI.GenericAbel
import SectionConjecture.PartI.NormalizedAbel
import SectionConjecture.PartI.Separation
import SectionConjecture.PartI.TowerNormalizedAbel
import SectionConjecture.PartI.AbelRigidity
import SectionConjecture.PartI.IntrinsicDivisor
import SectionConjecture.PartI.KummerCriterion
import SectionConjecture.PartI.ForgetCentreReduction
import SectionConjecture.NumberField.SplitCompletely
import SectionConjecture.PartI.MetroTowerProof
import SectionConjecture.PartI.RetainedFactor
import SectionConjecture.PartI.TowerLifts
import SectionConjecture.PartI.DefectRestriction
import SectionConjecture.PartI.DefectRank
import SectionConjecture.PartI.EmbCpLogarithm
import SectionConjecture.Standard.ChoiceOfPrime
import SectionConjecture.PartI.LevelChart
import SectionConjecture.PartI.LevelDominance
import SectionConjecture.PartI.AbelGenerate
import SectionConjecture.PartI.PlaceSpecialization
import SectionConjecture.PartI.JointLogsHom
import SectionConjecture.PartI.CoverDescent
import SectionConjecture.PartI.LocalGlobalConj
import SectionConjecture.Foundations.BaseChangeHom
import SectionConjecture.PartI.LevelTuples
import SectionConjecture.PartI.CoordEmb
import SectionConjecture.PartI.TransportTate
import SectionConjecture.PartI.LocalMarkDescent
import SectionConjecture.PartI.MarkedValueUniqueness
import SectionConjecture.PartI.LevelValues

/-!
# Part I: from the logarithm bound (L) to the section conjecture (draft §§2–9)

The deduction of draft Thm 1.1 (`thm:main6`) from (L) (Thm 1.2, `thm:as6`) and the
openai/math inputs. The chain is: Thm 5.1 → Props 7.2 and 7.4 → Thm 7.5 → Criterion 6.1
→ Prop 9.1 → Cor 9.4 → Thm 1.1. See `blueprint/PartI.md`.
-/

namespace SectionConjecture

/-- **Point sections exist.** A rational place `P` has a point section. The decomposition group
of a place `W` of `Ω` over `P` maps onto `G_K`, with kernel the inertia group of `W` (the
residue field of `W` is `K̄`, that of `P` is `K`). Inertia dies in `π₁`, so lifting into the
decomposition group gives a continuous splitting. This is the definition of the point map
`X(K) → 𝒮(X/K)` in draft §1 (see Stix, *Rational points and arithmetic of fundamental
groups*, LNM 2054). -/
theorem exists_pointSection_of_isRational (K : Type) [Field K] [NumberField K] (F : Type)
    [Field F] [Algebra K F] (hF : IsCurveFunctionField K F) (P : Place K F)
    (hP : P.IsRational) : ∃ s : GaloisSection K F, IsPointSection K F P s :=
  exists_pointSection K F hP

/-- **Injectivity of the point map.** A Galois section is a point section for at most one
rational place. Draft Cor 9.4 (`cor:full`), last sentence: "Injectivity follows by Abel
embedding and Kummer theory on the finitely generated Mordell–Weil group." Kummer theory
makes the class of `P - Q` divisible by every `N` in `Pic⁰(F/K)`
(`exists_sub_nsmul_mem_principals_of_isPointSection`), which is finitely generated since `F/K`
has a rational place (`Divisor.fg_pic0_of_isRational`), so `P - Q` is principal. In positive
genus this forces `P = Q` (`Place.eq_of_ord_eq_single_sub_single`). -/
theorem pointSection_injective (ci : ClassicalInputs) (K : Type) [Field K] [NumberField K]
    (F : Type) [Field F] [Algebra K F] (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (s : GaloisSection K F) (P Q : Place K F) (hP : P.IsRational) (hQ : Q.IsRational)
    (hsP : IsPointSection K F P s) (hsQ : IsPointSection K F Q s) : P = Q := by
  classical
  have hP' : P.degree = 1 := hP
  have hQ' : Q.degree = 1 := hQ
  have hD : (Finsupp.single P 1 - Finsupp.single Q 1 : Divisor K F).deg = 0 := by
    rw [← Divisor.degHom_apply, map_sub, Divisor.degHom_apply, Divisor.degHom_apply,
      Divisor.deg_single, Divisor.deg_single, hP', hQ', sub_self]
  -- Kummer theory and Mordell–Weil: `P - Q` is principal.
  obtain ⟨u, -, hu⟩ := Divisor.mem_principals_of_forall_exists_sub_nsmul_mem hF
    (Divisor.fg_pic0_of_isRational hF hQ) hD fun N hN =>
      exists_sub_nsmul_mem_principals_of_isPointSection hF s hP hQ hsP hsQ N hN
  -- A function with divisor `P - Q` forces `P = Q` in positive genus.
  refine Place.eq_of_ord_eq_single_sub_single hF (by omega) hQ (u := u) fun R => ?_
  rw [← hu, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [eq_comm]

section Surjectivity

open _root_.ValuationSubring
open scoped Pointwise

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- The representative condition on a section makes it a right inverse of restriction. -/
theorem GaloisSection.pi1Res_apply (s : GaloisSection K F) (g : GK K F) :
    pi1Res K F (s.toHom g) = g := by
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (s.toHom g)
  rw [← hσ]
  exact s.isSection g σ hσ

/-- At each prolongation to `K̄` of an odd finite place, one geometric conjugator works
on the entire decomposition group. The conjugator may depend on the prolongation. -/
def GaloisSection.LocallyConjugateAtOddPlaces (s t : GaloisSection K F) : Prop :=
  ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
    ∃ a ∈ (pi1Res K F).ker, ∀ g ∈ decompositionSubgroup K V,
      a * t.toHom g * a⁻¹ = s.toHom g

/-- The subgroup of the cover pointed by `s` in draft Cor 9.4 (`cor:full`).
We take the geometric subgroup `D = Δ ∩ U`, which is normal in the arithmetic group. -/
noncomputable def GaloisSection.pointedSubgroup (s : GaloisSection K F)
    (U : OpenNormalSubgroup (Pi1 K F)) : Subgroup (Pi1 K F) :=
  (pi1Res K F).ker ⊓ U.toSubgroup ⊔ s.toHom.toMonoidHom.range

/-! ### Geometric conjugation and local conjugacy -/

/-- Global geometric conjugation of `t` preserves local conjugacy with `s`. -/
theorem GaloisSection.LocallyConjugateAtOddPlaces.of_conj {s t t' : GaloisSection K F}
    (h : s.LocallyConjugateAtOddPlaces t) {c : Pi1 K F} (hc : c ∈ (pi1Res K F).ker)
    (htt' : ∀ g, c * t.toHom g * c⁻¹ = t'.toHom g) : s.LocallyConjugateAtOddPlaces t' := by
  intro V hV
  obtain ⟨a, ha, hag⟩ := h V hV
  refine ⟨a * c⁻¹, mul_mem ha (inv_mem hc), fun g hg => ?_⟩
  rw [← htt', ← hag g hg]
  group

/-- **Changing the prolongation.** A geometric conjugator `b` at `V` gives the geometric
conjugator `s(γ) b t(γ)⁻¹` at `γ V`. See `blueprint/PartI.md`, "Diagonal local marks", last
paragraph (draft Cor 9.4, `cor:full`). -/
theorem GaloisSection.exists_conj_decompositionSubgroup_smul {s t : GaloisSection K F}
    {V : ValuationSubring (Kbar K F)} {b : Pi1 K F} (hb : b ∈ (pi1Res K F).ker)
    (h : ∀ g ∈ decompositionSubgroup K V, b * t.toHom g * b⁻¹ = s.toHom g) (γ : GK K F) :
    ∃ b' ∈ (pi1Res K F).ker, ∀ g ∈ decompositionSubgroup K (γ • V),
      b' * t.toHom g * b'⁻¹ = s.toHom g := by
  refine ⟨s.toHom γ * b * (t.toHom γ)⁻¹, ?_, fun g hg => ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hb,
      s.pi1Res_apply, t.pi1Res_apply, mul_one, mul_inv_cancel]
  · have hg' : γ⁻¹ * g * γ ∈ decompositionSubgroup K V := by
      have hg0 : g • γ • V = γ • V := MulAction.mem_stabilizer_iff.mp hg
      refine MulAction.mem_stabilizer_iff.mpr ?_
      rw [mul_smul, mul_smul, hg0, inv_smul_smul]
    have := h _ hg'
    rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv] at this
    calc s.toHom γ * b * (t.toHom γ)⁻¹ * t.toHom g * (s.toHom γ * b * (t.toHom γ)⁻¹)⁻¹
        = s.toHom γ * (b * ((t.toHom γ)⁻¹ * t.toHom g * t.toHom γ) * b⁻¹) *
            (s.toHom γ)⁻¹ := by group
      _ = s.toHom γ * ((s.toHom γ)⁻¹ * s.toHom g * s.toHom γ) * (s.toHom γ)⁻¹ := by
          rw [this]
      _ = s.toHom g := by group

/-! ### Point sections of one rational place are geometrically conjugate -/

/-- For `W` over `P`, an element of `F` lies in `m_W` exactly when it lies in `m_P`. -/
theorem valuation_lt_one_iff_of_liesOver {P : Place K F} {W : ValuationSubring (Ω F)}
    (hW : LiesOver K F W P) (a : F) :
    W.valuation (algebraMap F (Ω F) a) < 1 ↔ a ∈ P.maxSubmodule := by
  refine ⟨fun h => ?_, valuation_lt_one_of_mem_maxSubmodule hW⟩
  by_cases ha0 : a = 0
  · exact .inl ha0
  rcases (valuation_le_one_iff_of_liesOver hW a).mp h.le with h1 | h1
  · exact .inl h1
  refine .inr (lt_of_le_of_ne h1 fun h0 => ?_)
  have hinv : a⁻¹ ∈ P.valuationSubring := .inr (by rw [P.ord_inv ha0, ← h0, neg_zero])
  rw [← valuation_le_one_iff_of_liesOver hW, map_inv₀, map_inv₀] at hinv
  have hv0 : W.valuation (algebraMap F (Ω F) a) ≠ 0 := by
    rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap F (Ω F)).injective]
    exact ha0
  exact not_lt.mpr ((inv_le_one₀ (zero_lt_iff.mpr hv0)).mp hinv) h

/-- **Conjugacy of prolongations.** `Gal(Ω/F)` acts transitively on the places of `Ω` over a
place `P` of `F/K`. We apply Mathlib's profinite transitivity theorem
(`Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`) to the centers in
`omegaIntegers P`; a place over `P` is the localization at its center
(`exists_denominator`). -/
theorem exists_smul_eq_of_liesOver_of_charZero [CharZero K] {P : Place K F}
    {W W' : ValuationSubring (Ω F)} (hW : LiesOver K F W P) (hW' : LiesOver K F W' P) :
    ∃ ρ : Gal(Ω F / F), ρ • W = W' := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set B := P.omegaIntegers
  set A := P.valuationSubring
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul Gal(Ω F / F) B := ⟨continuous_prod_of_discrete_right.mpr fun b =>
    (IsLocallyConstant.desc (fun σ : Gal(Ω F / F) => σ • b) Subtype.val
      (isLocallyConstant_apply (b : Ω F)) Subtype.val_injective).continuous⟩
  have : Algebra.IsInvariant A B Gal(Ω F / F) := ⟨fun b hb => by
    have hfix : (b : Ω F) ∈ (⊥ : IntermediateField F (Ω F)) :=
      (InfiniteGalois.mem_bot_iff_fixed _).mpr fun σ => congrArg Subtype.val (hb σ)
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hfix
    have hyA : y ∈ A := (hW y).mp (hy ▸ b.2 W hW.below)
    exact ⟨⟨y, hyA⟩, Subtype.ext hy⟩⟩
  -- a place over `P` is determined by its center in `B`
  have key : ∀ {W₁ W₂ : ValuationSubring (Ω F)}, LiesOver K F W₁ P → LiesOver K F W₂ P →
      ∀ ρ : Gal(Ω F / F), (∀ b : B, W₂.valuation (ρ b) < 1 → W₁.valuation (b : Ω F) < 1) →
        ∀ y ∈ W₁, ρ y ∈ W₂ := by
    intro W₁ W₂ h₁ h₂ ρ hρ y hy
    obtain ⟨s, hs1, hs⟩ := exists_denominator h₁ hy
    have hsB : s ∈ B := fun V hV => (hs V hV).1
    have hsyB : s * y ∈ B := fun V hV => (hs V hV).2
    have hρs : W₂.valuation (ρ s) = 1 := by
      refine le_antisymm ((W₂.valuation_le_one_iff _).mpr
        (smul_mem_omegaIntegers ρ hsB W₂ h₂.below)) (not_lt.mp fun hlt => ?_)
      exact (ne_of_lt (hρ ⟨s, hsB⟩ hlt)) hs1
    have h2 : W₂.valuation (ρ (s * y)) ≤ 1 :=
      (W₂.valuation_le_one_iff _).mpr (smul_mem_omegaIntegers ρ hsyB W₂ h₂.below)
    rw [map_mul, map_mul, hρs, one_mul] at h2
    exact (W₂.valuation_le_one_iff _).mp h2
  have hBW : B ≤ W.toSubring := fun b hb => hb W hW.below
  have hBW' : B ≤ W'.toSubring := fun b hb => hb W' hW'.below
  let Q : Ideal B := (IsLocalRing.maximalIdeal W).comap (Subring.inclusion hBW)
  let Q' : Ideal B := (IsLocalRing.maximalIdeal W').comap (Subring.inclusion hBW')
  have hQ : ∀ b : B, b ∈ Q ↔ W.valuation (b : Ω F) < 1 := fun b =>
    W.valuation_lt_one_iff (Subring.inclusion hBW b)
  have hQ' : ∀ b : B, b ∈ Q' ↔ W'.valuation (b : Ω F) < 1 := fun b =>
    W'.valuation_lt_one_iff (Subring.inclusion hBW' b)
  have hunder : Q.under A = Q'.under A := by
    ext a
    change algebraMap A B a ∈ Q ↔ algebraMap A B a ∈ Q'
    rw [hQ, hQ', coe_algebraMap_omegaIntegers,
      valuation_lt_one_iff_of_liesOver hW, valuation_lt_one_iff_of_liesOver hW']
  obtain ⟨ρ, hρ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := Gal(Ω F / F)) Q Q' hunder
  have h1 : ∀ y ∈ W, ρ y ∈ W' := key hW hW' ρ fun b hb => by
    have hmem : ρ • b ∈ Q' := (hQ' _).mpr hb
    rw [hρ, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul] at hmem
    exact (hQ b).mp hmem
  have h2 : ∀ y ∈ W', ρ⁻¹ y ∈ W := key hW' hW ρ⁻¹ fun b hb => by
    have hmem : ρ⁻¹ • b ∈ Q := (hQ _).mpr hb
    rw [← inv_inv ρ, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, ← hρ] at hmem
    exact (hQ' b).mp hmem
  refine ⟨ρ, ?_⟩
  ext y
  rw [mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def]
  constructor
  · intro hy
    have := h1 _ hy
    rwa [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at this
  · exact h2 y

/-- Over a number field, any two prolongations of a place of `F/K` are conjugate. -/
theorem exists_smul_eq_of_liesOver [NumberField K] {P : Place K F}
    {W W' : ValuationSubring (Ω F)} (hW : LiesOver K F W P) (hW' : LiesOver K F W' P) :
    ∃ ρ : Gal(Ω F / F), ρ • W = W' :=
  exists_smul_eq_of_liesOver_of_charZero hW hW'

/-- **Point sections of a rational place form one `Δ_X`-conjugacy class.** The places of `Ω`
over `P` are conjugate, the conjugating element can be taken to act trivially on `K̄`
(`exists_mem_decompositionSubgroup_res_eq_of_charZero`), and a section with values in the image of a
decomposition group is unique, since its kernel on `K̄` lies in the inertia kernel
(`mem_inertiaKernel_of_res_eq_one`). Draft §1, definition of the point map. -/
theorem IsPointSection.exists_conj_of_charZero [CharZero K] {P : Place K F} (hP : P.IsRational)
    {t t' : GaloisSection K F} (ht : IsPointSection K F P t) (ht' : IsPointSection K F P t') :
    ∃ c ∈ (pi1Res K F).ker, ∀ g, c * t.toHom g * c⁻¹ = t'.toHom g := by
  obtain ⟨W, hW, htW⟩ := ht
  obtain ⟨W', hW', htW'⟩ := ht'
  obtain ⟨ρ, hρ⟩ := exists_smul_eq_of_liesOver_of_charZero hW hW'
  obtain ⟨ρ', hρW, hres⟩ : ∃ ρ' : Gal(Ω F / F), ρ' • W = W' ∧ res K F ρ' = 1 := by
    obtain ⟨τ, hτ, hτres⟩ :=
      exists_mem_decompositionSubgroup_res_eq_of_charZero hP hW (res K F ρ)⁻¹
    refine ⟨ρ * τ, ?_, ?_⟩
    · rw [mul_smul, MulAction.mem_stabilizer_iff.mp hτ, hρ]
    · rw [map_mul, hτres, mul_inv_cancel]
  refine ⟨(ρ' : Pi1 K F), MonoidHom.mem_ker.mpr hres, fun g => ?_⟩
  obtain ⟨σ, hσ, hσt⟩ := htW g
  obtain ⟨σ', hσ', hσt'⟩ := htW' g
  have hσg : res K F σ = g := t.isSection g σ hσt
  have hσg' : res K F σ' = g := t'.isSection g σ' hσt'
  set ψ := ρ' * σ * ρ'⁻¹
  have hψ : ψ ∈ decompositionSubgroup F W' := by
    refine MulAction.mem_stabilizer_iff.mpr ?_
    rw [← hρW, mul_smul, mul_smul, inv_smul_smul, MulAction.mem_stabilizer_iff.mp hσ]
  have hk : ψ⁻¹ * σ' ∈ inertiaKernel K F := by
    refine mem_inertiaKernel_of_res_eq_one hP hW' (mul_mem (inv_mem hψ) hσ') ?_
    simp only [ψ, map_mul, map_inv, hres, hσg, hσg']
    group
  rw [← hσt, ← hσt', ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
  exact QuotientGroup.eq.mpr hk

/-- Over a number field, two sections of the same rational place are geometrically conjugate. -/
theorem IsPointSection.exists_conj [NumberField K] {P : Place K F} (hP : P.IsRational)
    {t t' : GaloisSection K F} (ht : IsPointSection K F P t) (ht' : IsPointSection K F P t') :
    ∃ c ∈ (pi1Res K F).ker, ∀ g, c * t.toHom g * c⁻¹ = t'.toHom g :=
  ht.exists_conj_of_charZero hP ht'

/-- Transport a point section by translating the valuation subring above its place. -/
theorem IsPointSection.of_conjugate {P : Place K F} {s t : GaloisSection K F}
    (ht : IsPointSection K F P t) {a : Pi1 K F}
    (h : ∀ g, a * t.toHom g * a⁻¹ = s.toHom g) : IsPointSection K F P s := by
  obtain ⟨W, hW, htW⟩ := ht
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective a
  refine ⟨σ • W, fun x => ?_, fun g => ?_⟩
  · rw [mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, AlgEquiv.commutes]
    exact hW x
  · obtain ⟨τ, hτ, he⟩ := htW g
    refine ⟨σ * τ * σ⁻¹, ?_, ?_⟩
    · rw [decompositionSubgroup, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
      exact ⟨τ, hτ, rfl⟩
    · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, he]
      exact h g

/-! ### Local point tests on the curve and its pointed covers -/

/-- **Local Kummer injectivity** for the Abel tests of draft Lemma 9.3 (`lem:fibre`) and
Cor 9.4 (`cor:full`). After geometric conjugation the sections agree modulo the closed
geometric commutator subgroup, so the class of `R - S` is divisible by every positive
integer. It therefore lies in every finite-index subgroup of the local Jacobian.
Arbitrarily small such subgroups force the class to vanish, and positive genus then
gives `R = S`. -/
theorem eq_of_local_pointSections_conj_mod_commutator (p : ℕ) [Fact p.Prime]
    {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    {L : Type} [Field L] [Algebra k L] (hL : IsCurveFunctionField k L) (hg : 2 ≤ genus k L)
    {R S : Place k L} (hR : R.IsRational) (hS : S.IsRational)
    {u v : GaloisSection k L} (hu : IsPointSection k L R u) (hv : IsPointSection k L S v)
    (h : ∃ c ∈ (pi1Res k L).ker, ∀ g, c * u.toHom g * c⁻¹ * (v.toHom g)⁻¹ ∈
      (⁅(pi1Res k L).ker, (pi1Res k L).ker⁆ : Subgroup (Pi1 k L)).topologicalClosure) :
    R = S := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  obtain ⟨c, hc, h⟩ := h
  let s : GaloisSection k L :=
    { toHom :=
        { toMonoidHom := (MulAut.conj c).toMonoidHom.comp u.toHom.toMonoidHom
          continuous_toFun := (continuous_const.mul u.toHom.continuous).mul continuous_const }
      isSection := by
        intro g σ hσ
        change (σ : Pi1 k L) = c * u.toHom g * c⁻¹ at hσ
        change pi1Res k L (σ : Pi1 k L) = g
        rw [hσ, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hc, u.pi1Res_apply,
          one_mul, inv_one, mul_one] }
  have hs : IsPointSection k L R s := hu.of_conjugate (a := c) fun _ => rfl
  obtain ⟨f, -, hf⟩ := PointKummer.principal_of_sections_mod_commutator hL hR hS hs hv
    (pi1Res k L).ker (fun _ hσ => hσ) h (AV.Local.eq_zero_of_forall_nsmul p)
  refine Place.eq_of_principal_difference hL (by omega) hS (u := f) fun T => ?_
  rw [← hf, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [eq_comm]

/-- A curve over a finite extension of `ℚ_p` with comparison maps to the global groups.
The images of the local Galois group and the geometric fundamental group are `B` and `D`. -/
structure LocalCurve (B : Subgroup (GK K F)) (D : Subgroup (Pi1 K F)) where
  p : ℕ
  [prime : Fact p.Prime]
  k : Type
  [fieldK : Field k]
  [algebraK : Algebra ℚ_[p] k]
  [finiteK : FiniteDimensional ℚ_[p] k]
  L : Type
  [fieldL : Field L]
  [algebraL : Algebra k L]
  curve : IsCurveFunctionField k L
  genus_ge : 2 ≤ genus k L
  γ : GK k L →* GK K F
  range_γ : γ.range = B
  ι : Pi1 k L →ₜ* Pi1 K F
  injective : Function.Injective ι
  map_ker : (pi1Res k L).ker.map ι.toMonoidHom = D
  commutes : ∀ x, pi1Res K F (ι x) = γ (pi1Res k L x)

attribute [local instance] LocalCurve.prime LocalCurve.fieldK LocalCurve.algebraK
  LocalCurve.finiteK LocalCurve.fieldL LocalCurve.algebraL

/-- Geometric representatives of sheets `a⁻¹ H` fixed by `B` via the section `t`. -/
abbrev GaloisSection.FixedSheet (t : GaloisSection K F) (B : Subgroup (GK K F))
    (H : Subgroup (Pi1 K F)) :=
  {a : Pi1 K F // a ∈ (pi1Res K F).ker ∧ ∀ g ∈ B, a * t.toHom g * a⁻¹ ∈ H}

/-- The geometric factor of an element lies in `U` exactly when the element is in the
pointed subgroup. -/
private theorem GaloisSection.mem_pointedSubgroup_iff (s : GaloisSection K F)
    (U : OpenNormalSubgroup (Pi1 K F)) (x : Pi1 K F) :
    x ∈ s.pointedSubgroup U ↔ x * (s.toHom (pi1Res K F x))⁻¹ ∈ U := by
  constructor
  · intro hx
    change x ∈ (pi1Res K F).ker ⊓ U.toSubgroup ⊔ s.toHom.toMonoidHom.range at hx
    obtain ⟨d, hd, _, ⟨g, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
    change d * s.toHom g * (s.toHom (pi1Res K F (d * s.toHom g)))⁻¹ ∈ U
    rw [map_mul, MonoidHom.mem_ker.mp hd.1, s.pi1Res_apply, one_mul, mul_inv_cancel_right]
    exact hd.2
  · intro hx
    have hd : x * (s.toHom (pi1Res K F x))⁻¹ ∈ (pi1Res K F).ker ⊓ U.toSubgroup := by
      refine ⟨?_, hx⟩
      change x * (s.toHom (pi1Res K F x))⁻¹ ∈ (pi1Res K F).ker
      rw [MonoidHom.mem_ker, map_mul, map_inv, s.pi1Res_apply, mul_inv_cancel]
    have h : x * (s.toHom (pi1Res K F x))⁻¹ * s.toHom (pi1Res K F x) ∈ s.pointedSubgroup U :=
      mul_mem (le_sup_left (b := s.toHom.toMonoidHom.range) hd)
        (le_sup_right (a := (pi1Res K F).ker ⊓ U.toSubgroup) ⟨pi1Res K F x, rfl⟩)
    rwa [inv_mul_cancel_right] at h

/-- The pointed subgroup is open by the continuous projection onto the geometric factor. -/
private theorem GaloisSection.isOpen_pointedSubgroup (s : GaloisSection K F)
    (U : OpenNormalSubgroup (Pi1 K F)) : IsOpen (s.pointedSubgroup U : Set (Pi1 K F)) := by
  have hres : Continuous (pi1Res K F) :=
    (QuotientGroup.isQuotientMap_mk (inertiaKernel K F)).continuous_iff.mpr (continuous_res K F)
  have hgeom : Continuous (fun x : Pi1 K F ↦ x * (s.toHom (pi1Res K F x))⁻¹) :=
    continuous_id.mul (s.toHom.continuous.comp hres).inv
  convert U.toOpenSubgroup.isOpen.preimage hgeom using 1
  ext x
  exact s.mem_pointedSubgroup_iff U x

/-- On the decomposition group above a rational place, the class of an automorphism in
`π₁` is determined by its restriction to the constants. -/
private theorem pointSection_eq_of_mem_decomposition {P : Place K F}
    (hP : P.IsRational) {W : ValuationSubring (Ω F)} (hW : LiesOver K F W P)
    {t : GaloisSection K F}
    (ht : ∀ g, ∃ τ ∈ decompositionSubgroup F W, (τ : Pi1 K F) = t.toHom g)
    {σ : Gal(Ω F / F)} (hσ : σ ∈ decompositionSubgroup F W) :
    (σ : Pi1 K F) = t.toHom (res K F σ) := by
  obtain ⟨τ, hτ, he⟩ := ht (res K F σ)
  have hr := t.isSection _ τ he
  rw [← he]
  exact QuotientGroup.eq.mpr (mem_inertiaKernel_of_res_eq_one hP hW
    (mul_mem (inv_mem hσ) hτ) (by rw [map_mul, map_inv, hr, inv_mul_cancel]))

/-- If an automorphism moves one translate of the chosen prolongation to another, moving
the translates back gives the original point section evaluated at its constants action. -/
private theorem pointSection_translate {P : Place K F} (hP : P.IsRational)
    {W : ValuationSubring (Ω F)} (hW : LiesOver K F W P) {t : GaloisSection K F}
    (ht : ∀ g, ∃ τ ∈ decompositionSubgroup F W, (τ : Pi1 K F) = t.toHom g)
    {ρ₁ ρ₂ σ : Gal(Ω F / F)} (hρ₁ : res K F ρ₁ = 1) (hρ₂ : res K F ρ₂ = 1)
    (hσ : σ • (ρ₁ • W) = ρ₂ • W) :
    (ρ₂ : Pi1 K F)⁻¹ * (σ : Pi1 K F) * (ρ₁ : Pi1 K F) = t.toHom (res K F σ) := by
  have hstab : ρ₂⁻¹ * σ * ρ₁ ∈ decompositionSubgroup F W := by
    apply MulAction.mem_stabilizer_iff.mpr
    rw [mul_smul, mul_smul, hσ, inv_smul_smul]
  have hr : res K F (ρ₂⁻¹ * σ * ρ₁) = res K F σ := by
    rw [map_mul, map_mul, map_inv, hρ₂, hρ₁, inv_one, one_mul, mul_one]
  simpa only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hr] using
    pointSection_eq_of_mem_decomposition hP hW ht hstab

/-- A continuous splitting over the local constants lifts through the injective
fundamental group comparison as soon as its image lies in the comparison subgroup. -/
private theorem LocalCurve.exists_section_lift {B : Subgroup (GK K F)}
    {D : Subgroup (Pi1 K F)} (M : LocalCurve B D) (hγ : Function.Injective M.γ)
    (f : GK M.k M.L →ₜ* Pi1 K F) (hf : ∀ g, f g ∈ M.ι.toMonoidHom.range)
    (hr : ∀ g, pi1Res K F (f g) = M.γ g) :
    ∃ u : GaloisSection M.k M.L, ∀ g, M.ι (u.toHom g) = f g := by
  have : CharZero M.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M.p] M.k).injective
  have : CharZero M.L := charZero_of_injective_algebraMap (algebraMap M.k M.L).injective
  have : IsClosed (inertiaKernel K F : Set Gal(Ω F / F)) :=
    Subgroup.isClosed_topologicalClosure _
  let e := MonoidHom.ofInjective (f := M.ι.toMonoidHom) M.injective
  let u := e.symm.toMonoidHom.comp (f.toMonoidHom.codRestrict _ hf)
  have hu (g : GK M.k M.L) : M.ι (u g) = f g :=
    MonoidHom.apply_ofInjective_symm M.injective ⟨f g, hf g⟩
  have huc : Continuous u := by
    apply (M.ι.continuous.isClosedEmbedding M.injective).isInducing.continuous_iff.mpr
    change Continuous (M.ι ∘ u)
    rw [show (M.ι ∘ u) = f from funext hu]
    exact f.continuous
  refine ⟨⟨⟨u, huc⟩, ?_⟩, hu⟩
  intro g σ hσ
  apply hγ
  change M.γ (pi1Res M.k M.L (σ : Pi1 M.k M.L)) = M.γ g
  rw [← M.commutes, hσ]
  exact (congrArg (pi1Res K F) (hu g)).trans (hr g)

/-- If the comparison identifies the local decomposition image with the given splitting,
the lifted splitting is a point section of the rational place. -/
private theorem LocalCurve.exists_pointSection_lift {B : Subgroup (GK K F)}
    {D : Subgroup (Pi1 K F)} (M : LocalCurve B D) (hγ : Function.Injective M.γ)
    (f : GK M.k M.L →ₜ* Pi1 K F) (hf : ∀ g, f g ∈ M.ι.toMonoidHom.range)
    (hr : ∀ g, pi1Res K F (f g) = M.γ g) {R : Place M.k M.L} (hR : R.IsRational)
    {Z : ValuationSubring (Ω M.L)} (hZ : LiesOver M.k M.L Z R)
    (hcomp : ∀ σ ∈ decompositionSubgroup M.L Z, M.ι (σ : Pi1 M.k M.L) = f (res M.k M.L σ)) :
    ∃ u : GaloisSection M.k M.L, IsPointSection M.k M.L R u ∧
      ∀ g, M.ι (u.toHom g) = f g := by
  have : CharZero M.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M.p] M.k).injective
  obtain ⟨u, hu⟩ := M.exists_section_lift hγ f hf hr
  refine ⟨u, ⟨Z, hZ, fun g ↦ ?_⟩, hu⟩
  obtain ⟨σ, hσ, hσres⟩ :=
    exists_mem_decompositionSubgroup_res_eq_of_charZero (K := M.k) (F := M.L) hR hZ g
  exact ⟨σ, hσ, M.injective ((hcomp σ hσ).trans ((congrArg f hσres).trans (hu g).symm))⟩

/-- Inside the chosen local algebraic closure, the local function field is the compositum of
the local constants and the function field of the cover with group `H`. The chosen embedding
also sends the global constants into the local constants. -/
def LocalCurve.IsPointedBaseChange {B : Subgroup (GK K F)} {D : Subgroup (Pi1 K F)}
    (M : LocalCurve B D) (H : Subgroup (Pi1 K F)) (e : Ω F →+* Ω M.L) : Prop :=
  let E := IntermediateField.fixedField (H.comap (QuotientGroup.mk' (inertiaKernel K F)))
  (∃ i : K →+* M.k, (algebraMap M.k (Ω M.L)).comp i = e.comp (algebraMap K (Ω F))) ∧
    (algebraMap M.L (Ω M.L)).fieldRange =
      (algebraMap M.k (Ω M.L)).fieldRange ⊔ E.toSubfield.map e

/-- The embedding for a pointed base change sends algebraic constants to algebraic constants. -/
theorem LocalCurve.IsPointedBaseChange.map_mem_kbar {B : Subgroup (GK K F)}
    {D : Subgroup (Pi1 K F)} {M : LocalCurve B D} {H : Subgroup (Pi1 K F)}
    {e : Ω F →+* Ω M.L} (h : M.IsPointedBaseChange H e) {x : Ω F} (hx : x ∈ Kbar K F) :
    e x ∈ Kbar M.k M.L := by
  obtain ⟨i, hi⟩ := h.1
  exact mem_algebraicClosure_iff.mpr
    ((mem_algebraicClosure_iff.mp hx).ringHom_of_comp_eq i e i.injective hi)

/-- Compatibility of arithmetic fundamental groups and of algebraic-closure automorphisms
implies that restriction of automorphisms on the constants is given by the local Galois map. -/
private theorem LocalCurve.res_restrict_eq {B : Subgroup (GK K F)}
    {D : Subgroup (Pi1 K F)} (M : LocalCurve B D)
    (j : Gal(Ω M.L / M.L) →* Gal(Ω F / F))
    (hj : ∀ σ, (j σ : Pi1 K F) = M.ι (σ : Pi1 M.k M.L)) (σ : Gal(Ω M.L / M.L)) :
    res K F (j σ) = M.γ (res M.k M.L σ) := by
  change pi1Res K F (j σ : Pi1 K F) = M.γ (pi1Res M.k M.L (σ : Pi1 M.k M.L))
  rw [hj, M.commutes]

section ValuationCenters

open IsLocalRing Polynomial

variable {Ω' : Type*} [Field Ω']

/-- Integers prime to the residue characteristic are units. -/
private theorem valuation_intCast_eq_one (V : ValuationSubring Ω') {n : ℤ}
    (hn : ¬ (ringChar (ResidueField V) : ℤ) ∣ n) : V.valuation (n : Ω') = 1 := by
  have h : residue V (n : V) ≠ 0 := by
    rw [map_intCast, Ne, CharP.intCast_eq_zero_iff (ResidueField V) (ringChar _) n]
    exact hn
  rw [Ne, residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, _root_.mem_nonunits_iff, not_not,
    V.valuation_eq_one_iff] at h
  simpa using h

/-- For `x ∈ V` there is `s` with `v_V(s) = 1` such that `s` and `s x` lie in every valuation
subring of `Ω'`. The proof is that of `exists_denominator`, for a primitive integer polynomial
of `x` in place of the normalized minimal polynomial. -/
private theorem exists_denominator_int [CharZero Ω'] [IsAlgClosed Ω'] [Algebra.IsAlgebraic ℚ Ω']
    (V : ValuationSubring Ω') {x : Ω'} (hx : x ∈ V) :
    ∃ s : Ω', V.valuation s = 1 ∧ ∀ W : ValuationSubring Ω', s ∈ W ∧ s * x ∈ W := by
  classical
  set v := V.valuation
  set p := ringChar (ResidueField V)
  have hxv : v x ≤ 1 := (V.valuation_le_one_iff x).mpr hx
  obtain ⟨g₀, hg₀, hg₀x⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ Ω').mpr
    (Algebra.IsAlgebraic.isAlgebraic x)
  set g₁ := g₀.primPart
  have hg₁x : aeval x g₁ = 0 := aeval_primPart_eq_zero hg₀ hg₀x
  have hp : ¬ IsUnit (p : ℤ) := by
    rw [Int.isUnit_iff]
    have : p ≠ 1 := CharP.ringChar_ne_one
    omega
  obtain ⟨j, hj⟩ : ∃ j, ¬ (p : ℤ) ∣ g₁.coeff j := by
    by_contra! h
    exact hp (g₀.isPrimitive_primPart _ ((C_dvd_iff_dvd_coeff _ _).mpr h))
  set g : Ω'[X] := g₁.map (algebraMap ℤ Ω')
  have hgcoeff : ∀ i, g.coeff i = ((g₁.coeff i : ℤ) : Ω') := fun i => by simp [g]
  have hg0 : g ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℤ Ω').injective_int).mpr g₀.primPart_ne_zero
  have hroot : x ∈ g.roots := by
    rw [mem_roots hg0, IsRoot, eval_map_algebraMap]
    exact hg₁x
  set M := g.roots
  set a := g.leadingCoeff
  have hsplit := (IsAlgClosed.splits g).eq_prod_roots
  have hG : ∀ W : ValuationSubring Ω', IsGaussNorm W.valuation g
      (W.valuation a * (M.map fun r => max 1 (W.valuation r)).prod) := fun W => by
    have h := isGaussNorm_C_mul_prod W.valuation a M
    rwa [← hsplit] at h
  have hle : ∀ W : ValuationSubring Ω',
      W.valuation a * (M.map fun r => max 1 (W.valuation r)).prod ≤ 1 := fun W => by
    obtain ⟨i, hi⟩ := (hG W).2
    rw [← hi, hgcoeff, W.valuation_le_one_iff]
    exact intCast_mem W _
  have hgauss : v a * (M.map fun r => max 1 (v r)).prod = 1 := by
    refine le_antisymm (hle V) ?_
    have h := (hG V).1 j
    rwa [hgcoeff, valuation_intCast_eq_one V hj] at h
  have hbound : ∀ W : ValuationSubring Ω', ∀ N R : Multiset Ω', N + R = M →
      W.valuation a * (N.map W.valuation).prod ≤ 1 := by
    intro W N R hNR
    refine le_trans ?_ (hle W)
    rw [← hNR, Multiset.map_add, Multiset.prod_add, ← mul_assoc]
    refine le_trans ?_ (le_mul_of_one_le_right' (Multiset.one_le_prod_of_one_le ?_))
    · exact mul_le_mul' le_rfl (Multiset.prod_map_le_prod_map _ _ fun r _ => le_max_right _ _)
    · intro y hy
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hy
      exact le_max_left _ _
  set T := M.filter fun r => 1 < v r
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem (s := M.filter fun r => ¬ 1 < v r)
    (Multiset.mem_filter.mpr ⟨hroot, not_lt.mpr hxv⟩)
  refine ⟨a * T.prod, ?_, fun W => ⟨?_, ?_⟩⟩
  · have h := hgauss
    rw [← Multiset.filter_add_not (fun r => 1 < v r) M, Multiset.map_add,
      Multiset.prod_add] at h
    have hT : (T.map fun r => max 1 (v r)) = T.map v :=
      Multiset.map_congr rfl fun r hr => max_eq_right (Multiset.mem_filter.mp hr).2.le
    have hT' : ((M.filter fun r => ¬ 1 < v r).map fun r => max 1 (v r)).prod = 1 :=
      Multiset.prod_eq_one fun y hy => by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
        exact max_eq_left (not_lt.mp (Multiset.mem_filter.mp hr).2)
    rw [hT, hT', mul_one] at h
    rw [map_mul, map_multiset_prod]
    exact h
  · rw [← W.valuation_le_one_iff, map_mul, map_multiset_prod]
    exact hbound W T _ (Multiset.filter_add_not _ M)
  · rw [← W.valuation_le_one_iff, map_mul, map_mul, map_multiset_prod, mul_assoc,
      mul_comm _ (W.valuation x), ← Multiset.prod_cons, ← Multiset.map_cons]
    refine hbound W (x ::ₘ T) R ?_
    rw [Multiset.cons_add, ← Multiset.add_cons, ← hR, Multiset.filter_add_not]

/-- Two valuation subrings of `Ω'` with the same center on the ring of elements lying in every
valuation subring coincide. -/
private theorem le_of_forall_valuation_lt_one_iff [CharZero Ω'] [IsAlgClosed Ω']
    [Algebra.IsAlgebraic ℚ Ω'] {V W : ValuationSubring Ω'}
    (hc : ∀ b : Ω', (∀ U : ValuationSubring Ω', b ∈ U) →
      (V.valuation b < 1 ↔ W.valuation b < 1)) : V ≤ W := by
  intro x hx
  obtain ⟨s, hs1, hs⟩ := exists_denominator_int V hx
  have hsW : W.valuation s = 1 := le_antisymm ((W.valuation_le_one_iff _).mpr (hs W).1)
    (not_lt.mp fun h => ((hc s fun U => (hs U).1).mpr h).ne hs1)
  have h := (W.valuation_le_one_iff _).mpr (hs W).2
  rwa [map_mul, hsW, one_mul, W.valuation_le_one_iff] at h

/-- `v(x) < 1` iff `x = 0` or `x⁻¹ ∉ V`. -/
private theorem valuation_lt_one_iff_inv_notMem {L : Type*} [Field L] (V : ValuationSubring L)
    (x : L) :
    V.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ V := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).mpr hx)]
    simp [hx]

private theorem smul_valuation_lt_one_iff {L G : Type*} [Field L] [Group G] [MulSemiringAction G L]
    (g : G) (V : ValuationSubring L) (x : L) :
    (g • V : ValuationSubring L).valuation x < 1 ↔ V.valuation (g⁻¹ • x) < 1 := by
  rw [valuation_lt_one_iff_inv_notMem, valuation_lt_one_iff_inv_notMem,
    mem_pointwise_smul_iff_inv_smul_mem, smul_inv'', smul_eq_zero_iff_eq]

/-- The elements of `L` lying in every valuation subring. -/
private def allIntegers (L : Type*) [Field L] : Subring L where
  carrier := {b | ∀ V : ValuationSubring L, b ∈ V}
  mul_mem' ha hb V := mul_mem (ha V) (hb V)
  one_mem' V := V.one_mem
  add_mem' ha hb V := add_mem (ha V) (hb V)
  zero_mem' V := V.zero_mem
  neg_mem' ha V := neg_mem (ha V)

private theorem smul_mem_allIntegers {L G : Type*} [Field L] [Group G] [MulSemiringAction G L]
    (g : G) {b : L} (hb : b ∈ allIntegers L) : g • b ∈ allIntegers L := fun V => by
  have := hb (g⁻¹ • V)
  rwa [mem_pointwise_smul_iff_inv_smul_mem, inv_inv] at this

instance {L G : Type*} [Field L] [Group G] [MulSemiringAction G L] :
    MulSemiringAction G (allIntegers L) where
  smul g b := ⟨g • (b : L), smul_mem_allIntegers g b.2⟩
  one_smul b := Subtype.ext (one_smul G (b : L))
  mul_smul g h b := Subtype.ext (mul_smul g h (b : L))
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g a b := Subtype.ext (smul_add g (a : L) b)
  smul_one g := Subtype.ext (smul_one g)
  smul_mul g a b := Subtype.ext (smul_mul' g (a : L) b)

private theorem coe_smul_allIntegers {L G : Type*} [Field L] [Group G] [MulSemiringAction G L]
    (g : G) (b : allIntegers L) : ((g • b : allIntegers L) : L) = g • (b : L) :=
  rfl

/-- The center of `V` on `allIntegers L`. -/
private def centerIdeal {L : Type*} [Field L] (V : ValuationSubring L) : Ideal (allIntegers L) :=
  (IsLocalRing.maximalIdeal V).comap
    (Subring.inclusion (show allIntegers L ≤ V.toSubring from fun _ hb => hb V))

instance {L : Type*} [Field L] (V : ValuationSubring L) : (centerIdeal V).IsPrime :=
  Ideal.comap_isPrime _ _

private theorem mem_centerIdeal {L : Type*} [Field L] (V : ValuationSubring L) (b : allIntegers L) :
    b ∈ centerIdeal V ↔ V.valuation (b : L) < 1 :=
  V.valuation_lt_one_iff _

private theorem isIntegral_of_mem_allIntegers {L : Type*} [Field L] {b : L}
    (hb : b ∈ allIntegers L) :
    IsIntegral ℤ b := by
  have : IsIntegrallyClosedIn (integralClosure ℤ L).toSubring L :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure ℤ L) L)
  have h : b ∈ ⨅ V : {V : ValuationSubring L // (integralClosure ℤ L).toSubring ≤ V.toSubring},
      V.1.toSubring := Subring.mem_iInf.mpr fun V => hb V.1
  rw [← Subring.eq_iInf_of_isIntegrallyClosedIn] at h
  exact h

open OAI.NumberTheory.Transcendence.Arith.Local

/-- Prolongations of a rational prime to an algebraic closure of ℚ are conjugate.
Their centers on the algebraic integers lie over the same prime, and the center
determines the valuation ring. -/
private theorem conjugate_of_same_residueChar [CharZero Ω'] [IsAlgClosed Ω']
    [Algebra.IsAlgebraic ℚ Ω'] (V W : ValuationSubring Ω')
    (hp : ringChar (ResidueField V) = ringChar (ResidueField W)) :
    ∃ σ : Gal(Ω' / ℚ), V = σ • W := by
  classical
  have : IsAlgClosure ℚ Ω' := ⟨inferInstance, inferInstance⟩
  let B := allIntegers Ω'
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have hlc (x : Ω') : IsLocallyConstant fun σ : Gal(Ω' / ℚ) ↦ σ x := by
    exact (IsLocallyConstant.iff_eventually_eq _).mpr
      (OAI.NumberTheory.Transcendence.eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x))
  have : ContinuousSMul Gal(Ω' / ℚ) B := ⟨continuous_prod_of_discrete_right.mpr fun b ↦
    (IsLocallyConstant.desc (fun σ : Gal(Ω' / ℚ) ↦ σ • b) Subtype.val
      (hlc (b : Ω')) Subtype.val_injective).continuous⟩
  have : Algebra.IsInvariant ℤ B Gal(Ω' / ℚ) := ⟨fun b hb ↦ by
    have hfix : (b : Ω') ∈ (⊥ : IntermediateField ℚ Ω') :=
      (InfiniteGalois.mem_bot_iff_fixed _).mpr fun σ ↦ congrArg Subtype.val (hb σ)
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hfix
    have hi : IsIntegral ℤ q :=
      (isIntegral_algHom_iff (algebraMap ℚ Ω').toIntAlgHom (algebraMap ℚ Ω').injective).mp
        (hq.symm ▸ isIntegral_of_mem_allIntegers b.2)
    obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
    exact ⟨z, Subtype.ext (by simpa using hq)⟩⟩
  have hunder : (centerIdeal W).under ℤ = (centerIdeal V).under ℤ := by
    have h (U : ValuationSubring Ω') (z : ℤ) :
        z ∈ (centerIdeal U).under ℤ ↔ (ringChar (ResidueField U) : ℤ) ∣ z := by
      rw [Ideal.under_def, Ideal.mem_comap, mem_centerIdeal,
        ← CharP.intCast_eq_zero_iff (ResidueField U) (ringChar _) z, ← map_intCast (residue U),
        residue_eq_zero_iff, valuation_lt_one_iff]
      simp
    ext z
    rw [h, h, hp]
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := Gal(Ω' / ℚ)) (centerIdeal W) (centerIdeal V) hunder
  have hc : ∀ b : Ω', (∀ U : ValuationSubring Ω', b ∈ U) →
      (V.valuation b < 1 ↔ (σ • W).valuation b < 1) := by
    intro b hb
    rw [smul_valuation_lt_one_iff]
    have h := mem_centerIdeal V ⟨b, hb⟩
    rw [hσ, Ideal.mem_pointwise_smul_iff_inv_smul_mem] at h
    exact h.symm.trans (mem_centerIdeal W _)
  exact ⟨σ, le_antisymm (le_of_forall_valuation_lt_one_iff hc)
    (le_of_forall_valuation_lt_one_iff fun b hb ↦ (hc b hb).symm)⟩

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Realize a chosen odd place by an embedding into an algebraic closure of ℚ_p,
as used in the local comparison of draft Lemma 9.3 (`lem:fibre`). -/
private theorem exists_padicEmbedding_comap_integers [NumberField K]
    (V : ValuationSubring (Kbar K F)) (hV : Odd (ringChar (ResidueField V))) :
    ∃ (q : Nat.Primes) (j : Kbar K F →+* Qpbar q.val),
      ringChar (ResidueField V) = q.val ∧ V = (integers (Qpbar q.val)).comap j := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have : CharZero (Kbar K F) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : Algebra.IsAlgebraic ℚ (Kbar K F) := Algebra.IsAlgebraic.trans ℚ K (Kbar K F)
  let q : Nat.Primes := ⟨ringChar (ResidueField V),
    (CharP.char_is_prime_or_zero (ResidueField V) _).resolve_right (by obtain ⟨k, hk⟩ := hV; omega)⟩
  have : Fact q.val.Prime := ⟨q.property⟩
  let j := (IsAlgClosed.lift (R := ℚ) (S := Kbar K F) (M := Qpbar q.val)).toRingHom
  let W := (integers (Qpbar q.val)).comap j
  have hp : ringChar (ResidueField W) = q.val := by
    let f : W →+* integers (Qpbar q.val) :=
      (j.comp W.subtype).codRestrict (integers (Qpbar q.val)) fun x ↦ x.property
    refine ringChar.eq (ResidueField W) q.val (C := ?_)
    rw [CharP.charP_iff_prime_eq_zero q.property, ← map_natCast (residue W),
      residue_eq_zero_iff]
    change ¬ IsUnit (q.val : W)
    intro h
    have hu := h.map f
    rw [map_natCast] at hu
    exact p_mem_maximalIdeal q.val (Qpbar q.val) hu
  obtain ⟨σ, hσ⟩ := conjugate_of_same_residueChar V W hp.symm
  refine ⟨q, j.comp σ.symm.toRingHom, rfl, ?_⟩
  rw [hσ]
  ext x
  rw [mem_pointwise_smul_iff_inv_smul_mem]
  rfl

end ValuationCenters

private theorem fixingSubgroup_fixedField_open_preimage {K F : Type}
    [Field K] [Field F] [Algebra K F] [CharZero F] (H : OpenSubgroup (Pi1 K F)) :
    (IntermediateField.fixedField
      (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)))).fixingSubgroup =
      H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)) :=
  PartI.fixingSubgroup_fixedField_open_preimage H

/-- The extension of the geometric function field is still of transcendence degree one,
and the image of the global field contains an element transcendental over the new
constants. Otherwise the compositum would be algebraic over the local base. -/
private theorem trdeg_one_of_pointed_baseChange {k L : Type} [Field k] [Field L] [Algebra k L]
    (hF : IsCurveFunctionField K F) (hL : IsCurveFunctionField k L)
    (E : IntermediateField F (Ω F)) (e : Ω F →+* Ω L)
    (hbase : (algebraMap L (Ω L)).fieldRange =
      (algebraMap k (Ω L)).fieldRange ⊔ E.toSubfield.map e) :
    Algebra.trdeg (Kbar K F) (Ω F) = 1 ∧ ∃ z, Transcendental (Kbar k L) (e z) :=
  PartI.trdeg_one_of_pointed_baseChange hF hL E e hbase

set_option maxHeartbeats 400000 in
/-- Assemble the comparison of the pointed cover in draft Corollary 9.4 (`cor:full`)
for a chosen extension of the constants whose absolute Galois group maps onto `B`.
Besides the comparison of fundamental groups, record the identification of the
algebraic constants of the local curve with `A`, and the induced map of Galois groups. -/
theorem exists_local_cover_over_constants [NumberField K] (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (H : OpenSubgroup (Pi1 K F))
    (hH : H.toSubgroup.map (pi1Res K F) = ⊤) (B : Subgroup (GK K F))
    (p : ℕ) [Fact p.Prime] (k A : Type) [Field k] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [Field A] [Algebra k A] [IsAlgClosure k A]
    (i : K →+* k) (t : Kbar K F →+* A) (γ : Gal(A / k) →* GK K F)
    (hi : (algebraMap k A).comp i = t.comp (algebraMap K (Kbar K F)))
    (hγi : Function.Injective γ) (hγr : γ.range = B) (hγ : ∀ σ x, t (γ σ x) = σ (t x)) :
    ∃ M : LocalCurve B ((pi1Res K F).ker ⊓ H.toSubgroup),
      Function.Injective M.γ ∧ Continuous M.γ ∧
      M.ι.toMonoidHom.range = H.toSubgroup ⊓ B.comap (pi1Res K F) ∧
      ∃ (e : Ω F →+* Ω M.L) (j : Gal(Ω M.L / M.L) →* Gal(Ω F / F)),
        M.IsPointedBaseChange H.toSubgroup e ∧
        (∀ σ x, e (j σ x) = σ (e x)) ∧
        (∀ σ, (j σ : Pi1 K F) = M.ι (σ : Pi1 M.k M.L)) ∧
        Function.Surjective (pi1Res M.k M.L) ∧
        ∃ (ψ : Kbar K F →+* Kbar M.k M.L) (u : Kbar M.k M.L →+* A)
          (ρ : Gal(A / k) →* GK M.k M.L),
          (∀ x : Kbar K F, e x = (ψ x : Ω M.L)) ∧ (∀ x, u (ψ x) = t x) ∧
          (∀ σ, M.γ (ρ σ) = γ σ) ∧ ∀ σ x, u (ρ σ x) = σ (u x) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
  let E := IntermediateField.fixedField (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)))
  have : FiniteDimensional F E := finiteDimensional_fixedField_open_preimage H
  have hE := curve_of_finite_extension hF E (algebraic_mem_range_pointed_fixedField H hH)
  obtain ⟨L, _, _, hL, hgL, e, w, hw, hbase⟩ :=
    exists_curve_constant_extension E hE (two_le_genus_of_finite hF hE hg) i t hi
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have hi' : (algebraMap k (Ω L)).comp i = e.comp (algebraMap K (Ω F)) := by
    refine RingHom.ext fun x ↦ ?_
    have ht' : t (algebraMap K (Kbar K F) x) = algebraMap k (A) (i x) :=
      DFunLike.congr_fun hi.symm x
    have h := hw (algebraMap K (Kbar K F) x)
    rw [ht', w.commutes] at h
    exact h.symm
  have hsub : E.toSubfield.map e ≤ (algebraMap L (Ω L)).fieldRange := by
    rw [hbase]
    exact le_sup_right
  have he : (algebraMap F (Ω F)).fieldRange.map e ≤ E.toSubfield.map e := by
    intro y hy
    obtain ⟨x, ⟨a, rfl⟩, rfl⟩ := Subfield.mem_map.mp hy
    exact Subfield.mem_map.mpr ⟨_, E.algebraMap_mem a, rfl⟩
  obtain ⟨j, hc, hj⟩ := exists_continuous_restriction e (le_trans he hsub)
  obtain ⟨δ, hδi, hδc, hδr, hδ⟩ :=
    transfer_constants hL _ t γ hγi hγr hγ e w hw j hc hj
  have hker : (inertiaKernel K F).comap j = inertiaKernel k L := by
    refine le_antisymm ?_ (inertiaKernel_le_comap_restriction hF i e hi' j hc hj)
    intro σ hσ
    have hres : res k L σ = 1 := hδi (by
      rw [← hδ, map_one]
      exact inertiaKernel_le_ker_res hσ)
    exact mem_inertiaKernel_of_geometric_restriction hF H hH hL i e hi' hbase
      σ hres (j σ) hσ (hj σ)
  have hconst (x : Kbar K F) : e x ∈ Kbar k L := by
    rw [hw]
    exact (w (t x)).property
  obtain ⟨htr, hz⟩ := trdeg_one_of_pointed_baseChange hF hL E e hbase
  have hgeom := geometric_restriction_surjective H e j hj hbase hconst htr hz
  obtain ⟨ι, hι, hmap, hcomm, hrange, hcomp⟩ := exists_pi1_restriction H δ j hc hδ
    (surjective_res_of_curve hL) (image_geometric_restriction H e j hj hsub) hker hgeom
  rw [hδr] at hrange
  let M : LocalCurve B
      ((pi1Res K F).ker ⊓ H.toSubgroup) :=
    { p := p
      k := k
      L := L
      curve := hL
      genus_ge := hgL
      γ := δ
      range_γ := hδr
      ι := ι
      injective := hι
      map_ker := hmap
      commutes := hcomm }
  have hδγ (τ : GK k L) : δ τ = γ (w.symm.autCongr τ) := by
    obtain ⟨σ, rfl⟩ := surjective_res_of_curve hL τ
    rw [← hδ]
    refine AlgEquiv.ext fun x ↦ t.injective ?_
    rw [hγ]
    apply w.injective
    refine Subtype.ext ?_
    calc
      (w (t (res K F (j σ) x)) : Ω L) = e (j σ (x : Ω F)) := by
        rw [← hw, res_apply_coe]
      _ = σ (e x) := hj _ _
      _ = (w (w.symm.autCongr (res k L σ) (t x)) : Ω L) := by
        rw [hw, AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
          AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply, res_apply_coe]
  refine ⟨M, hδi, hδc, hrange, e, j, ⟨⟨i, hi'⟩, hbase⟩, hj, hcomp, fun g ↦ ?_,
    w.toRingHom.comp t, w.symm.toRingHom, w.autCongr, fun x ↦ hw x,
    fun x ↦ w.symm_apply_apply (t x), fun σ ↦ ?_, fun σ x ↦ ?_⟩
  · obtain ⟨σ, rfl⟩ := surjective_res_of_curve hL g
    exact ⟨(σ : Pi1 k L), rfl⟩
  · show δ (w.autCongr σ) = γ σ
    rw [hδγ, ← AlgEquiv.autCongr_symm, MulEquiv.symm_apply_apply]
  · exact w.symm_apply_apply (σ (w.symm x))


/-- Assemble the comparison of the pointed cover in draft Corollary 9.4 (`cor:full`)
for a chosen extension of the constants whose absolute Galois group maps onto `B`. -/
private theorem exists_local_cover_over [NumberField K] (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (H : OpenSubgroup (Pi1 K F))
    (hH : H.toSubgroup.map (pi1Res K F) = ⊤) (B : Subgroup (GK K F))
    (p : ℕ) [Fact p.Prime] (k A : Type) [Field k] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [Field A] [Algebra k A] [IsAlgClosure k A]
    (i : K →+* k) (t : Kbar K F →+* A) (γ : Gal(A / k) →* GK K F)
    (hi : (algebraMap k A).comp i = t.comp (algebraMap K (Kbar K F)))
    (hγi : Function.Injective γ) (hγr : γ.range = B) (hγ : ∀ σ x, t (γ σ x) = σ (t x)) :
    ∃ M : LocalCurve B ((pi1Res K F).ker ⊓ H.toSubgroup),
      Function.Injective M.γ ∧ Continuous M.γ ∧
      M.ι.toMonoidHom.range = H.toSubgroup ⊓ B.comap (pi1Res K F) ∧
      ∃ (e : Ω F →+* Ω M.L) (j : Gal(Ω M.L / M.L) →* Gal(Ω F / F)),
        M.IsPointedBaseChange H.toSubgroup e ∧
        (∀ σ x, e (j σ x) = σ (e x)) ∧
        ∀ σ, (j σ : Pi1 K F) = M.ι (σ : Pi1 M.k M.L) := by
  obtain ⟨M, h1, h2, h3, e, j, h4, h5, h6, -⟩ :=
    exists_local_cover_over_constants hF hg H hH B p k A i t γ hi hγi hγr hγ
  exact ⟨M, h1, h2, h3, e, j, h4, h5, h6⟩

open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar) in
/-- **Geometric comparison for the pointed cover**, draft Corollary 9.4 (`cor:full`),
second paragraph, and Lemma 9.3 (`lem:fibre`). Realize the open subgroup `H`, which
surjects onto the constants, by a geometrically connected finite étale cover, and base change to
the finite extension of the completion with Galois subgroup `B = D_V ∩ G'`.
Hurwitz gives the genus bound and invariance of the geometric fundamental group identifies
the local arithmetic group with the part of `H` over `B`. Choose the comparison maps by
restricting automorphisms along an embedding of the global algebraic closure into the local
one. -/
theorem exists_local_cover_comparison [NumberField K] (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (H : OpenSubgroup (Pi1 K F))
    (hH : H.toSubgroup.map (pi1Res K F) = ⊤)
    {V : ValuationSubring (Kbar K F)} (hV : Odd (ringChar (IsLocalRing.ResidueField V)))
    (G' : OpenSubgroup (GK K F)) :
    let B := decompositionSubgroup K V ⊓ G'.toSubgroup
    ∃ M : LocalCurve B ((pi1Res K F).ker ⊓ H.toSubgroup),
      Function.Injective M.γ ∧ Continuous M.γ ∧
      M.ι.toMonoidHom.range = H.toSubgroup ⊓ B.comap (pi1Res K F) ∧
      ∃ (e : Ω F →+* Ω M.L) (j : Gal(Ω M.L / M.L) →* Gal(Ω F / F)),
        M.IsPointedBaseChange H.toSubgroup e ∧
        (∀ σ x, e (j σ x) = σ (e x)) ∧
        ∀ σ, (j σ : Pi1 K F) = M.ι (σ : Pi1 M.k M.L) := by
  obtain ⟨q, t, _, ht⟩ := exists_padicEmbedding_comap_integers V hV
  have : Fact q.val.Prime := ⟨q.property⟩
  obtain ⟨k, hk, i, γ, hi, hγi, hγr, hγ⟩ :=
    exists_decomposition_realization G' V q.val t ht
  have : IsAlgClosure k (Qpbar q.val) := ⟨inferInstance, inferInstance⟩
  exact exists_local_cover_over hF hg H hH _ q.val k (Qpbar q.val) i t γ hi hγi hγr hγ

/-- A restriction to the function field descends to a rational place if residue classes on
the geometric compositum are constants and the valuation there is Galois invariant. -/
theorem exists_rational_place_of_invariant_valuation [CharZero K]
    (hF : IsCurveFunctionField K F) (Z : ValuationSubring (Ω F)) (C : Subfield (Ω F))
    (hK : ∀ c : Kbar K F, (c : Ω F) ∈ Z)
    (hKC : (Kbar K F).toSubfield ≤ C)
    (hFC : (algebraMap F (Ω F)).fieldRange ≤ C)
    (hproper : ∃ a : F, algebraMap F (Ω F) a ∉ Z)
    (hinv : ∀ (σ : Gal(Ω F / F)) {x : Ω F}, x ∈ C → (σ x ∈ Z ↔ x ∈ Z)) :
    ∃ R : Place K F, R.IsRational ∧ LiesOver K F Z R := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : WeilCurves.FunctionField.IsFunctionField K F := hF.isFunctionField
  let : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  let Q : WeilCurves.FunctionField.Place K F :=
    ⟨Z.comap (algebraMap F (Ω F)), by
      obtain ⟨a, ha⟩ := hproper
      exact fun he ↦ ha (show a ∈ Z.comap (algebraMap F (Ω F)) from he ▸ trivial),
      fun k ↦ by
        change algebraMap F (Ω F) (algebraMap K F k) ∈ Z
        rw [← IsScalarTower.algebraMap_apply]
        exact hK (algebraMap K (Kbar K F) k)⟩
  let R := Place.ofWC Q
  have hZR : LiesOver K F Z R := fun x ↦ Q.mem_iff_ord_nonneg
  have hlt (σ : Gal(Ω F / F)) {x : Ω F} (hx : x ∈ C) :
      Z.valuation (σ x) < 1 ↔ Z.valuation x < 1 := by
    by_cases h0 : x = 0
    · simp [h0]
    have hv0 : 0 < Z.valuation x := zero_lt_iff.mpr (by simpa using h0)
    have hσv0 : 0 < Z.valuation (σ x) :=
      zero_lt_iff.mpr (by simpa using (map_ne_zero σ).mpr h0)
    have h := hinv σ (inv_mem hx)
    simp only [← Z.valuation_le_one_iff, map_inv₀, inv_le_one₀ hv0, inv_le_one₀ hσv0] at h
    simpa only [not_le] using not_congr h
  let kZ : Kbar K F →+* Z := (Kbar K F).val.toRingHom.codRestrict Z.toSubring hK
  let ι : Q.1 →+* Z := ((algebraMap F (Ω F)).comp Q.1.subtype).codRestrict Z.toSubring
    (fun x ↦ x.2)
  let : IsLocalHom ι := by
    refine ⟨fun x hx ↦ ?_⟩
    obtain ⟨y, hxy⟩ := isUnit_iff_exists_inv.mp hx
    have hxy' : algebraMap F (Ω F) (x : F) * (y : Ω F) = 1 := congrArg Subtype.val hxy
    have hx0 : (x : F) ≠ 0 := by
      intro h
      rw [h, map_zero, zero_mul] at hxy'
      exact zero_ne_one hxy'
    have hyeq : (y : Ω F) = algebraMap F (Ω F) (x : F)⁻¹ := by
      rw [map_inv₀]
      exact eq_inv_of_mul_eq_one_right hxy'
    have hinv : (x : F)⁻¹ ∈ Q.1 := by
      change algebraMap F (Ω F) (x : F)⁻¹ ∈ Z
      rw [← hyeq]
      exact y.2
    exact isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩
  let ρ : Q.ResidueField →+* IsLocalRing.ResidueField Z := IsLocalRing.ResidueField.map ι
  let : Algebra K (IsLocalRing.ResidueField Z) := (ρ.comp (algebraMap K Q.ResidueField)).toAlgebra
  let : Algebra (Kbar K F) (IsLocalRing.ResidueField Z) :=
    ((IsLocalRing.residue Z).comp kZ).toAlgebra
  let : IsScalarTower K (Kbar K F) (IsLocalRing.ResidueField Z) :=
    IsScalarTower.of_algebraMap_eq fun k ↦ by
      change ρ (algebraMap K Q.ResidueField k) =
        IsLocalRing.residue Z (kZ (algebraMap K (Kbar K F) k))
      rw [Q.algebraMap_residueField]
      change IsLocalRing.ResidueField.map ι (IsLocalRing.residue Q.1 (Q.baseHom k)) = _
      rw [IsLocalRing.ResidueField.map_residue]
      rfl
  let φ : Q.ResidueField →ₐ[K] IsLocalRing.ResidueField Z := ⟨ρ, fun _ ↦ rfl⟩
  refine ⟨R, Place.isRational_of_forall_exists_sub_mem ?_, hZR⟩
  intro a ha
  have haZ : algebraMap F (Ω F) a ∈ Z := (hZR a).2 ha
  let aZ : Z := ⟨algebraMap F (Ω F) a, haZ⟩
  have haC : algebraMap F (Ω F) a ∈ C := hFC ⟨a, rfl⟩
  let aQ : Q.1 := ⟨a, haZ⟩
  have halg : IsIntegral K (φ (Q.residue aQ)) :=
    (Algebra.IsIntegral.isIntegral (Q.residue aQ)).map φ
  have hres : φ (Q.residue aQ) = IsLocalRing.residue Z aZ := by
    change IsLocalRing.ResidueField.map ι (IsLocalRing.residue Q.1 aQ) = _
    rw [IsLocalRing.ResidueField.map_residue]
    rfl
  obtain ⟨c, hc⟩ : ∃ c : Kbar K F,
      algebraMap (Kbar K F) (IsLocalRing.ResidueField Z) c = φ (Q.residue aQ) :=
    halg.mem_range_algebraMap_of_minpoly_splits (IsAlgClosed.splits _)
  have hc' : IsLocalRing.residue Z aZ = IsLocalRing.residue Z (kZ c) :=
    hres.symm.trans hc.symm
  have hac : Z.valuation (algebraMap F (Ω F) a - (c : Ω F)) < 1 := by
    apply (Z.valuation_lt_one_iff (aZ - kZ c)).1
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hc'
  have hcfix (σ : Gal(Ω F / F)) : σ (c : Ω F) = c := by
    have hσ := (hlt σ (sub_mem haC (hKC c.2))).2 hac
    rw [map_sub, AlgEquiv.commutes] at hσ
    rw [← res_apply_coe K F σ c] at hσ
    have heq : IsLocalRing.residue Z aZ = IsLocalRing.residue Z (kZ (res K F σ c)) := by
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, Z.valuation_lt_one_iff]
      exact hσ
    exact (res_apply_coe K F σ c).symm.trans
      (congrArg Subtype.val (((IsLocalRing.residue Z).comp kZ).injective (heq.symm.trans hc')))
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp
    ((InfiniteGalois.mem_bot_iff_fixed (c : Ω F)).mpr hcfix)
  have hb_alg : IsAlgebraic K b := by
    apply (isAlgebraic_algebraMap_iff (algebraMap F (Ω F)).injective).mp
    rw [hb]
    exact mem_algebraicClosure_iff.mp c.2
  obtain ⟨k, hk⟩ := hF.algClosed b hb_alg
  refine ⟨k, (valuation_lt_one_iff_of_liesOver hZR _).1 ?_⟩
  rw [map_sub, hk, hb]
  exact hac

/-- **Base change of the geometric point**, draft Lemma 9.3 (`lem:fibre`) and Corollary 9.4
(`cor:full`). Extend the global prolongation to a valuation trivial on the local constants.
The residue field of the global prolongation consists of algebraic constants. Consequently
its restriction to the geometric cover determines the restriction of the new valuation
to the cover after base change. -/
theorem LocalCurve.exists_prolongation_at_geometric_baseChange [NumberField K]
    (hF : IsCurveFunctionField K F) {B : Subgroup (GK K F)} {D : Subgroup (Pi1 K F)}
    (M : LocalCurve B D) (H : OpenSubgroup (Pi1 K F)) (e : Ω F →+* Ω M.L)
    (hbase : M.IsPointedBaseChange H.toSubgroup e) {P : Place K F} (hP : P.IsRational)
    {W : ValuationSubring (Ω F)} (hW : LiesOver K F W P) :
    let E := IntermediateField.fixedField
      (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)))
    let C := (Kbar K F).toSubfield ⊔ E.toSubfield
    let C' := C.map e ⊔ (Kbar M.k M.L).toSubfield
    ∃ Z : ValuationSubring (Ω M.L), Z.comap e = W ∧
      (∀ c : Kbar M.k M.L, (c : Ω M.L) ∈ Z) ∧
      ∀ Z' : ValuationSubring (Ω M.L), (∀ c : Kbar M.k M.L, (c : Ω M.L) ∈ Z') →
        (∀ x ∈ C, e x ∈ Z' ↔ x ∈ W) → ∀ x ∈ C', x ∈ Z' ↔ x ∈ Z := by
  intro E C C'
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  let i : Kbar K F →+* Kbar M.k M.L :=
    (e.comp (algebraMap (Kbar K F) (Ω F))).codRestrict (Kbar M.k M.L)
      fun c => hbase.map_mem_kbar c.2
  have hi : (algebraMap (Kbar M.k M.L) (Ω M.L)).comp i =
      e.comp (algebraMap (Kbar K F) (Ω F)) := RingHom.ext fun _ => rfl
  obtain ⟨htr, z, hz'⟩ := trdeg_one_of_pointed_baseChange hF M.curve E e hbase.2
  have hres : ∀ x ∈ W, ∃ a : Kbar K F,
      W.valuation (x - algebraMap (Kbar K F) (Ω F) a) < 1 := by
    intro x hx
    obtain ⟨c, hc, h⟩ := exists_residue_eq_of_liesOver hP hW ⟨x, hx⟩
    refine ⟨c, (W.valuation_lt_one_iff (⟨x, hx⟩ - ⟨c, hc⟩)).mp ?_⟩
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact h
  obtain ⟨Z, hZe, hZk⟩ := GeometricBaseChange.exists_valuationSubring_comap_eq
    i e hi htr hz' W (coe_mem_of_liesOver hW)
  refine ⟨Z, hZe, hZk, fun Z' hZ' hZ'W x hx => ?_⟩
  refine GeometricBaseChange.mem_iff_mem_of_mem_sup (C := C) (W := W) i hi
    (fun a => (le_sup_left : (Kbar K F).toSubfield ≤ C) a.2) hres hZ' hZk hZ'W
    (fun y _ => by rw [← ValuationSubring.mem_comap, hZe]) ?_
  exact (sup_le le_sup_left (le_sup_of_le_right fun y hy => ⟨⟨y, hy⟩, rfl⟩) :
    C' ≤ C.map e ⊔ (algebraMap (Kbar M.k M.L) (Ω M.L)).fieldRange) hx

/-- **Descent of the geometric lift**, draft Lemma 9.3 (`lem:fibre`) and Corollary 9.4
(`cor:full`), second paragraph. Restrict `W` to the compositum of the function field of
the cover and the algebraic global constants. For each local automorphism `σ`, the lift
`τ` fixes the cover field and agrees with `j σ` on the algebraic constants. Thus they
act alike on this compositum, and `j σ` preserves the restricted valuation. The corresponding
geometric point after base change descends to a rational place of the local cover, with
a prolongation restricting to `W`. -/
theorem exists_rational_place_of_invariant_prolongation [NumberField K]
    (hF : IsCurveFunctionField K F) {B : Subgroup (GK K F)} {D : Subgroup (Pi1 K F)}
    (H : OpenSubgroup (Pi1 K F)) (M : LocalCurve B D)
    (e : Ω F →+* Ω M.L) (j : Gal(Ω M.L / M.L) →* Gal(Ω F / F))
    (he : ∀ σ x, e (j σ x) = σ (e x))
    (hbase : M.IsPointedBaseChange H.toSubgroup e)
    (hjH : ∀ σ, (j σ : Pi1 K F) ∈ H)
    {P : Place K F} (hP : P.IsRational) {W : ValuationSubring (Ω F)} (hW : LiesOver K F W P)
    (hfix : ∀ σ, ∃ τ : Gal(Ω F / F),
      (τ : Pi1 K F) ∈ H ∧ res K F τ = res K F (j σ) ∧ τ • W = W) :
    ∃ (R : Place M.k M.L) (Z : ValuationSubring (Ω M.L)),
      R.IsRational ∧ LiesOver M.k M.L Z R ∧ Z.comap e = W := by
  have : CharZero M.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M.p] M.k).injective
  let E := IntermediateField.fixedField
    (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)))
  let C := (Kbar K F).toSubfield ⊔ E.toSubfield
  let C' := C.map e ⊔ (Kbar M.k M.L).toSubfield
  have hbasePoint := M.exists_prolongation_at_geometric_baseChange hF H e hbase hP hW
  dsimp only at hbasePoint
  obtain ⟨Z, hZe, hZk, hunique⟩ := hbasePoint
  have hFC : (algebraMap M.L (Ω M.L)).fieldRange ≤ C' := by
    rw [hbase.2]
    refine sup_le ?_ ?_
    · refine le_sup_of_le_right ?_
      rintro _ ⟨k, rfl⟩
      exact IntermediateField.algebraMap_mem (Kbar M.k M.L) k
    · apply le_sup_of_le_left
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.mp hx
      exact Subfield.mem_map.mpr ⟨y, (show E.toSubfield ≤ C from le_sup_right) hy, rfl⟩
  have hproper : ∃ a : M.L, algebraMap M.L (Ω M.L) a ∉ Z := by
    obtain ⟨z, hz0, hz⟩ := P.exists_ord_one_ne_zero
    have hzW : algebraMap F (Ω F) z⁻¹ ∉ W := by
      rw [hW, P.ord_inv hz0, hz]
      rintro (h | h)
      · exact inv_ne_zero hz0 h
      · omega
    have hmem : e (algebraMap F (Ω F) z⁻¹) ∈ (algebraMap M.L (Ω M.L)).fieldRange := by
      rw [hbase.2]
      exact le_sup_right (a := (algebraMap M.k (Ω M.L)).fieldRange)
        (Subfield.mem_map.mpr ⟨_, IntermediateField.algebraMap_mem E _, rfl⟩)
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.mp hmem
    refine ⟨x, ?_⟩
    rw [hx, ← ValuationSubring.mem_comap, hZe]
    exact hzW
  have hstable (σ : Gal(Ω M.L / M.L)) {x : Ω M.L} (hx : x ∈ C') :
      σ x ∈ Z ↔ x ∈ Z := by
    obtain ⟨τ, hτH, hτres, hτW⟩ := hfix σ
    have hacts : C ≤ (j σ).toRingHom.eqLocusField τ.toRingHom := by
      refine sup_le ?_ ?_
      · intro y hy
        let c : Kbar K F := ⟨y, hy⟩
        change j σ (c : Ω F) = τ (c : Ω F)
        rw [← res_apply_coe K F (j σ) c, ← res_apply_coe K F τ c, hτres]
      · intro y hy
        change y ∈ E at hy
        dsimp only [E] at hy
        rw [IntermediateField.mem_fixedField_iff] at hy
        have h₁ := hy (j σ) (hjH σ)
        have h₂ := hy τ hτH
        exact h₁.trans h₂.symm
    have hk' (c : Kbar M.k M.L) : (c : Ω M.L) ∈ σ⁻¹ • Z := by
      rw [mem_inv_pointwise_smul_iff, AlgEquiv.smul_def, ← res_apply_coe M.k M.L σ c]
      exact hZk _
    have hrestr (y : Ω F) (hy : y ∈ C) : e y ∈ σ⁻¹ • Z ↔ y ∈ W := by
      rw [mem_inv_pointwise_smul_iff, AlgEquiv.smul_def, ← he σ y,
        ← ValuationSubring.mem_comap, hZe, show j σ y = τ y from hacts hy]
      simpa only [hτW, AlgEquiv.smul_def] using
        (smul_mem_pointwise_smul_iff (g := τ) (x := y) (S := W))
    exact (mem_inv_pointwise_smul_iff (g := σ) (S := Z) (x := x)).symm.trans
      (hunique (σ⁻¹ • Z) hk' hrestr x hx)
  obtain ⟨R, hR, hRZ⟩ := exists_rational_place_of_invariant_valuation M.curve Z C' hZk
    le_sup_right hFC hproper hstable
  exact ⟨R, Z, hR, hRZ, hZe⟩

/-- Conjugate the decomposition lifts by a representative of a fixed sheet to see that
the translated prolongation has the invariance required for descent. -/
private theorem exists_rational_place_of_fixed_sheet [NumberField K]
    (hF : IsCurveFunctionField K F) {B : Subgroup (GK K F)} {D : Subgroup (Pi1 K F)}
    (H : OpenSubgroup (Pi1 K F)) (M : LocalCurve B D)
    (e : Ω F →+* Ω M.L) (j : Gal(Ω M.L / M.L) →* Gal(Ω F / F))
    (he : ∀ σ x, e (j σ x) = σ (e x))
    (hj : ∀ σ, (j σ : Pi1 K F) = M.ι (σ : Pi1 M.k M.L))
    (hbase : M.IsPointedBaseChange H.toSubgroup e)
    (hι : M.ι.toMonoidHom.range ≤ H.toSubgroup)
    {P : Place K F} (hP : P.IsRational) {W : ValuationSubring (Ω F)} (hW : LiesOver K F W P)
    {a : Pi1 K F} (ha : a ∈ (pi1Res K F).ker)
    (hfix : ∀ τ ∈ decompositionSubgroup F W, res K F τ ∈ B →
      a * (τ : Pi1 K F) * a⁻¹ ∈ H) :
    ∃ (ρ : Gal(Ω F / F)) (R : Place M.k M.L) (Z : ValuationSubring (Ω M.L)),
      (ρ : Pi1 K F) = a ∧ R.IsRational ∧ LiesOver M.k M.L Z R ∧ Z.comap e = ρ • W := by
  obtain ⟨ρ, hρ⟩ := QuotientGroup.mk_surjective a
  have hρres : res K F ρ = 1 := by
    change pi1Res K F (ρ : Pi1 K F) = 1
    rwa [hρ]
  have hWρ : LiesOver K F (ρ • W) P := by
    intro x
    rw [mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, AlgEquiv.commutes]
    exact hW x
  have hjH (σ : Gal(Ω M.L / M.L)) : (j σ : Pi1 K F) ∈ H :=
    hι ⟨σ, (hj σ).symm⟩
  have hfixρ (σ : Gal(Ω M.L / M.L)) : ∃ τ : Gal(Ω F / F),
      (τ : Pi1 K F) ∈ H ∧ res K F τ = res K F (j σ) ∧ τ • (ρ • W) = ρ • W := by
    have hσB : res K F (j σ) ∈ B := by
      rw [M.res_restrict_eq j hj]
      exact M.range_γ.le ⟨_, rfl⟩
    obtain ⟨τ, hτ, hτres⟩ := exists_mem_decompositionSubgroup_res_eq hP hW (res K F (j σ))
    refine ⟨ρ * τ * ρ⁻¹, ?_, ?_, ?_⟩
    · rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hρ]
      apply hfix τ hτ
      rwa [hτres]
    · rw [map_mul, map_mul, map_inv, hρres, hτres, one_mul, inv_one, mul_one]
    · rw [mul_smul, mul_smul, inv_smul_smul, MulAction.mem_stabilizer_iff.mp hτ]
  obtain ⟨R, Z, hR, hZ, heZ⟩ :=
    exists_rational_place_of_invariant_prolongation hF H M e j he hbase hjH hP hWρ hfixρ
  exact ⟨ρ, R, Z, hρ, hR, hZ, heZ⟩

set_option maxHeartbeats 400000 in
/-- **Local comparison for the pointed cover** in draft Lemma 9.3 (`lem:fibre`) and
Cor 9.4 (`cor:full`), second paragraph. Base change the cover for `H = s.pointedSubgroup U`
to the finite extension of `K_v` corresponding to `D_V ∩ G'`. The cover is geometrically
connected since `H` surjects onto `G_K`, and Hurwitz gives the genus bound. Invariance of
geometric fundamental groups identifies its arithmetic group with the part of `H` over
`D_V ∩ G'`. The section `s` lifts, and lifting the path for `t` at a fixed sheet gives
the point section of the corresponding rational lift. This needs further decomposition. -/
theorem exists_local_cover [NumberField K] (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    {P : Place K F} (hP : P.IsRational) (s : GaloisSection K F) {t : GaloisSection K F}
    (ht : IsPointSection K F P t) (U : OpenNormalSubgroup (Pi1 K F))
    {V : ValuationSubring (Kbar K F)} (hV : Odd (ringChar (IsLocalRing.ResidueField V)))
    (G' : OpenSubgroup (GK K F)) :
    ∃ M : LocalCurve (decompositionSubgroup K V ⊓ G'.toSubgroup) ((pi1Res K F).ker ⊓ U.toSubgroup),
      (∃ v : GaloisSection M.k M.L, ∀ g, M.ι (v.toHom g) = s.toHom (M.γ g)) ∧
      ∃ R : t.FixedSheet (decompositionSubgroup K V ⊓ G'.toSubgroup) (s.pointedSubgroup U) →
          Place M.k M.L,
        (∀ a b, R a = R b → b.val * a.val⁻¹ ∈ s.pointedSubgroup U) ∧
        ∀ a, (R a).IsRational ∧ ∃ u : GaloisSection M.k M.L, IsPointSection M.k M.L (R a) u ∧
          ∀ g, M.ι (u.toHom g) = a.val * t.toHom (M.γ g) * a.val⁻¹ := by
  classical
  obtain ⟨W, hW, htW⟩ := ht
  let B := decompositionSubgroup K V ⊓ G'.toSubgroup
  let H := s.pointedSubgroup U
  have hsH (g : GK K F) : s.toHom g ∈ H :=
    le_sup_right (a := (pi1Res K F).ker ⊓ U.toSubgroup) ⟨g, rfl⟩
  let Hopen : OpenSubgroup (Pi1 K F) := ⟨H, s.isOpen_pointedSubgroup U⟩
  have hHsurj : Hopen.toSubgroup.map (pi1Res K F) = ⊤ := by
    apply top_unique
    intro g _
    exact ⟨s.toHom g, hsH g, s.pi1Res_apply g⟩
  have hD : (pi1Res K F).ker ⊓ Hopen.toSubgroup = (pi1Res K F).ker ⊓ U.toSubgroup := by
    ext x
    constructor
    · rintro ⟨hx, hxH⟩
      refine ⟨hx, ?_⟩
      have h := (s.mem_pointedSubgroup_iff U x).mp hxH
      rwa [MonoidHom.mem_ker.mp hx, map_one, inv_one, mul_one] at h
    · intro hx
      exact ⟨hx.1, le_sup_left (b := s.toHom.toMonoidHom.range) hx⟩
  have hcomparison := exists_local_cover_comparison hF hg Hopen hHsurj hV G'
  dsimp only at hcomparison
  rw [hD] at hcomparison
  obtain ⟨M, hγ, hγc, hι, e, j, hbase, he, hj⟩ := hcomparison
  let γ : GK M.k M.L →ₜ* GK K F := ⟨M.γ, hγc⟩
  have hγB (g : GK M.k M.L) : M.γ g ∈ B := M.range_γ.le ⟨g, rfl⟩
  refine ⟨M, M.exists_section_lift hγ (s.toHom.comp γ) (fun g ↦ ?_)
    (fun g ↦ s.pi1Res_apply (M.γ g)), ?_⟩
  · rw [hι]
    refine ⟨hsH _, ?_⟩
    change pi1Res K F (s.toHom (M.γ g)) ∈ B
    rw [s.pi1Res_apply]
    exact hγB g
  have hιH : M.ι.toMonoidHom.range ≤ Hopen.toSubgroup := hι.le.trans inf_le_left
  have hplaces (a : t.FixedSheet B H) :=
    exists_rational_place_of_fixed_sheet hF Hopen M e j he hj hbase hιH hP hW a.2.1
      fun τ hτ hτB ↦ by
        rw [pointSection_eq_of_mem_decomposition hP hW htW hτ]
        exact a.2.2 _ hτB
  choose ρ R Z hρ hR hZW hZ using hplaces
  have hρres (a : t.FixedSheet B H) : res K F (ρ a) = 1 := by
    change pi1Res K F (ρ a : Pi1 K F) = 1
    rw [hρ a]
    exact a.2.1
  have hcomap (σ : Gal(Ω M.L / M.L)) (Q : ValuationSubring (Ω M.L)) :
      (σ • Q).comap e = j σ • Q.comap e := by
    ext x
    simp only [ValuationSubring.mem_comap, mem_pointwise_smul_iff_inv_smul_mem,
      AlgEquiv.smul_def, ← he, map_inv]
  have htranslate (a b : t.FixedSheet B H) (σ : Gal(Ω M.L / M.L))
      (hσ : σ • Z a = Z b) :
      b.val⁻¹ * (j σ : Pi1 K F) * a.val = t.toHom (M.γ (res M.k M.L σ)) := by
    have hσW : j σ • (ρ a • W) = ρ b • W := calc
      _ = j σ • (Z a).comap e := congrArg (fun Q ↦ j σ • Q) (hZ a).symm
      _ = (σ • Z a).comap e := (hcomap σ (Z a)).symm
      _ = (Z b).comap e := congrArg (fun Q : ValuationSubring (Ω M.L) ↦ Q.comap e) hσ
      _ = _ := hZ b
    have h := pointSection_translate hP hW htW (hρres a) (hρres b) hσW
    calc
      _ = (ρ b : Pi1 K F)⁻¹ * (j σ : Pi1 K F) * (ρ a : Pi1 K F) :=
        congrArg₂ (fun x y : Pi1 K F ↦ x⁻¹ * (j σ : Pi1 K F) * y) (hρ b).symm (hρ a).symm
      _ = _ := h.trans (congrArg t.toHom (M.res_restrict_eq j hj σ))
  have : CharZero M.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M.p] M.k).injective
  refine ⟨R, ?_, ?_⟩
  · intro a b hab
    have hZW' : LiesOver M.k M.L (Z b) (R a) := by
      rw [hab]
      exact hZW b
    obtain ⟨σ, hσ⟩ := exists_smul_eq_of_liesOver_of_charZero (hZW a) hZW'
    have hs := htranslate a b σ hσ
    have hσH : (j σ : Pi1 K F) ∈ H := hιH ⟨σ, (hj σ).symm⟩
    have haH := a.2.2 _ (hγB (res M.k M.L σ))
    rw [← hs] at haH
    have hd := mul_mem haH (inv_mem hσH)
    have heq : a.val * (b.val⁻¹ * (j σ : Pi1 K F) * a.val) * a.val⁻¹ *
        (j σ : Pi1 K F)⁻¹ = a.val * b.val⁻¹ := by group
    rw [heq] at hd
    simpa only [mul_inv_rev, inv_inv] using inv_mem hd
  · intro a
    let f : GK M.k M.L →ₜ* Pi1 K F :=
      { toMonoidHom := (MulAut.conj a.val).toMonoidHom.comp (t.toHom.comp γ).toMonoidHom
        continuous_toFun :=
          (continuous_const.mul (t.toHom.comp γ).continuous).mul continuous_const }
    have hres (g : GK M.k M.L) : pi1Res K F (f g) = M.γ g := by
      change pi1Res K F (a.val * t.toHom (M.γ g) * a.val⁻¹) = M.γ g
      rw [map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp a.2.1, t.pi1Res_apply,
        one_mul, inv_one, mul_one]
    have hf (g : GK M.k M.L) : f g ∈ M.ι.toMonoidHom.range := by
      rw [hι]
      refine ⟨a.2.2 _ (hγB g), ?_⟩
      change pi1Res K F (f g) ∈ B
      rw [hres]
      exact hγB g
    refine ⟨hR a, M.exists_pointSection_lift hγ f hf hres (hR a) (hZW a) ?_⟩
    intro σ hσ
    have hs := htranslate a a σ (MulAction.mem_stabilizer_iff.mp hσ)
    calc
      _ = (j σ : Pi1 K F) := (hj σ).symm
      _ = a.val * (a.val⁻¹ * (j σ : Pi1 K F) * a.val) * a.val⁻¹ := by group
      _ = _ := congrArg (fun x : Pi1 K F ↦ a.val * x * a.val⁻¹) hs

namespace LocalCurve

variable {B : Subgroup (GK K F)} {D : Subgroup (Pi1 K F)} (M : LocalCurve B D)

/-- The closed derived subgroup of `D` pulls back to the local closed geometric commutator. -/
theorem mem_closure_commutator {x : Pi1 M.k M.L}
    (hx : M.ι x ∈ (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure) :
    x ∈ (⁅(pi1Res M.k M.L).ker, (pi1Res M.k M.L).ker⁆ :
      Subgroup (Pi1 M.k M.L)).topologicalClosure := by
  have : CharZero M.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M.p] M.k).injective
  have : CharZero M.L := charZero_of_injective_algebraMap (algebraMap M.k M.L).injective
  have : IsClosed (inertiaKernel K F : Set Gal(Ω F / F)) := Subgroup.isClosed_topologicalClosure _
  let E := (pi1Res M.k M.L).ker
  have he : (⁅E, E⁆ : Subgroup (Pi1 M.k M.L)).map M.ι.toMonoidHom = ⁅D, D⁆ := by
    rw [Subgroup.map_commutator, M.map_ker]
  rw [← he] at hx
  obtain ⟨y, hy, hyx⟩ := M.ι.continuous.isClosedMap.closure_image_subset
    (⁅E, E⁆ : Subgroup (Pi1 M.k M.L)) hx
  exact M.injective hyx ▸ hy

/-- Apply the local Abel test after lifting the conjugator and pulling back the differences. -/
theorem eq_of_conj_mod_commutator {R S : Place M.k M.L} (hR : R.IsRational) (hS : S.IsRational)
    {u v : GaloisSection M.k M.L} (hu : IsPointSection M.k M.L R u)
    (hv : IsPointSection M.k M.L S v) {d : Pi1 K F} (hd : d ∈ D)
    (h : ∀ g, d * M.ι (u.toHom g) * d⁻¹ * (M.ι (v.toHom g))⁻¹ ∈
      (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure) : R = S := by
  obtain ⟨c, hc, hcd⟩ := show d ∈ (pi1Res M.k M.L).ker.map M.ι.toMonoidHom by
    rw [M.map_ker]
    exact hd
  change M.ι c = d at hcd
  refine eq_of_local_pointSections_conj_mod_commutator M.p M.curve M.genus_ge hR hS hu hv
    ⟨c, hc, fun g => M.mem_closure_commutator ?_⟩
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, hcd]
  exact h g

end LocalCurve

/-! ### Diagonal local marks: the abelian marks and the local section theorem -/

/-- The local marks of draft Cor 9.4 (`cor:full`), before the abelian test of §6
(`sec:solv`). For each local comparison with continuous Galois map and surjective
restriction to constants, a rational place induces the pullback of `f`. -/
def HasLocalMarks (f : GK K F → Pi1 K F) : Prop :=
  ∀ (V : ValuationSubring (Kbar K F))
    (M : LocalCurve (decompositionSubgroup K V) (pi1Res K F).ker),
    Continuous M.γ → Function.Surjective (pi1Res M.k M.L) →
      ∃ (R : Place M.k M.L) (v : GaloisSection M.k M.L),
        R.IsRational ∧ IsPointSection M.k M.L R v ∧
          ∀ g, M.ι (v.toHom g) = f (M.γ g)

/-- **Local section theorem in draft Cor 9.4** (`cor:full`). Lift the restriction of
`s` through the comparison on fundamental groups and apply `OpenAIInputs.pAdicSection`.
The input applies at every finite place, including those above 2. -/
theorem GaloisSection.hasLocalMarks [NumberField K] (oai : OpenAIInputs)
    (s : GaloisSection K F) : HasLocalMarks s.toHom := by
  intro V M hγ hsurj
  have hlift (g : GK M.k M.L) : ∃ z : Pi1 M.k M.L,
      pi1Res M.k M.L z = g ∧ M.ι z = s.toHom (M.γ g) := by
    obtain ⟨y, hy⟩ := hsurj g
    have hd : s.toHom (M.γ g) / M.ι y ∈ (pi1Res K F).ker := by
      rw [MonoidHom.div_mem_ker_iff, s.pi1Res_apply, M.commutes, hy]
    obtain ⟨x, hx, hxy⟩ := M.map_ker.ge hd
    change M.ι x = s.toHom (M.γ g) / M.ι y at hxy
    refine ⟨x * y, ?_, ?_⟩
    · rw [map_mul, MonoidHom.mem_ker.mp hx, one_mul, hy]
    · rw [map_mul, hxy, div_mul_cancel]
  choose f hf hι using hlift
  have hmul (g h : GK M.k M.L) : f (g * h) = f g * f h := by
    apply M.injective
    simp only [map_mul, hι]
  have hcont : Continuous f := by
    have : CharZero M.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M.p] M.k).injective
    have : CharZero M.L := charZero_of_injective_algebraMap (algebraMap M.k M.L).injective
    have : IsClosed (inertiaKernel K F : Set Gal(Ω F / F)) := Subgroup.isClosed_topologicalClosure _
    have he : Topology.IsEmbedding M.ι :=
      (M.ι.continuous.isClosedEmbedding M.injective).isEmbedding
    rw [he.continuous_iff, show M.ι ∘ f = s.toHom ∘ M.γ from funext hι]
    exact s.toHom.continuous.comp hγ
  let v : GaloisSection M.k M.L :=
    { toHom := ⟨MonoidHom.mk' f hmul, hcont⟩
      isSection := by
        intro g σ hσ
        change pi1Res M.k M.L (σ : Pi1 M.k M.L) = g
        rw [hσ]
        exact hf g }
  obtain ⟨R, ⟨hR, hv⟩, -⟩ := (oai.pAdicSection M.p M.k M.L M.curve M.genus_ge).1 v
  exact ⟨R, v, hR, hv, hι⟩

/-- The simultaneous logarithm test of §6 (`eq:mv`) on each geometrically abelian
cover pointed by `f`. The equivalence `e` allows a change of algebraic closure
between the Galois groups used for Kummer theory and for the curve. -/
def PassesPointedLogTests [NumberField K] (f : GK K F → Pi1 K F) : Prop :=
  ∀ (U : OpenSubgroup (Pi1 K F)),
    (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤
      U.toSubgroup →
    ∀ (hU : ∀ g, f g ∈ U) (e : SAV.GK K ≃* GK K F), Continuous e →
      PartI.PassesLogTest (e.symm.toMonoidHom.comp ((pi1Res K F).comp U.toSubgroup.subtype))
        (fun g => (⟨f (e g), hU (e g)⟩ : U))

/-- Draft Prop 9.1 (`prop:pairtest`) for a full section. Restrict its codomain to the
pointed subgroup, pull back the Kummer cocycles and take simultaneous logarithms. -/
theorem GaloisSection.passesPointedLogTests [NumberField K] (s : GaloisSection K F) :
    PassesPointedLogTests s.toHom := by
  intro U _ hU e he
  let u : SAV.GK K →* U :=
    (s.toHom.toMonoidHom.comp e.toMonoidHom).codRestrict U.toSubgroup (fun g => hU (e g))
  have hu : Continuous u := (s.toHom.continuous.comp he).subtype_mk (fun g => hU (e g))
  refine PartI.PassesCoverTest.log (PartI.passesCoverTest_of_section _ u hu ?_)
  intro g
  change e.symm (pi1Res K F (s.toHom (e g))) = g
  rw [s.pi1Res_apply, e.symm_apply_apply]

/-- The arithmetic subgroup of the cover pointed by a geometrically abelian section.
The section descends modulo the geometric subgroup of the cover. The inverse image
of its range is open by the continuous projection onto the geometric factor.
This constructs the pointed subgroups used in draft Criterion 6.1 (`crit:sc`). -/
private theorem exists_open_pointedSubgroup_of_section_mod
    {E G : Type*} [Group E] [Group G] [TopologicalSpace E] [IsTopologicalGroup E]
    [TopologicalSpace G] (π : E →* G) (hπ : Continuous π)
    (f : G → E) (hf : Continuous f) (hres : ∀ g, π (f g) = g)
    (N D : Subgroup E) [D.Normal] (hND : N ≤ D) (hD : D ≤ π.ker)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈ N)
    (hopen : IsOpen ((π.ker.subtype : π.ker → E) ⁻¹' (D : Set E))) :
    ∃ H : OpenSubgroup E, (∀ g, f g ∈ H) ∧ H.toSubgroup ⊓ π.ker = D := by
  let q := QuotientGroup.mk' D
  have hmem (x y : E) : x * y⁻¹ ∈ D ↔ q x = q y := by
    rw [← QuotientGroup.eq_one_iff (N := D)]
    change q (x * y⁻¹) = 1 ↔ q x = q y
    rw [map_mul, map_inv, mul_inv_eq_one]
  let s : G →* E ⧸ D := MonoidHom.mk' (fun g ↦ q (f g)) fun g h ↦
    ((hmem _ _).mp (hND (hab g h))).trans (map_mul q _ _)
  let H := s.range.comap q
  let r := QuotientGroup.lift D π hD
  have hH (x : E) : x ∈ H ↔ x * (f (π x))⁻¹ ∈ D := by
    rw [hmem]
    change (∃ g, s g = q x) ↔ q x = q (f (π x))
    constructor
    · rintro ⟨g, hg⟩
      have he := congrArg r hg
      change π (f g) = π x at he
      rw [hres g] at he
      exact hg.symm.trans (congrArg (fun y ↦ q (f y)) he)
    · intro hx
      exact ⟨π x, hx.symm⟩
  let p : E → π.ker := fun x ↦ ⟨x * (f (π x))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hres (π x), mul_inv_cancel]⟩
  have hp : Continuous p := (continuous_id.mul (hf.comp hπ).inv).subtype_mk _
  have hHopen : IsOpen (H : Set E) := by
    have he : (H : Set E) = p ⁻¹' ((π.ker.subtype : π.ker → E) ⁻¹' (D : Set E)) :=
      Set.ext hH
    rw [he]
    exact hopen.preimage hp
  refine ⟨⟨H, hHopen⟩, fun g ↦ ⟨g, rfl⟩, ?_⟩
  have hf1 : f 1 ∈ D := (QuotientGroup.eq_one_iff (f 1)).mp s.map_one
  ext x
  constructor
  · rintro ⟨hx, hxπ⟩
    have hxD := (hH x).mp hx
    rw [MonoidHom.mem_ker.mp hxπ] at hxD
    have h := mul_mem hxD hf1
    rwa [inv_mul_cancel_right] at h
  · intro hx
    have hxπ := hD hx
    refine ⟨(hH x).mpr ?_, hxπ⟩
    rw [MonoidHom.mem_ker.mp hxπ]
    exact mul_mem hx (inv_mem hf1)

/-- Transport conjugacy of two homomorphisms from the stabilizer of a point to the
stabilizer of its translate. -/
private theorem conj_eq_of_mem_stabilizer_smul
    {G E X : Type*} [Group G] [Group E] [MulAction G X]
    (s t : G →* E) {x : X} {b : E}
    (h : ∀ g ∈ MulAction.stabilizer G x, b * t g * b⁻¹ = s g)
    (γ : G) {g : G} (hg : g ∈ MulAction.stabilizer G (γ • x)) :
    (s γ * b * (t γ)⁻¹) * t g * (s γ * b * (t γ)⁻¹)⁻¹ = s g := by
  have hg' : γ⁻¹ * g * γ ∈ MulAction.stabilizer G x := by
    have hx := MulAction.mem_stabilizer_iff.mp hg
    apply MulAction.mem_stabilizer_iff.mpr
    rw [mul_smul, mul_smul, hx, inv_smul_smul]
  have h' := h _ hg'
  simp only [map_mul, map_inv] at h'
  calc
    _ = s γ * (b * ((t γ)⁻¹ * t g * t γ) * b⁻¹) * (s γ)⁻¹ := by group
    _ = s γ * ((s γ)⁻¹ * s g * s γ) * (s γ)⁻¹ := by rw [h']
    _ = s g := by group

/-- Transport a geometric conjugator to a different prolongation in the geometrically
abelian quotient. Draft Corollary 9.4 (`cor:full`) and Criterion 6.1 (`crit:sc`). -/
private theorem transport_conjugator (f : GK K F → Pi1 K F)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    {t : GaloisSection K F} {V : ValuationSubring (Kbar K F)} {b : Pi1 K F}
    (hb : b ∈ (pi1Res K F).ker)
    (h : ∀ g ∈ decompositionSubgroup K V, b * t.toHom g * b⁻¹ = f g) (γ : GK K F) :
    ∃ a ∈ (pi1Res K F).ker, ∀ g ∈ decompositionSubgroup K (γ • V),
      a * t.toHom g * a⁻¹ * (f g)⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  let Δ := (pi1Res K F).ker
  let N := (⁅Δ, Δ⁆ : Subgroup (Pi1 K F)).topologicalClosure
  have : N.Normal := Subgroup.is_normal_topologicalClosure _
  let q := QuotientGroup.mk' N
  let s : GK K F →* Pi1 K F ⧸ N := MonoidHom.mk' (fun g ↦ q (f g)) fun g h ↦ by
    have hq : q (f (g * h) * (f g * f h)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hab g h)
    simpa only [map_mul, map_inv, mul_inv_eq_one] using hq
  let tq := q.comp t.toHom.toMonoidHom
  have hq (g : GK K F) (hg : g ∈ decompositionSubgroup K V) :
      q b * tq g * (q b)⁻¹ = s g := by
    change q b * q (t.toHom g) * (q b)⁻¹ = q (f g)
    rw [← map_inv, ← map_mul, ← map_mul, h g hg]
  let a := f γ * b * (t.toHom γ)⁻¹
  have ha : a ∈ (pi1Res K F).ker := by
    change f γ * b * (t.toHom γ)⁻¹ ∈ (pi1Res K F).ker
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hb,
      hres γ, t.pi1Res_apply, mul_one, mul_inv_cancel]
  have hqa : q a = s γ * q b * (tq γ)⁻¹ := by
    change q (f γ * b * (t.toHom γ)⁻¹) = q (f γ) * q b * (q (t.toHom γ))⁻¹
    rw [map_mul, map_mul, map_inv]
  refine ⟨a, ha, fun g hg ↦ ?_⟩
  have hgq : q a * tq g * (q a)⁻¹ = s g := by
    rw [hqa]
    exact conj_eq_of_mem_stabilizer_smul s tq (x := V) (b := q b) hq γ hg
  apply (QuotientGroup.eq_one_iff (N := N) _).mp
  change q (a * t.toHom g * a⁻¹ * (f g)⁻¹) = 1
  rw [map_mul, map_mul, map_mul, map_inv, map_inv]
  change q a * tq g * (q a)⁻¹ * (s g)⁻¹ = 1
  rw [hgq, mul_inv_cancel]

/-- For each normal open geometric subgroup in the abelian tower of §6
(`sec:solv`), there is a pointed arithmetic cover on which the logarithm
test (`eq:mv`) requires Kummer representatives only at finite places. -/
def HasFiniteCoverTests [NumberField K] (f : GK K F → Pi1 K F) : Prop :=
  ∀ (D : Subgroup (Pi1 K F)) [D.Normal],
    (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤ D →
    D ≤ (pi1Res K F).ker →
    IsOpen ((pi1Res K F).ker.subtype ⁻¹' (D : Set (Pi1 K F))) →
    ∃ (U : OpenSubgroup (Pi1 K F)) (hU : ∀ g, f g ∈ U),
      U.toSubgroup ⊓ (pi1Res K F).ker = D ∧
        ∀ e : SAV.GK K ≃* GK K F, Continuous e →
          PartI.PassesFiniteLogTest
            (e.symm.toMonoidHom.comp ((pi1Res K F).comp U.toSubgroup.subtype))
            (fun g => (⟨f (e g), hU (e g)⟩ : U))

/-- Point the covers using the section modulo the geometric commutator.
The representative respects the relations at infinity, so we can restrict
the test of Proposition 9.1 (`prop:pairtest`) to finite places. -/
theorem PassesPointedLogTests.finite [NumberField K] {f : GK K F → Pi1 K F}
    (htests : PassesPointedLogTests f) (hcont : Continuous f) (h1 : f 1 = 1)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (hreal : ∀ g, g ^ 2 = 1 → f g ^ 2 = 1) : HasFiniteCoverTests f := by
  intro D _ hND hD hopen
  have hπ : Continuous (pi1Res K F) :=
    (QuotientGroup.isQuotientMap_mk (inertiaKernel K F)).continuous_iff.mpr (continuous_res K F)
  obtain ⟨U, hU, hUD⟩ := exists_open_pointedSubgroup_of_section_mod
    (pi1Res K F) hπ f hcont hres _ D hND hD hab hopen
  have hNU := hND.trans (hUD.ge.trans inf_le_left)
  refine ⟨U, hU, hUD, fun e he ↦ (htests U hNU hU e he).finite ?_ ?_ ?_⟩
  · apply Subtype.ext
    change f (e 1) = 1
    rw [map_one, h1]
  · intro g
    change e.symm (pi1Res K F (f (e g))) = g
    rw [hres, e.symm_apply_apply]
  · intro g hg
    apply Subtype.ext
    change f (e g) ^ 2 = 1
    exact hreal _ (by rw [← map_pow, hg, map_one])

/-- The diagonal conclusion of Criterion 6.1 (`crit:sc`) for one prolongation
above each odd place. The two paths, from the global point and from the local
mark, give point sections of the same local rational place. -/
def HasSameLocalMark (f : GK K F → Pi1 K F) (P : Place K F)
    (V : ValuationSubring (Kbar K F)) : Prop :=
  ∃ (M : LocalCurve (decompositionSubgroup K V) (pi1Res K F).ker)
    (R : Place M.k M.L) (u v : GaloisSection M.k M.L) (t : GaloisSection K F),
    R.IsRational ∧ IsPointSection M.k M.L R u ∧ IsPointSection M.k M.L R v ∧
      IsPointSection K F P t ∧ (∀ g, M.ι (u.toHom g) = t.toHom (M.γ g)) ∧
        ∀ g, M.ι (v.toHom g) = f (M.γ g)

/-- Change the two paths at the common local mark and the global path at
the rational point in draft Corollary 9.4 (`cor:full`). -/
theorem HasSameLocalMark.exists_conj [NumberField K] {f : GK K F → Pi1 K F}
    {P : Place K F} {V : ValuationSubring (Kbar K F)} (h : HasSameLocalMark f P V)
    (hP : P.IsRational) {t : GaloisSection K F} (ht : IsPointSection K F P t) :
    ∃ b ∈ (pi1Res K F).ker, ∀ g ∈ decompositionSubgroup K V,
      b * t.toHom g * b⁻¹ = f g := by
  obtain ⟨M, R, u, v, t', hR, hu, hv, ht', huι, hvι⟩ := h
  have : CharZero M.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M.p] M.k).injective
  obtain ⟨a, ha, he⟩ := hu.exists_conj_of_charZero hR hv
  obtain ⟨c, hc, htc⟩ := ht.exists_conj hP ht'
  have haι : M.ι a ∈ (pi1Res K F).ker := by
    rw [MonoidHom.mem_ker, M.commutes, MonoidHom.mem_ker.mp ha, map_one]
  refine ⟨M.ι a * c, mul_mem haι hc, fun g hg ↦ ?_⟩
  rw [← M.range_γ] at hg
  obtain ⟨x, rfl⟩ := hg
  calc
    _ = M.ι a * (c * t.toHom (M.γ x) * c⁻¹) * (M.ι a)⁻¹ := by group
    _ = f (M.γ x) := by
      rw [htc, ← huι, ← map_inv, ← map_mul, ← map_mul, he, hvι]

/-! ### The abelian tests of Lemma 9.3 on the pointed cover

Let `H = s.pointedSubgroup U` be the group of the pointed cover `Y`, and `D = Δ_X ∩ U` its
geometric group, so that `D / D'` is `T̂ J_Y` for the closed derived subgroup `D'` of `D`.
Over an open subgroup `G'` of `G_K` fixing every sheet `a⁻¹ H` over `x`, the test `y' = y_a` of
draft Lemma 9.3 (`lem:fibre`) for the lift `y_a` of `x` with this sheet is the Abel embedding of
`Y` based at `y_a`. Its class in `H¹(G', D / D')` is the cocycle `g ↦ s(g) (a t(g) a⁻¹)⁻¹`. The
test holds at a place `V` when this class vanishes on `D_V ∩ G'`, that is when, for some
`d ∈ D`, every `s(g) (d a t(g) a⁻¹ d⁻¹)⁻¹` with `g ∈ D_V ∩ G'` lies in `D'`. -/

/-- The test for the sheet of `a` at `V` in draft Lemma 9.3 (`lem:fibre`).
One conjugator must work on the whole local group over the splitting field. -/
def GaloisSection.SheetTest (s t : GaloisSection K F) (U : OpenNormalSubgroup (Pi1 K F))
    (G' : OpenSubgroup (GK K F)) (a : Pi1 K F) (V : ValuationSubring (Kbar K F)) : Prop :=
  let D := (pi1Res K F).ker ⊓ U.toSubgroup
  ∃ d ∈ D, ∀ g ∈ decompositionSubgroup K V, g ∈ G' →
    s.toHom g * (d * (a * t.toHom g * a⁻¹) * d⁻¹)⁻¹ ∈
      (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure

/-- The elements passing the test of draft Lemma 9.3 (`lem:fibre`) individually.
Here the conjugator can depend on the element. -/
def GaloisSection.sheetTestSet (s t : GaloisSection K F) (U : OpenNormalSubgroup (Pi1 K F))
    (a : Pi1 K F) : Set (GK K F) :=
  let D := (pi1Res K F).ker ⊓ U.toSubgroup
  {g | ∃ d ∈ D, s.toHom g * (d * (a * t.toHom g * a⁻¹) * d⁻¹)⁻¹ ∈
    (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure}

/-- A fixed sheet gives conjugacy modulo `U`. Projection to the constants determines
which element of the splitting occurs in the pointed subgroup. -/
theorem GaloisSection.conj_mul_inv_mem_of_mem_pointedSubgroup {s t : GaloisSection K F}
    {U : OpenNormalSubgroup (Pi1 K F)} {a : Pi1 K F} (ha : a ∈ (pi1Res K F).ker)
    {g : GK K F} (hg : a * t.toHom g * a⁻¹ ∈ s.pointedSubgroup U) :
    a * t.toHom g * a⁻¹ * (s.toHom g)⁻¹ ∈ U := by
  unfold pointedSubgroup at hg
  obtain ⟨d, hd, _, ⟨h, rfl⟩, he⟩ := Subgroup.mem_sup_of_normal_left.mp hg
  change d * s.toHom h = a * t.toHom g * a⁻¹ at he
  have hh := congrArg (pi1Res K F) he
  rw [map_mul, MonoidHom.mem_ker.mp hd.1, s.pi1Res_apply, one_mul, map_mul, map_mul,
    map_inv, MonoidHom.mem_ker.mp ha, t.pi1Res_apply, one_mul, inv_one, mul_one] at hh
  rw [← he, hh, mul_inv_cancel_right]
  exact hd.2

section TateComparison

open TauCeti
open scoped TensorProduct nonZeroDivisors

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

open Filter
open scoped Topology
open OAI.NumberTheory.Transcendence (eventually_krull_apply_eq)

/-- The closed commutator subgroup of the geometric group is detected by its
continuous finite abelian quotients. -/
private theorem mem_derived_of_finite_abelian [NumberField K] (D : Subgroup (Pi1 K F))
    (x : D) (hx : ∀ (A : Type) [CommGroup A] [Finite A] (φ : D →* A),
      IsOpen (φ.ker : Set D) → φ x = 1) :
    x.val ∈ (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  exact PartI.mem_closure_commutator_of_finite_abelian D x hx

private theorem map_gal_mul (J : SAV.AbVar K) (σ τ : Gal(Ω F / F)) (p : J.Point (Ω F)) :
    J.map ((σ * τ).toAlgHom.restrictScalars K) p =
      J.map (σ.toAlgHom.restrictScalars K) (J.map (τ.toAlgHom.restrictScalars K) p) :=
  J.map_comp (σ.toAlgHom.restrictScalars K) (τ.toAlgHom.restrictScalars K) p

/-- The differences on a division fibre descend to constant torsion points.
If inertia fixes the division point, a difference depends only on the class in `π₁`.
This is the Kummer construction used for the Abel tests in Lemma 9.3 (`lem:fibre`). -/
theorem exists_divisionCocycle [NumberField K] (J : SAV.AbVar K) (H : Subgroup (Pi1 K F))
    (a : J.Point (Ω F)) (N : ℕ) (hN : 0 < N) (b : J.Point (Ω F)) (hb : N • b = a)
    (hfix : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ H →
      J.map (σ.toAlgHom.restrictScalars K) a = a)
    (hI : ∀ σ ∈ inertiaKernel K F, J.map (σ.toAlgHom.restrictScalars K) b = b) :
    ∃ c : H → J.Point (Kbar K F),
      ∀ (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ H),
        J.map (Kbar K F).val (c ⟨σ, hσ⟩) = J.map (σ.toAlgHom.restrictScalars K) b - b := by
  classical
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have hex (x : H) : ∃ t : J.Point (Kbar K F),
      ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) = x.val →
        J.map (Kbar K F).val t = J.map (σ.toAlgHom.restrictScalars K) b - b := by
    obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective x.val
    have hσH : (σ : Pi1 K F) ∈ H := hσ.symm ▸ x.property
    have ht : N • (J.map (σ.toAlgHom.restrictScalars K) b - b) = 0 := by
      rw [smul_sub, ← map_nsmul, hb, hfix σ hσH, sub_self]
    obtain ⟨t, -, ht⟩ := SAV.PowAPI.desc J hN (Kbar K F).val _ ht
    refine ⟨t, fun τ hτ ↦ ?_⟩
    have hστ : σ⁻¹ * τ ∈ inertiaKernel K F := QuotientGroup.eq.mp (hσ.trans hτ.symm)
    have hmul : σ * (σ⁻¹ * τ) = τ := by group
    have hact : J.map (τ.toAlgHom.restrictScalars K) b =
        J.map (σ.toAlgHom.restrictScalars K) b :=
      calc
        J.map (τ.toAlgHom.restrictScalars K) b =
            J.map ((σ * (σ⁻¹ * τ)).toAlgHom.restrictScalars K) b := by rw [hmul]
        _ = J.map (σ.toAlgHom.restrictScalars K) b := by
          rw [map_gal_mul, hI _ hστ]
    rw [ht, hact]
  choose c hc using hex
  exact ⟨c, fun σ hσ ↦ hc ⟨σ, hσ⟩ σ rfl⟩

/-- The Kummer differences satisfy the crossed relation with the action on the constants
induced by restriction to `K̄`, as used in the Abel tests of Lemma 9.3 (`lem:fibre`). -/
theorem divisionCocycle_crossed (J : SAV.AbVar K) (H : Subgroup (Pi1 K F))
    (b : J.Point (Ω F)) (c : H → J.Point (Kbar K F))
    (hc : ∀ (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ H),
      J.map (Kbar K F).val (c ⟨σ, hσ⟩) = J.map (σ.toAlgHom.restrictScalars K) b - b) :
    ∀ x y, c (x * y) = c x + J.map (pi1Res K F x.val).toAlgHom (c y) := by
  intro x y
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective x.val
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective y.val
  have hσH : (σ : Pi1 K F) ∈ H := hσ.symm ▸ x.property
  have hτH : (τ : Pi1 K F) ∈ H := hτ.symm ▸ y.property
  have hx : (⟨σ, hσH⟩ : H) = x := Subtype.ext hσ
  have hy : (⟨τ, hτH⟩ : H) = y := Subtype.ext hτ
  have hστ : ((σ * τ : Gal(Ω F / F)) : Pi1 K F) ∈ H := H.mul_mem hσH hτH
  have hxy : (⟨(σ * τ : Gal(Ω F / F)), hστ⟩ : H) = x * y :=
    Subtype.ext (congrArg₂ (· * ·) hσ hτ)
  have he : (σ.toAlgHom.restrictScalars K).comp (Kbar K F).val =
      (Kbar K F).val.comp (pi1Res K F x.val).toAlgHom := by
    rw [← hσ]
    exact AlgHom.ext fun t ↦ (res_apply_coe K F σ t).symm
  apply J.map_injective (Kbar K F).val
  rw [← hxy, hc, map_add, ← J.map_comp, ← he, J.map_comp, ← hx, ← hy, hc, hc,
    map_sub, map_gal_mul]
  abel

/-- The finite-level division-point difference descends to a locally constant map
on the subgroup of the pointed cover, as used in draft Lemma 9.3 (`lem:fibre`). -/
private theorem isLocallyConstant_division_diff [NumberField K] (J : SAV.AbVar K)
    (H : Subgroup (Pi1 K F)) (b : J.Point (Ω F)) (c : H → J.Point (Kbar K F))
    (hc : ∀ (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ H),
      J.map (Kbar K F).val (c ⟨σ, hσ⟩) = J.map (σ.toAlgHom.restrictScalars K) b - b) :
    IsLocallyConstant c := by
  have hb := isLocallyConstant_functionFieldOrbit J b
  let q : Gal(Ω F / F) → Pi1 K F := QuotientGroup.mk
  let r := (H : Set (Pi1 K F)).restrictPreimage q
  have hr : Topology.IsQuotientMap r :=
    ((QuotientGroup.isOpenQuotientMap_mk (N := inertiaKernel K F)).restrictPreimage
      (H : Set (Pi1 K F))).isQuotientMap
  have hcr : IsLocallyConstant (c ∘ r) := by
    refine IsLocallyConstant.desc _ (J.map (Kbar K F).val) ?_ (J.map_injective _)
    have he : J.map (Kbar K F).val ∘ (c ∘ r) =
        (fun σ : Gal(Ω F / F) ↦ J.map (σ.toAlgHom.restrictScalars K) b - b) ∘ Subtype.val :=
      funext fun σ ↦ hc σ.val σ.property
    rw [he]
    exact (hb.comp (fun z ↦ z - b)).comp_continuous continuous_subtype_val
  intro s
  apply hr.isOpen_preimage.mp
  rw [← Set.preimage_comp]
  exact hcr s

/-- On the geometric subgroup the division cocycle is additive and equivariant for
conjugation by the section. Draft Lemma 9.3 (`lem:fibre`). -/
private theorem restrict_division (J : SAV.AbVar K)
    (H D : Subgroup (Pi1 K F)) [D.Normal] (hle : D ≤ H) (hD : D ≤ (pi1Res K F).ker)
    (s : GaloisSection K F) (hs : ∀ g, s.toHom g ∈ H) (c : H → J.Point (Kbar K F))
    (hc : ∀ x y, c (x * y) = c x + J.map (pi1Res K F x.val).toAlgHom (c y)) :
    let d := fun x : D ↦ c (Subgroup.inclusion hle x)
    (∀ x y, d (x * y) = d x + d y) ∧
      (∀ g x, d (MulAut.conjNormal (s.toHom g) x) = J.map g.toAlgHom (d x)) := by
  dsimp only
  have hresD (x : D) : pi1Res K F (Subgroup.inclusion hle x).val = 1 :=
    MonoidHom.mem_ker.mp (hD x.2)
  have hmap1 (z : J.Point (Kbar K F)) : J.map (1 : GK K F).toAlgHom z = z := J.map_id z
  constructor
  · intro x y
    rw [map_mul, hc, hresD x, hmap1]
  · intro g x
    let a : H := ⟨s.toHom g, hs g⟩
    let X : H := Subgroup.inclusion hle x
    let Y : H := Subgroup.inclusion hle (MulAut.conjNormal (s.toHom g) x)
    have hax : a * X = Y * a := by
      apply Subtype.ext
      change s.toHom g * x.val = (s.toHom g * x.val * (s.toHom g)⁻¹) * s.toHom g
      rw [inv_mul_cancel_right]
    have ha : pi1Res K F a.val = g := s.pi1Res_apply g
    have hY : pi1Res K F Y.val = 1 := hresD (MulAut.conjNormal (s.toHom g) x)
    have h := congrArg c hax
    rw [hc a X, hc Y a, ha, hY, hmap1, add_comm (c Y) (c a)] at h
    exact (add_left_cancel h).symm

/-- For the Abel tests in Lemma 9.3 (`lem:fibre`), a geometric automorphism that fixes
one division point at each prime-power level fixes the whole division fibre at every
positive level. The differences of division points are constant torsion points. -/
private theorem fixed_all_division [NumberField K] (J : SAV.AbVar K)
    (a : J.Point (Ω F)) (σ : Gal(Ω F / F)) (hσ : res K F σ = 1)
    (hp : ∀ (p : Nat.Primes) (n : ℕ), ∃ y : J.Point (Ω F),
      (p.val ^ n : ℕ) • y = a ∧ J.map (σ.toAlgHom.restrictScalars K) y = y)
    (N : ℕ) (hN : 0 < N) (b : J.Point (Ω F)) (hb : N • b = a) :
    J.map (σ.toAlgHom.restrictScalars K) b = b := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have hconst : (σ.toAlgHom.restrictScalars K).comp (Kbar K F).val = (Kbar K F).val := by
    refine AlgHom.ext fun t ↦ ?_
    change σ t = (t : Ω F)
    rw [← res_apply_coe K F σ t, hσ]
    rfl
  induction N using Nat.recOnPrimeCoprime generalizing b with
  | zero => omega
  | prime_pow p n hp' =>
    obtain ⟨y, hy, hfy⟩ := hp ⟨p, hp'⟩ n
    have ht : (p ^ n : ℕ) • (b - y) = 0 := by
      change (p ^ n : ℕ) • y = a at hy
      rw [smul_sub, hb, hy, sub_self]
    obtain ⟨t, -, ht⟩ := SAV.PowAPI.desc J hN (Kbar K F).val _ ht
    have hdiff : J.map (σ.toAlgHom.restrictScalars K) (b - y) = b - y := by
      rw [← ht, ← J.map_comp, hconst]
    rw [map_sub, hfy, sub_left_inj] at hdiff
    exact hdiff
  | coprime m n hm hn hmn ihm ihn =>
    have hmb : m • (n • b) = a := by rw [← mul_smul, hb]
    have hnb : n • (m • b) = a := by rw [← mul_smul, Nat.mul_comm n m, hb]
    have htm : m • (J.map (σ.toAlgHom.restrictScalars K) b - b) = 0 := by
      rw [smul_sub, ← map_nsmul, ihn (by omega) _ hnb, sub_self]
    have htn : n • (J.map (σ.toAlgHom.restrictScalars K) b - b) = 0 := by
      rw [smul_sub, ← map_nsmul, ihm (by omega) _ hmb, sub_self]
    apply sub_eq_zero.mp
    simpa only [hmn.gcd_eq_one, one_nsmul] using gcd_nsmul_eq_zero.mpr ⟨htm, htn⟩

/-- For Lemma 9.3 (`lem:fibre`), choose a compatible tower of division points
above the generic Abel image. At each level the difference cocycle on the
arithmetic group takes values in the corresponding constant torsion group. -/
private theorem exists_division_tower [NumberField K] (J : SAV.AbVar K)
    (H : Subgroup (Pi1 K F)) (a : J.Point (Ω F))
    (hfix : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ H →
      J.map (σ.toAlgHom.restrictScalars K) a = a) (p : Nat.Primes) :
    ∃ (b : ℕ → J.Point (Ω F)) (c : ℕ → H → J.Point (Kbar K F)),
      (∀ n, (p.val ^ n : ℕ) • b n = a) ∧
      (∀ n (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ H),
        J.map (Kbar K F).val (c n ⟨σ, hσ⟩) =
          J.map (σ.toAlgHom.restrictScalars K) (b n) - b n) ∧
      (∀ n x, (p.val ^ n : ℕ) • c n x = 0) ∧
      (∀ n x, p.val • c (n + 1) x = c n x) := by
  choose r hr using SAV.PowAPI.surj J (Ω F) p.property.pos
  let b : ℕ → J.Point (Ω F) := Nat.rec a (fun _ y => r y)
  have hs (n : ℕ) : p.val • b (n + 1) = b n := hr _
  have hb (n : ℕ) : (p.val ^ n : ℕ) • b n = a := by
    induction n with
    | zero => rw [pow_zero, one_smul]; rfl
    | succ n ih => rw [pow_succ, mul_smul, hs, ih]
  have hI (n : ℕ) (σ : Gal(Ω F / F)) (hσ : σ ∈ inertiaKernel K F) :
      J.map (σ.toAlgHom.restrictScalars K) (b n) = b n := by
    apply PointKummer.fixed_division_of_fixed_inertiaKernel J (pow_pos p.property.pos n)
      (b n) _ σ hσ
    intro τ hτ
    rw [hb]
    apply hfix
    rw [(QuotientGroup.eq_one_iff _).mpr hτ]
    exact H.one_mem
  choose c hc using fun n => exists_divisionCocycle J H a (p.val ^ n)
    (pow_pos p.property.pos n) (b n) (hb n) hfix (hI n)
  refine ⟨b, c, hb, hc, ?_, ?_⟩
  · intro n x
    obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective x.val
    have hm : (σ : Pi1 K F) ∈ H := hσ.symm ▸ x.property
    have hx : (⟨σ, hm⟩ : H) = x := Subtype.ext hσ
    apply J.map_injective (Kbar K F).val
    rw [← hx, map_nsmul, hc, smul_sub, ← map_nsmul, hb, hfix σ hm, sub_self, map_zero]
  · intro n x
    obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective x.val
    have hm : (σ : Pi1 K F) ∈ H := hσ.symm ▸ x.property
    have hx : (⟨σ, hm⟩ : H) = x := Subtype.ext hσ
    apply J.map_injective (Kbar K F).val
    rw [← hx, map_nsmul, hc, hc, smul_sub, ← map_nsmul, hs]

/-- The arithmetic cocycle on a tower restricts to an equivariant homomorphism
on the geometric group. Its kernel fixes the chosen division points at every
level. Draft Lemma 9.3 (`lem:fibre`). -/
private theorem exists_division_tateMap [NumberField K] (J : SAV.AbVar K)
    (H D : Subgroup (Pi1 K F)) [D.Normal] (hle : D ≤ H) (hD : D ≤ (pi1Res K F).ker)
    (s : GaloisSection K F) (hs : ∀ g, s.toHom g ∈ H)
    (a : J.Point (Ω F)) (hfix : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ H →
      J.map (σ.toAlgHom.restrictScalars K) a = a) (p : Nat.Primes) :
    ∃ θ : D → TateModule p.val (J.Point (Kbar K F)),
      (∀ x y, θ (x * y) = θ x + θ y) ∧
      (∀ n, IsLocallyConstant fun x ↦ TateModule.proj n (θ x)) ∧
      (∀ g x, θ (MulAut.conjNormal (s.toHom g) x) =
        TateModule.mapLinearMap (J.map g.toAlgHom) (θ x)) ∧
      (∀ (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ D), θ ⟨σ, hσ⟩ = 0 →
        ∀ n : ℕ, ∃ y : J.Point (Ω F), (p.val ^ n : ℕ) • y = a ∧
          J.map (σ.toAlgHom.restrictScalars K) y = y) := by
  obtain ⟨b, c, hb, hc, ht, hstep⟩ := exists_division_tower J H a hfix p
  let i := Subgroup.inclusion hle
  let θ (x : D) : TateModule p.val (J.Point (Kbar K F)) := TateModule.mk
    (fun n => ⟨c n (i x), AddSubgroup.torsionBy.nsmul_iff.mpr (ht n (i x))⟩)
    fun n => Subtype.ext ((tateModuleTransition_apply p.val _ n _).trans (hstep n (i x)))
  have he (n : ℕ) (x : D) : (TateModule.proj n (θ x)).val = c n (i x) := by
    unfold θ
    rw [TateModule.proj_mk]
  have hres (n : ℕ) := restrict_division J H D hle hD s hs (c n)
    (divisionCocycle_crossed J H (b n) (c n) (hc n))
  refine ⟨θ, ?_, ?_, ?_, ?_⟩
  · intro x y
    refine TateModule.ext fun n => Subtype.ext ?_
    rw [map_add, AddSubgroup.coe_add, he, he, he]
    exact (hres n).1 x y
  · intro n
    have h := isLocallyConstant_division_diff J H (b n) (c n) (hc n)
    refine IsLocallyConstant.desc _ Subtype.val ?_ Subtype.val_injective
    change IsLocallyConstant (fun x : D ↦ (TateModule.proj n (θ x)).val)
    simp_rw [he]
    exact h.comp_continuous (continuous_subtype_val.subtype_mk _)
  · intro g x
    refine TateModule.ext fun n => Subtype.ext ?_
    change (TateModule.proj n (θ _)).val = J.map g.toAlgHom (TateModule.proj n (θ x)).val
    rw [he, he]
    exact (hres n).2 g x
  · intro σ hσ hzero n
    refine ⟨b n, hb n, sub_eq_zero.mp ?_⟩
    rw [← hc n σ (hle hσ)]
    change J.map (Kbar K F).val (c n (i ⟨σ, hσ⟩)) = 0
    rw [← he, hzero, map_zero]
    exact map_zero _

/-- The geometric cover field in draft Lemma 9.3 (`lem:fibre`) and Corollary 9.4 (`cor:full`)
is fixed by the preimage of the geometric part of the pointed cover subgroup. -/
theorem fixingSubgroup_geometric_cover {K F : Type}
    [Field K] [Field F] [Algebra K F] [CharZero K] (H : OpenSubgroup (Pi1 K F)) :
    (IntermediateField.fixedField
      (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F))) ⊔
      IntermediateField.adjoin F (Kbar K F : Set (Ω F))).fixingSubgroup =
      ((pi1Res K F).ker ⊓ H.toSubgroup).comap (QuotientGroup.mk' (inertiaKernel K F)) := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let q := QuotientGroup.mk' (inertiaKernel K F)
  have hE : (IntermediateField.fixedField (H.toSubgroup.comap q)).fixingSubgroup =
      H.toSubgroup.comap q :=
    fixingSubgroup_fixedField_open_preimage H
  have hconst : (IntermediateField.adjoin F (Kbar K F : Set (Ω F))).fixingSubgroup =
      (res K F).ker := by
    ext σ
    rw [IntermediateField.mem_fixingSubgroup_iff, MonoidHom.mem_ker]
    change (∀ x ∈ IntermediateField.adjoin F (Kbar K F : Set (Ω F)), σ • x = x) ↔ _
    rw [IntermediateField.forall_mem_adjoin_smul_eq_self_iff]
    constructor
    · intro h
      exact AlgEquiv.ext fun c => Subtype.ext ((res_apply_coe K F σ c).trans (h c c.2))
    · intro h x hx
      exact (res_apply_coe K F σ ⟨x, hx⟩).symm.trans
        (congrArg Subtype.val (DFunLike.congr_fun h ⟨x, hx⟩))
  rw [IntermediateField.fixingSubgroup_sup, hE, hconst, Subgroup.comap_inf]
  exact inf_comm _ _

open AlgebraicGeometry CategoryTheory in
/-- **Torsion divisor classes on the division cover**, for the Abel maps in §6
(`sec:solv`) and Lemma 9.3 (`lem:fibre`). Use the Albanese map over the function
field pointed at the generic point and translate by the value at a geometric base
point. On the curve over the algebraic closure of the constants, write
`div(c) = n D`. The character associated to the class of `D` vanishes on the
stabilizer of a division point of this Abel value.

Extend the constants of the geometric curve from `K̄` to `Ω`. The generic point
gives the diagonal place `P`, and the geometric base point gives a constant
place `Q`. The Albanese property transfers the division point to the Picard
scheme. After dividing `c` by an `n`th power, Weil reciprocity gives a fixed
`n`th root of `c(P)/c(Q)`. The roots of `c(Q)` lie in `K̄`, and `c(P)` is
`c` in `Ω`. This supplies the character calculation for the abelian tests in
Lemma 9.3 (cf. Milne, *Jacobian Varieties*, Proposition 9.1 and Lemma 9.2). -/
theorem fixes_radical_of_abel_division [NumberField K]
    (E : IntermediateField F (Ω F)) [FiniteDimensional F E] [IsScalarTower K E (Ω F)]
    (hE : IsCurveFunctionField K E) (hg : 2 ≤ genus K E)
    (X : SmoothProjCurve K) (η : SAV.spec K E ⟶ X.toOver) (hflat : Flat η.left)
    (hmono : Mono η.left) (jd : JacobianData K X) (q : SAV.spec K (Kbar K F) ⟶ X.toOver)
    {n : ℕ} (hn : 0 < n) (b : (ofTC jd.J).Point (Ω F))
    (hb : n • b = genericAbelDifference X (ofTC jd.J) (jd.genericAbel η)
      (IsScalarTower.toAlgHom K E (Ω F)) η q) :
    let B := IntermediateField.adjoin (Kbar K F) (E : Set (Ω F))
    ∀ (c : Bˣ) (D : Divisor.degZero (Kbar K F) B),
      (∀ P : Place (Kbar K F) B, P.ord (c : B) = (n : ℤ) * D.val P) →
      ∀ z : Ω F, z ^ n = algebraMap B (Ω F) (c : B) →
      ∀ σ ∈ (E ⊔ IntermediateField.adjoin F (Kbar K F : Set (Ω F))).fixingSubgroup,
        (ofTC jd.J).map (σ.toAlgHom.restrictScalars K) b = b → σ z = z := by
  -- The reciprocity argument works in every genus.
  clear hg
  intro B c D hc z hz σ hσ hσb
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : CharZero (Kbar K F) :=
    charZero_of_injective_algebraMap (algebraMap K (Kbar K F)).injective
  have : CharZero (Ω F) := charZero_of_injective_algebraMap (algebraMap K (Ω F)).injective
  have hs : ∀ b : B, σ b = b := ConstantExtension.fixes_geometric_cover hσ
  let s : Gal(Ω F / Kbar K F) :=
    { σ.toRingEquiv with commutes' := fun a ↦ hs (algebraMap (Kbar K F) B a) }
  obtain ⟨hB, hf, hm⟩ :=
    ConstantExtension.geometricCoverGenericPoint_properties E hE X η hflat hmono
  refine ConstantExtension.fixes_root_of_tensor_division X η
    (ConstantExtension.geometricCoverGenericPoint E X η) hf hm hB B.val
    (X.forgetCentre_geometricCoverGenericPoint E η) (X.liftCentre q) hn s hs ?_ ?_ z hz
  · intro A ψ
    rw [X.forgetCentre_specMap_kbar q]
    exact jd.exists_fixed_abelDifference_division E η q A ψ n b hb σ hσ hσb
  · intro R
    let u := (AlgEquiv.refl : B ≃ₐ[Kbar K F] B)
    obtain ⟨P, rfl⟩ := (Place.tauCetiEquiv u).surjective R
    exact ⟨D.val P, (Place.ord_tauCetiEquiv u P (c : B)).trans (hc P)⟩

/-- **Pullback of a divisible principal divisor by the division cover**, for the
Abel maps in §6 (`sec:solv`) and Lemma 9.3 (`lem:fibre`). Let `M` be the geometric
function field of the cover. Choose an Abel map with a geometric base point and
let `a` denote its generic value. A change of base point translates it by a constant.

If the divisor of `c` on the geometric curve is divisible by `n`, then `c` becomes an
`n`th power in the field of a point above `a` under multiplication by `n`. The
valuation condition says that at each place the value of `c` is the `n`th power of
a value attained in `M`. Apply the Jacobian pullback to the torsion divisor class
`div(c) / n`. See Milne, *Jacobian Varieties*, Proposition 9.1 and Lemma 9.2.
The character calculation is `fixes_radical_of_abel_division`. -/
theorem exists_abel_division_of_divisible_divisor [NumberField K] (hJ : JacobiansExist)
    (hF : IsCurveFunctionField K F) (E : IntermediateField F (Ω F)) [FiniteDimensional F E]
    (hE : IsCurveFunctionField K E) (hg : 2 ≤ genus K E) :
    let M := E ⊔ IntermediateField.adjoin F (Kbar K F : Set (Ω F))
    ∃ (J : SAV.AbVar K) (a : J.Point (Ω F)),
      (∀ σ ∈ E.fixingSubgroup, ∃ t : J.Point (Kbar K F),
        J.map (σ.toAlgHom.restrictScalars K) a = a + J.map (Kbar K F).val t) ∧
      ∀ n : ℕ, 0 < n → ∃ b : J.Point (Ω F), n • b = a ∧
        ∀ c ∈ M, c ≠ 0 →
          (∀ (P : Place K F) (W : ValuationSubring (Ω F)), LiesOver K F W P →
            ∃ y ∈ M, W.valuation c = W.valuation y ^ n) →
          ∃ z : Ω F, z ^ n = c ∧ ∀ σ ∈ M.fixingSubgroup,
            J.map (σ.toAlgHom.restrictScalars K) b = b → σ z = z := by
  let : IsScalarTower K E (Ω F) := IsScalarTower.of_algebraMap_eq fun t ↦ by
    rw [IsScalarTower.algebraMap_apply K F (Ω F), IsScalarTower.algebraMap_apply K F E]
    rfl
  obtain ⟨X, η, hflat, hmono⟩ := hE.exists_smoothProjCurve
  obtain ⟨jd⟩ := hJ K X
  obtain ⟨q⟩ := X.exists_kbar_point (F := F) η
  let J := ofTC jd.J
  let i := IsScalarTower.toAlgHom K E (Ω F)
  let a := genericAbelDifference X J (jd.genericAbel η) i η q
  intro M
  refine ⟨J, a, map_genericAbelDifference_of_fixingSubgroup E X J _ η q
    (jd.abelValue_sub_constant hF (jd.genericAbel η) i), ?_⟩
  intro n hn
  obtain ⟨b, hb⟩ := SAV.PowAPI.surj J (Ω F) hn a
  refine ⟨b, hb, ?_⟩
  intro c hc hc₀ hv
  let B := IntermediateField.adjoin (Kbar K F) (E : Set (Ω F))
  have hB := isCurve_geometric_cover_adjoin E hE
  have hcB : c ∈ B := by
    change c ∈ B.toSubfield
    rw [geometric_cover_adjoin_toSubfield_eq E]
    exact hc
  let u : Bˣ := Units.mk0 ⟨c, hcB⟩ fun h ↦ hc₀ (congrArg Subtype.val h)
  obtain ⟨D, hD⟩ := exists_geometric_divisor_of_ambient_value hF E hn hB u hv
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  refine ⟨z, hz, fixes_radical_of_abel_division E hE hg X η hflat hmono jd q hn b hb
    u D ?_ z hz⟩
  intro P
  have hp := DFunLike.congr_fun hD P
  rwa [Divisor.principalOfCurve_apply, Finsupp.smul_apply, nsmul_eq_mul] at hp

/-- **Geometric Abel test for unramified radicals**, for draft Lemma 9.3
(`lem:fibre`) and the Abel maps in §6 (`sec:solv`). Choose a geometric base point
on the pointed cover, and take the generic value `a` of its Abel map. Changing
the base point translates `a` by a constant. Over the algebraic closure, a radical
`x` of degree `n` unramified on the cover defines an `n`-torsion divisor class
via the divisor of `x ^ n`. The pullback of multiplication by `n` on the Jacobian
trivializes this character, so a geometric automorphism fixing the chosen
division point fixes `x`. See Milne, *Jacobian Varieties*, Proposition 9.1
and Lemma 9.2. The divisibility step is proved below. -/
theorem exists_pointedCover_abelRadicals [NumberField K] (hJ : JacobiansExist)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (s : GaloisSection K F)
    (U : OpenNormalSubgroup (Pi1 K F)) :
    let D := (pi1Res K F).ker ⊓ U.toSubgroup
    ∃ (J : SAV.AbVar K) (a : J.Point (Ω F)),
      (∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ s.pointedSubgroup U →
        ∃ c : J.Point (Kbar K F), J.map (σ.toAlgHom.restrictScalars K) a =
          a + J.map (Kbar K F).val c) ∧
      ∀ n : ℕ, 0 < n → ∃ b : J.Point (Ω F), n • b = a ∧
        ∀ (σ : Gal(Ω F / F)), (σ : Pi1 K F) ∈ D →
          J.map (σ.toAlgHom.restrictScalars K) b = b →
          ∀ x : Ω F, (∀ τ ∈ inertiaKernel K F, τ x = x) →
            (∀ τ : Gal(Ω F / F), (τ : Pi1 K F) ∈ D → τ (x ^ n) = x ^ n) → σ x = x := by
  let H : OpenSubgroup (Pi1 K F) := ⟨s.pointedSubgroup U, s.isOpen_pointedSubgroup U⟩
  have hH : H.toSubgroup.map (pi1Res K F) = ⊤ := by
    refine top_unique fun g _ ↦ ⟨s.toHom g, ?_, s.pi1Res_apply g⟩
    exact le_sup_right (a := (pi1Res K F).ker ⊓ U.toSubgroup) ⟨g, rfl⟩
  have hD : (pi1Res K F).ker ⊓ H.toSubgroup = (pi1Res K F).ker ⊓ U.toSubgroup := by
    ext x
    constructor
    · rintro ⟨hx, hxH⟩
      refine ⟨hx, ?_⟩
      have h := (s.mem_pointedSubgroup_iff U x).mp hxH
      rwa [MonoidHom.mem_ker.mp hx, map_one, inv_one, mul_one] at h
    · intro hx
      exact ⟨hx.1, le_sup_left (b := s.toHom.toMonoidHom.range) hx⟩
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let E := IntermediateField.fixedField (H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)))
  let M := E ⊔ IntermediateField.adjoin F (Kbar K F : Set (Ω F))
  have : FiniteDimensional F E := finiteDimensional_fixedField_open_preimage H
  have hE := curve_of_finite_extension hF E (algebraic_mem_range_pointed_fixedField H hH)
  have he : E.fixingSubgroup = H.toSubgroup.comap (QuotientGroup.mk' (inertiaKernel K F)) :=
    fixingSubgroup_fixedField_open_preimage H
  have hm : M.fixingSubgroup = ((pi1Res K F).ker ⊓ U.toSubgroup).comap
      (QuotientGroup.mk' (inertiaKernel K F)) := by
    rw [← hD]
    exact fixingSubgroup_geometric_cover H
  have hconst (c : Kbar K F) : (c : Ω F) ∈ M :=
    (show IntermediateField.adjoin F (Kbar K F : Set (Ω F)) ≤ M from le_sup_right)
      (IntermediateField.subset_adjoin F _ c.property)
  obtain ⟨J, a, ha, hb⟩ := exists_abel_division_of_divisible_divisor hJ hF E hE
    (two_le_genus_of_finite hF hE hg)
  refine ⟨J, a, fun σ hσ ↦ ha σ (by rw [he]; exact hσ), fun n hn ↦ ?_⟩
  obtain ⟨b, hb, hdiv⟩ := hb n hn
  refine ⟨b, hb, fun σ hσ hsb x hxI hx ↦ ?_⟩
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]
  have hxn : x ^ n ∈ M := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup M, IntermediateField.mem_fixedField_iff, hm]
    exact hx
  have hval (P : Place K F) (W : ValuationSubring (Ω F)) (hW : LiesOver K F W P) :
      ∃ y ∈ M, W.valuation (x ^ n) = W.valuation y ^ n := by
    obtain ⟨y, hy, hv⟩ := exists_same_value_of_unramified_radical hF hW M hconst hxI hn hxn
    exact ⟨y, hy, by rw [map_pow, hv]⟩
  obtain ⟨z, hz, hfix⟩ := hdiv _ hxn (pow_ne_zero _ hx0) hval
  have hσM : σ ∈ M.fixingSubgroup := by rw [hm]; exact hσ
  have hratio : z / x ∈ Kbar K F := by
    apply mem_algebraicClosure_iff.mpr
    exact (IsIntegral.of_pow hn (by
      rw [div_pow, hz, div_self (pow_ne_zero _ hx0)]
      exact isIntegral_one)).isAlgebraic
  have heq := (IntermediateField.mem_fixingSubgroup_iff M σ).mp hσM _
    (hconst ⟨z / x, hratio⟩)
  change σ (z / x) = z / x at heq
  rw [map_div₀, hfix σ hσM hsb, div_eq_div_iff ((map_ne_zero σ).mpr hx0) hx0] at heq
  have hz0 : z ≠ 0 := fun h ↦ (pow_ne_zero n hx0) (by rw [← hz, h, zero_pow hn.ne'])
  exact (mul_left_cancel₀ hz0 heq).symm

/-- **Finite abelian covers of the pointed curve**, draft Lemma 9.3
(`lem:fibre`) and §6 (`sec:solv`). Start with a geometric Abel point. Summing
its orbit produces an arithmetic point up to the same two operations as in
the canonical normalization of §6, multiplication by a positive integer and
translation by a constant. For a finite abelian quotient take the division
level to be its order times that positive integer. Geometric automorphisms
fix the constant translation, and characters detect every nontrivial image. -/
theorem exists_pointedCover_divisionCovers [NumberField K] (hJ : JacobiansExist)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (s : GaloisSection K F)
    (U : OpenNormalSubgroup (Pi1 K F)) :
    let D := (pi1Res K F).ker ⊓ U.toSubgroup
    ∃ (J : SAV.AbVar K) (a : J.Point (Ω F)),
      (∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ s.pointedSubgroup U →
        J.map (σ.toAlgHom.restrictScalars K) a = a) ∧
      ∀ (A : Type) [CommGroup A] [Finite A] (φ : D →* A), IsOpen (φ.ker : Set D) →
        ∃ N : ℕ, 0 < N ∧ ∃ b : J.Point (Ω F), N • b = a ∧
          ∀ (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ D),
            J.map (σ.toAlgHom.restrictScalars K) b = b → φ ⟨σ, hσ⟩ = 1 := by
  let H := s.pointedSubgroup U
  let D := (pi1Res K F).ker ⊓ U.toSubgroup
  have hD : D ≤ (pi1Res K F).ker := inf_le_left
  have hclosed : IsClosed (D : Set (Pi1 K F)) := by
    have : T2Space (GK K F) := krullTopology_t2
    have : T1Space (GK K F) := T2Space.t1Space
    have hr : Continuous (pi1Res K F) :=
      (QuotientGroup.isQuotientMap_mk (inertiaKernel K F)).continuous_iff.mpr (continuous_res K F)
    exact ((isClosed_singleton (x := 1)).preimage hr).inter U.toOpenSubgroup.isClosed
  obtain ⟨J, a, ha, hrad⟩ := exists_pointedCover_abelRadicals hJ hF hg s U
  obtain ⟨m, c, hm, hfix⟩ := exists_invariant_multiple J H a ha
  refine ⟨J, m • a + J.map (Kbar K F).val c, hfix, ?_⟩
  intro A _ _ φ hφ
  let n := Nat.card A
  have hn : 0 < n := Nat.card_pos
  obtain ⟨b, hb, htest⟩ := hrad n hn
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  obtain ⟨d, hd⟩ := SAV.PowAPI.surj J (Kbar K F) (Nat.mul_pos hm hn) c
  change (m * n) • d = c at hd
  refine ⟨m * n, Nat.mul_pos hm hn, b + J.map (Kbar K F).val d, ?_, ?_⟩
  · rw [smul_add, ← map_nsmul, hd, mul_smul, hb]
  intro σ hσ heq
  have hr : res K F σ = 1 := MonoidHom.mem_ker.mp (hD hσ)
  have hc : (σ.toAlgHom.restrictScalars K).comp (Kbar K F).val = (Kbar K F).val := by
    refine AlgHom.ext fun t ↦ ?_
    change σ t = (t : Ω F)
    rw [← res_apply_coe K F σ t, hr]
    rfl
  rw [map_add, ← J.map_comp _ _ d, hc, add_left_inj] at heq
  exact eq_one_of_fixes_unramified_radicals D (fun _ h ↦ hD h) hclosed φ hφ σ hσ
    (htest σ hσ heq)

/-- The integral Abel comparison for draft Lemma 9.3 (`lem:fibre`). For the geometrically
connected pointed cover, the Abel map induces equivariant maps to the Tate modules of its
Jacobian. At every finite torsion level these maps are locally constant. The maps detect the
closed derived subgroup. -/
theorem exists_pointedCover_integralTateComparison [NumberField K] (hJ : JacobiansExist)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (s : GaloisSection K F)
    (U : OpenNormalSubgroup (Pi1 K F)) :
    let D := (pi1Res K F).ker ⊓ U.toSubgroup
    ∃ (J : SAV.AbVar K)
      (θ : ∀ p : Nat.Primes, D → TateModule p.val (J.Point (Kbar K F))),
      (∀ p x y, θ p (x * y) = θ p x + θ p y) ∧
      (∀ p n, IsLocallyConstant fun x ↦ TateModule.proj n (θ p x)) ∧
      (∀ p g x, θ p (MulAut.conjNormal (s.toHom g) x) =
        TateModule.mapLinearMap (J.map g.toAlgHom) (θ p x)) ∧
      (∀ x : D, (∀ p, θ p x = 0) →
        (x : Pi1 K F) ∈ (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure) := by
  let H := s.pointedSubgroup U
  let D := (pi1Res K F).ker ⊓ U.toSubgroup
  have hle : D ≤ H := le_sup_left
  have hD : D ≤ (pi1Res K F).ker := inf_le_left
  have hs (g : GK K F) : s.toHom g ∈ H :=
    le_sup_right (a := D) (b := s.toHom.toMonoidHom.range) ⟨g, rfl⟩
  obtain ⟨J, a, hfix, hcov⟩ := exists_pointedCover_divisionCovers hJ hF hg s U
  choose θ hmul hloc heq hker using exists_division_tateMap J H D hle hD s hs a hfix
  refine ⟨J, θ, hmul, hloc, heq, fun x hx ↦ mem_derived_of_finite_abelian D x ?_⟩
  intro A _ _ φ hφ
  obtain ⟨N, hN, b, hb, hstab⟩ := hcov A φ hφ
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective x.val
  have hm : (σ : Pi1 K F) ∈ D := hσ.symm ▸ x.property
  have hxσ : (⟨σ, hm⟩ : D) = x := Subtype.ext hσ
  have hr : res K F σ = 1 := MonoidHom.mem_ker.mp (hD hm)
  rw [← hxσ]
  apply hstab σ hm
  refine fixed_all_division J a σ hr (fun p ↦ hker p σ hm ?_) N hN b hb
  rw [hxσ, hx]

/-- An orbit map on geometric points is locally constant, as used for the Tate representations
in draft Lemma 9.3 (`lem:fibre`). On an affine chart, the images of finitely many generators
determine the point. -/
private theorem isLocallyConstant_galoisPoint (J : SAV.AbVar K) (x : J.Point (Kbar K F)) :
    IsLocallyConstant fun g : GK K F ↦ J.map g.toAlgHom x := by
  obtain ⟨C, f, rfl⟩ := AV.exists_chart x
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := K) (A := C.R)
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g ↦ ?_
  have h : ∀ᶠ h : GK K F in 𝓝 g, ∀ a ∈ S, h (f a) = g (f a) :=
    (Filter.eventually_all_finset S).mpr fun a _ ↦
      eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (f a)) g
  filter_upwards [h] with g' hg'
  rw [AV.Chart.map_point, AV.Chart.map_point]
  exact congrArg C.point (AlgHom.ext_of_adjoin_eq_top hS fun a ha ↦ hg' a ha)

/-- Coordinate and continuity comparison for the Tate representations of draft Lemma 9.3
(`lem:fibre`). The integral basis gives continuous coordinates because its inverse is a
finite linear combination map from a compact space to a Hausdorff space. -/
private theorem exists_tateCoordinates [NumberField K] (J : SAV.AbVar K) (p : Nat.Primes) :
    ∃ (d : ℕ) (ρ : GK K F →*
        (PartI.AdicSpace p d →L[ℚ_[p.val]] PartI.AdicSpace p d))
      (e : PartI.AdicSpace p d ≃ₗ[ℚ_[p.val]] LogBound.FixedField.V J (Kbar K F) p.val),
      Continuous ρ ∧
      (∀ g x, e (ρ g x) =
        LogBound.FixedField.linear J (Kbar K F) p.val (J.map g.toAlgHom) (e x)) ∧
      Continuous (fun t ↦ e.symm (1 ⊗ₜ[ℤ_[p.val]] t)) ∧
      Function.Injective (fun t ↦ e.symm (1 ⊗ₜ[ℤ_[p.val]] t)) := by
  classical
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  let M := TateModule p.val (J.Point (Kbar K F))
  obtain ⟨r, hr⟩ := AV.tate_card J (Kbar K F) p.val
  obtain ⟨c⟩ : Nonempty (M ≃ₗ[ℤ_[p.val]] (Fin r → ℤ_[p.val])) :=
    TateModule.nonempty_linearEquiv_of_natCard hr
  let b := (Pi.basisFun ℤ_[p.val] (Fin r)).map c.symm
  let B := b.baseChange ℚ_[p.val]
  let e := B.equivFun.symm
  let i (x : M) := e.symm (1 ⊗ₜ[ℤ_[p.val]] x)
  have hc : Continuous b.equivFun.symm := by
    change Continuous fun x : Fin r → ℤ_[p.val] ↦ b.equivFun.symm x
    simp only [Module.Basis.equivFun_symm_apply]
    exact continuous_finsetSum _ fun j _ ↦ (continuous_apply j).smul continuous_const
  have hb : Continuous b.equivFun :=
    Continuous.continuous_symm_of_equiv_compact_to_t2
      (f := b.equivFun.symm.toEquiv) hc
  have hi (x : M) (j : Fin r) : i x j = (b.equivFun x j : ℚ_[p.val]) := by
    simp [i, e, B, Algebra.smul_def, PadicInt.algebraMap_apply]
  have hci : Continuous i := by
    refine continuous_pi fun j ↦ ?_
    have hcoe : Continuous (fun z : ℤ_[p.val] ↦ (z : ℚ_[p.val])) := continuous_subtype_val
    simp only [hi]
    exact hcoe.comp ((continuous_apply j).comp hb)
  have hii : Function.Injective i := by
    intro x y he
    apply b.equivFun.injective
    ext j
    exact Subtype.val_injective (by simpa only [hi] using congrFun he j)
  let a : AddMonoid.End (J.Point (Kbar K F)) →* Module.End ℤ_[p.val] M :=
    { toFun := TateModule.mapLinearMap
      map_one' := by ext x n; rfl
      map_mul' := by intro f g; ext x n; rfl }
  let α := a.comp (LogBound.Kummer.absolute (K := Kbar K F) J)
  let ρ₀ := e.symm.conjRingEquiv.toMonoidHom.comp
    ((Module.End.baseChangeHom ℤ_[p.val] ℚ_[p.val] M).toMonoidHom.comp α)
  let ρ := (Module.End.toContinuousLinearMap (𝕜 := ℚ_[p.val])
    (PartI.AdicSpace p r)).toMonoidHom.comp ρ₀
  have hρ (g : GK K F) (v : PartI.AdicSpace p r) :
      ρ g v = e.symm (LogBound.FixedField.linear J (Kbar K F) p.val (J.map g.toAlgHom) (e v)) :=
    rfl
  have hρi (g : GK K F) (x : M) : ρ g (i x) = i (α g x) := by
    rw [hρ]
    change e.symm ((α g).baseChange ℚ_[p.val] (e (e.symm (1 ⊗ₜ[ℤ_[p.val]] x)))) = _
    rw [e.apply_symm_apply, LinearMap.baseChange_tmul]
  have hact (x : M) : Continuous fun g ↦ α g x := by
    refine TateModule.continuous_iff.mpr fun n ↦ ?_
    exact IsLocallyConstant.desc _ Subtype.val
      (isLocallyConstant_galoisPoint J (TateModule.proj n x).val) Subtype.val_injective
  have hρc : Continuous ρ := by
    refine continuous_clm_apply.mpr fun v ↦ ?_
    have hv : v = ∑ j, v j • i (b j) := by
      apply e.injective
      simp only [map_sum, map_smul, i, e.apply_symm_apply, e, Module.Basis.equivFun_symm_apply,
        B, Module.Basis.baseChange_apply]
    have h : (fun g ↦ ρ g v) = fun g ↦ ∑ j, v j • i (α g (b j)) := funext fun g ↦ by
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, hρi]
    rw [h]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    have hj : Continuous (fun g : GK K F ↦ i (α g (b j))) := hci.comp (hact (b j))
    exact (continuous_const (y := v j)).smul hj
  exact ⟨r, ρ, e, hρc, fun g v ↦ by rw [hρ, e.apply_symm_apply], hci, hii⟩

open scoped commutatorElement in
/-- A continuous additive comparison kills the closed derived subgroup in draft
Lemma 9.3 (`lem:fibre`). -/
private theorem comparison_eq_zero_of_mem_closure_commutator {B W : Type*}
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [AddCommGroup W]
    [TopologicalSpace W] [T1Space W] {D : Subgroup B} (hD : IsClosed (D : Set B))
    (τ : D → W) (hmul : ∀ x y, τ (x * y) = τ x + τ y) (hτ : Continuous τ) (x : D)
    (hx : (x : B) ∈ (⁅D, D⁆ : Subgroup B).topologicalClosure) : τ x = 0 := by
  let φ : D →* Multiplicative W := MonoidHom.mk' (fun y ↦ Multiplicative.ofAdd (τ y)) hmul
  let S := φ.ker.map D.subtype
  have hS : IsClosed (S : Set B) :=
    hD.isClosedEmbedding_subtypeVal.isClosedMap _
      ((isClosed_singleton (x := (0 : W))).preimage hτ)
  have hle : ⁅D, D⁆ ≤ S := Subgroup.commutator_le.mpr fun g hg h hh ↦
    ⟨⁅(⟨g, hg⟩ : D), (⟨h, hh⟩ : D)⁆, by
      change φ _ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact mul_comm _ _, rfl⟩
  obtain ⟨y, hy, he⟩ := Subgroup.topologicalClosure_minimal _ hle hS hx
  exact (Subtype.ext he : y = x) ▸ hy

/-- The Abel comparison for the pointed cover in draft Lemma 9.3 (`lem:fibre`).
The geometrically connected cover with group `D s(G_K)` has a Jacobian whose rational Tate
representations admit coordinates. The Abel map gives the equivariant additive maps out of
`D` with common kernel its closed derived subgroup. -/
theorem exists_pointedCover_tateCoordinates [NumberField K] (hJ : JacobiansExist)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (s : GaloisSection K F)
    (U : OpenNormalSubgroup (Pi1 K F)) :
    let D := (pi1Res K F).ker ⊓ U.toSubgroup
    ∃ (J : SAV.AbVar K) (dim : Nat.Primes → ℕ)
      (ρ : ∀ p : Nat.Primes, GK K F →*
        (PartI.AdicSpace p (dim p) →L[ℚ_[p.val]] PartI.AdicSpace p (dim p)))
      (e : ∀ p : Nat.Primes, PartI.AdicSpace p (dim p) ≃ₗ[ℚ_[p.val]]
        LogBound.FixedField.V J (Kbar K F) p.val)
      (τ : ∀ p : Nat.Primes, D → PartI.AdicSpace p (dim p)),
      (∀ p, Continuous (ρ p)) ∧
      (∀ p g x, e p (ρ p g x) =
        LogBound.FixedField.linear J (Kbar K F) p.val (J.map g.toAlgHom) (e p x)) ∧
      (∀ p x y, τ p (x * y) = τ p x + τ p y) ∧ (∀ p, Continuous (τ p)) ∧
      (∀ p g x, τ p (MulAut.conjNormal (s.toHom g) x) = ρ p g (τ p x)) ∧
      (∀ x : D, (x : Pi1 K F) ∈ (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure ↔
        ∀ p, τ p x = 0) := by
  intro D
  obtain ⟨J, θ, hmul, hloc, heθ, hker⟩ := exists_pointedCover_integralTateComparison hJ hF hg s U
  choose dim ρ e hρ he hci hii using fun p : Nat.Primes ↦
    exists_tateCoordinates (F := F) J p
  let τ (p : Nat.Primes) (x : D) := (e p).symm (1 ⊗ₜ[ℤ_[p.val]] θ p x)
  have hτ (p : Nat.Primes) : Continuous (τ p) :=
    (hci p).comp (TateModule.continuous_iff.mpr (hloc p))
  have hτmul (p : Nat.Primes) (x y : D) : τ p (x * y) = τ p x + τ p y := by
    simp [τ, hmul, TensorProduct.tmul_add]
  have : T2Space (GK K F) := krullTopology_t2
  have : T1Space (GK K F) := T2Space.t1Space
  have hres : Continuous (pi1Res K F) :=
    (QuotientGroup.isQuotientMap_mk (inertiaKernel K F)).continuous_iff.mpr (continuous_res K F)
  have hD : IsClosed (D : Set (Pi1 K F)) :=
    ((isClosed_singleton (x := 1)).preimage hres).inter U.toOpenSubgroup.isClosed
  refine ⟨J, dim, ρ, e, τ, hρ, he, hτmul, hτ, ?_, ?_⟩
  · intro p g x
    apply (e p).injective
    rw [he]
    change (e p) ((e p).symm (1 ⊗ₜ[ℤ_[p.val]]
      θ p (MulAut.conjNormal (s.toHom g) x))) =
      (TateModule.mapLinearMap (J.map g.toAlgHom)).baseChange ℚ_[p.val]
        ((e p) ((e p).symm (1 ⊗ₜ[ℤ_[p.val]] θ p x)))
    rw [(e p).apply_symm_apply, (e p).apply_symm_apply, LinearMap.baseChange_tmul, heθ]
  · intro x
    constructor
    · exact fun hx p ↦ comparison_eq_zero_of_mem_closure_commutator hD (τ p)
        (hτmul p) (hτ p) x hx
    · intro hx
      apply hker x
      intro p
      apply hii p
      simpa only [τ, TensorProduct.tmul_zero, map_zero] using hx p

/-- Geometric points fixed by a subgroup of the arithmetic Galois group. Used for the local
Tate comparison in draft Lemma 9.3 (`lem:fibre`). -/
def tateFixedPoints (J : SAV.AbVar K) (H : Subgroup (GK K F)) :
    AddSubgroup (J.Point (Kbar K F)) where
  carrier := {x | ∀ g ∈ H, J.map g.toAlgHom x = x}
  zero_mem' := fun g _ ↦ map_zero (J.map g.toAlgHom)
  add_mem' := fun hx hy g hg ↦ by rw [map_add, hx g hg, hy g hg]
  neg_mem' := fun hx g hg ↦ by rw [map_neg, hx g hg]

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

/-- Fixed geometric points descend to the fixed field, as needed for the local Tate
comparison in draft Lemma 9.3 (`lem:fibre`). -/
private noncomputable def pointsOver_fixedField (J : SAV.AbVar K)
    (H : Subgroup (GK K F)) :
    tateFixedPoints J H ≃+ J.Point (IntermediateField.fixedField H) := by
  let E := IntermediateField.fixedField H
  let f := (J.map E.val).codRestrict (tateFixedPoints J H) (fun x g hg ↦ by
    have he : g.toAlgHom.comp E.val = E.val :=
      AlgHom.ext fun a ↦ (IntermediateField.mem_fixedField_iff H a.val).mp a.property g hg
    rw [← J.map_comp, he])
  refine (AddEquiv.ofBijective f ⟨?_, ?_⟩).symm
  · intro x y he
    exact J.map_injective E.val (congrArg Subtype.val he)
  · intro x
    obtain ⟨y, hy⟩ := SAV.spec_descent_of_fixed E.val
      (fun g : H ↦ g.val.toAlgHom)
      (fun a ha ↦ ⟨⟨a, (IntermediateField.mem_fixedField_iff H a).mpr
        (fun g hg ↦ ha ⟨g, hg⟩)⟩, rfl⟩)
      (Additive.toMul x.val) (fun g : H ↦ x.property g.val g.property)
    exact ⟨Additive.ofMul y, Subtype.ext hy⟩

open scoped MonObj CategoryTheory.Obj in
/-- Base change carries the local points in draft Lemma 9.3 (`lem:fibre`) to points of the
base-changed abelian variety. The point map comes from the pullback of the group object. -/
private theorem exists_baseChange_pointEmbedding (J : SAV.AbVar K)
    (L : Type) [Field L] [Algebra K L] :
    ∃ (B : SAV.AbVar L) (f : J.Point L →+ B.Point L), Function.Injective f := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let P := Over.pullback f
  let B : SAV.AbVar L :=
    { sch := P.obj J.sch
      proper := inferInstanceAs (IsProper (pullback.snd J.sch.hom f))
      integral := inferInstanceAs (GeometricallyIntegral (pullback.snd J.sch.hom f))
      group := Functor.grpObjObj }
  let δ : SAV.spec L L ⟶ P.obj (SAV.spec K L) :=
    Over.homMk (pullback.lift (𝟙 _) (SAV.spec L L).hom (by simp [SAV.spec, f]))
      (by exact pullback.lift_snd _ _ _)
  let j : J.Point L →+ B.Point L :=
    { toFun := fun x ↦ Additive.ofMul (δ ≫ P.map (Additive.toMul x))
      map_zero' := by
        change δ ≫ P.map (1 : SAV.spec K L ⟶ J.sch) = 1
        rw [Functor.map_one, MonObj.comp_one]
      map_add' := fun x y ↦ by
        change δ ≫ P.map (Additive.toMul x * Additive.toMul y) =
          (δ ≫ P.map (Additive.toMul x)) * (δ ≫ P.map (Additive.toMul y))
        rw [Functor.map_mul, MonObj.comp_mul] }
  have hfst (x : J.Point L) : (Additive.toMul (j x)).left ≫ pullback.fst J.sch.hom f =
      (Additive.toMul x).left := by
    change (δ ≫ P.map (Additive.toMul x)).left ≫ pullback.fst J.sch.hom f = _
    rw [Over.comp_left, Category.assoc]
    change δ.left ≫ pullback.lift (pullback.fst (SAV.spec K L).hom f ≫ (Additive.toMul x).left)
      (pullback.snd (SAV.spec K L).hom f) _ ≫ pullback.fst J.sch.hom f = _
    rw [pullback.lift_fst, ← Category.assoc]
    change pullback.lift (𝟙 _) (SAV.spec L L).hom _ ≫
      pullback.fst (SAV.spec K L).hom f ≫ (Additive.toMul x).left = _
    rw [← Category.assoc, pullback.lift_fst, Category.id_comp]
  refine ⟨B, j, fun x y h ↦ ?_⟩
  apply_fun Additive.toMul at h
  change Additive.toMul x = Additive.toMul y
  ext1
  rw [← hfst x, ← hfst y, h]

open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar GQp norm_gqp_apply)

/-- The arithmetic field comparison in draft Lemma 9.3 (`lem:fibre`). For a prolongation of
an odd place to the algebraic closure, intersect its decomposition group with an open subgroup
of the absolute Galois group. The resulting fixed field embeds in a finite extension of the
corresponding `ℚ_p`. -/
theorem exists_padicEmbedding_fixedField_decomposition [NumberField K]
    (G' : OpenSubgroup (GK K F)) (V : ValuationSubring (Kbar K F))
    (hV : Odd (ringChar (IsLocalRing.ResidueField V))) :
    ∃ (q : Nat.Primes) (L : Type) (_ : Field L) (_ : Algebra ℚ_[q.val] L)
      (_ : FiniteDimensional ℚ_[q.val] L),
      ringChar (IsLocalRing.ResidueField V) = q.val ∧ Nonempty
        (IntermediateField.fixedField (G'.toSubgroup ⊓ decompositionSubgroup K V) →+* L) := by
  obtain ⟨q, t, hq, ht⟩ := exists_padicEmbedding_comap_integers V hV
  obtain ⟨k, hk, _, γ, _, _, hγr, hγ⟩ := exists_decomposition_realization G' V q.val t ht
  let C := IntermediateField.fixedField (G'.toSubgroup ⊓ decompositionSubgroup K V)
  have hfix (x : C) : t x.val ∈ k := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    let τ : Gal(Qpbar q.val / k) := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun y ↦
      (IntermediateField.mem_fixingSubgroup_iff k σ).mp hσ _ y.property
    have hg : γ τ ∈ G'.toSubgroup ⊓ decompositionSubgroup K V := by
      rw [inf_comm, ← hγr]
      exact ⟨τ, rfl⟩
    exact (hγ τ x.val).symm.trans (congrArg t
      ((IntermediateField.mem_fixedField_iff _ x.val).mp x.property (γ τ) hg))
  exact ⟨q, k, inferInstance, inferInstance, hk, hq,
    ⟨(t.comp C.val.toRingHom).codRestrict k.toSubring hfix⟩⟩

/-- The local point comparison for draft Lemma 9.3 (`lem:fibre`). For the decomposition group
of an odd place and an open arithmetic subgroup, the fixed points embed into the points of the
base-changed abelian variety over a finite extension of the corresponding local field.
The fixed field embeds there via the chosen prolongation. -/
theorem exists_localPointEmbedding [NumberField K] (J : SAV.AbVar K)
    (G' : OpenSubgroup (GK K F)) (V : ValuationSubring (Kbar K F))
    (hV : Odd (ringChar (IsLocalRing.ResidueField V))) :
    ∃ (q : Nat.Primes) (L : Type) (_ : Field L) (_ : Algebra ℚ_[q.val] L)
      (_ : FiniteDimensional ℚ_[q.val] L) (B : SAV.AbVar L)
      (f : tateFixedPoints J (G'.toSubgroup ⊓ decompositionSubgroup K V) →+ B.Point L),
      ringChar (IsLocalRing.ResidueField V) = q.val ∧ Function.Injective f := by
  obtain ⟨q, L, _, _, _, hq, ⟨i⟩⟩ := exists_padicEmbedding_fixedField_decomposition G' V hV
  let H := G'.toSubgroup ⊓ decompositionSubgroup K V
  let E := IntermediateField.fixedField H
  let : Algebra K L := (i.comp (algebraMap K E)).toAlgebra
  let j : E →ₐ[K] L := { i with commutes' := fun _ ↦ rfl }
  obtain ⟨B, f, hf⟩ := exists_baseChange_pointEmbedding J L
  let e := pointsOver_fixedField J H
  exact ⟨q, L, inferInstance, inferInstance, inferInstance, B,
    f.comp ((J.map j).comp e.toAddMonoidHom), hq,
    hf.comp ((J.map_injective j).comp e.injective)⟩

/-- Restrict the Bogomolov homothety of draft Lemma 8.1 (`lem:avoid`) to the open subgroup
needed in Lemma 9.3 (`lem:fibre`). Finite index supplies a positive power still acting by
a scalar different from one, since the original scalar is an integer greater than one. -/
private theorem exists_tateScalar_onOpen [NumberField K] (ci : ClassicalInputs) (J : SAV.AbVar K)
    (G' : OpenSubgroup (GK K F)) (p : Nat.Primes) (d : ℕ)
    (ρ : GK K F →* (PartI.AdicSpace p d →L[ℚ_[p.val]] PartI.AdicSpace p d))
    (e : PartI.AdicSpace p d ≃ₗ[ℚ_[p.val]] LogBound.FixedField.V J (Kbar K F) p.val)
    (he : ∀ g x, e (ρ g x) =
      LogBound.FixedField.linear J (Kbar K F) p.val (J.map g.toAlgHom) (e x)) :
    ∃ (g : G') (c : ℚ_[p.val]), c ≠ 1 ∧ ∀ x, ρ g x = c • x := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  obtain ⟨b, hb⟩ := ci.logarithm.scalar K (Kbar K F) J p.val
  obtain ⟨g, hg⟩ := hb b le_rfl
  let n : ℕ := 1 + p.val ^ b
  have hn : 1 < n := Nat.lt_add_of_pos_right (pow_pos p.property.pos _)
  have hlin : LogBound.FixedField.linear J (Kbar K F) p.val (J.map g.toAlgHom) =
      n • (1 : Module.End ℚ_[p.val] (LogBound.FixedField.V J (Kbar K F) p.val)) := by
    unfold LogBound.FixedField.linear
    rw [hg, map_nsmul, map_one]
  have hscalar (x : PartI.AdicSpace p d) : ρ g x = (n : ℚ_[p.val]) • x := by
    apply e.injective
    rw [he, hlin, e.map_smul, Nat.cast_smul_eq_nsmul]
    simp
  have hpow (m : ℕ) (x : PartI.AdicSpace p d) :
      ρ (g ^ m) x = (n : ℚ_[p.val]) ^ m • x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', map_mul]
      change ρ g (ρ (g ^ m) x) = _
      rw [ih, hscalar, pow_succ', mul_smul]
  have : Finite (GK K F ⧸ G'.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ G'.isOpen
  have hfin : G'.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨m, hm, _, hmem⟩ :=
    G'.toSubgroup.exists_pow_mem_of_index_ne_zero hfin.index_ne_zero g
  refine ⟨⟨g ^ m, hmem⟩, (n : ℚ_[p.val]) ^ m, ?_, hpow m⟩
  exact_mod_cast (one_lt_pow₀ hn hm.ne').ne'

/-- The levels of a compatible tower of `p`-power torsion points are divisible by every
positive integer. This is the local finite-quotient step of draft Lemma 8.1 (`lem:avoid`)
in the Tate comparison for Lemma 9.3 (`lem:fibre`). -/
private theorem tate_tower_divisible {M : Type*} [AddCommGroup M] {p : ℕ} (hp : p.Prime)
    (x : ℕ → M) (hstep : ∀ k, p • x (k + 1) = x k)
    (htorsion : ∀ k, p ^ k • x k = 0) (n : ℕ) (hn : 0 < n) (k : ℕ) :
    ∃ y : M, n • y = x k := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases h : p ∣ n
    · obtain ⟨m, rfl⟩ := h
      have hm : 0 < m := Nat.pos_of_ne_zero fun hm ↦ by simp [hm] at hn
      obtain ⟨y, hy⟩ := ih m (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm) hm (k + 1)
      exact ⟨y, by rw [mul_smul, hy, hstep]⟩
    · have hcop : n.Coprime (p ^ k) := hp.coprime_pow_of_not_dvd h
      have he := Nat.gcd_eq_gcd_ab n (p ^ k)
      rw [hcop.gcd_eq_one, Nat.cast_one] at he
      refine ⟨Nat.gcdA n (p ^ k) • x k, ?_⟩
      have hzero : ((p ^ k : ℕ) : ℤ) • x k = 0 := by
        simpa only [natCast_zsmul] using htorsion k
      have hh := congrArg (fun a : ℤ ↦ a • x k) he
      rw [one_zsmul, add_zsmul, mul_zsmul, mul_comm ((p ^ k : ℕ) : ℤ), mul_zsmul,
        hzero, smul_zero, add_zero, natCast_zsmul] at hh
      exact hh.symm

/-- The local invariant vanishing for the integral Tate module, in draft Lemma 9.3
(`lem:fibre`). The tower descends into the local point group, where the finite quotients
detect each of its infinitely divisible levels. -/
private theorem tate_fixed_zero [NumberField K] (J : SAV.AbVar K)
    (G' : OpenSubgroup (GK K F)) (V : ValuationSubring (Kbar K F))
    (hV : Odd (ringChar (IsLocalRing.ResidueField V))) (p : Nat.Primes)
    (t : TateModule p.val (J.Point (Kbar K F)))
    (ht : ∀ g : G', (g : GK K F) ∈ decompositionSubgroup K V →
      TateModule.mapLinearMap (J.map g.val.toAlgHom) t = t) : t = 0 := by
  obtain ⟨q, L, _, _, _, B, f, _, hf⟩ := exists_localPointEmbedding J G' V hV
  let u (k : ℕ) : tateFixedPoints J (G'.toSubgroup ⊓ decompositionSubgroup K V) :=
    ⟨(TateModule.proj k t).val, fun g hg ↦ by
      exact congrArg (fun a : TateModule p.val (J.Point (Kbar K F)) ↦
        (TateModule.proj k a).val) (ht ⟨g, hg.1⟩ hg.2)⟩
  have hstep (k : ℕ) : p.val • f (u (k + 1)) = f (u k) := by
    rw [← map_nsmul]
    congr 1
    apply Subtype.ext
    change p.val • (TateModule.proj (k + 1) t).val = (TateModule.proj k t).val
    simpa only [pow_one] using (TateModule.coe_proj_eq_pow_nsmul t k 1).symm
  have htorsion (k : ℕ) : p.val ^ k • f (u k) = 0 := by
    rw [← map_nsmul, ← map_zero f]
    congr 1
    apply Subtype.ext
    exact AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj k t).property
  apply TateModule.ext
  intro k
  have hk : f (u k) = 0 :=
    AV.Local.eq_zero_of_forall_nsmul q.val B _ fun n hn ↦
      tate_tower_divisible p.property (f ∘ u) hstep htorsion n hn k
  have hu : u k = 0 := hf (hk.trans (map_zero f).symm)
  rw [map_zero]
  exact Subtype.ext (show (u k : J.Point (Kbar K F)) = 0 from congrArg Subtype.val hu)

/-- Clearing a denominator reduces the local fixed-vector calculation in draft Lemma 9.3
(`lem:fibre`) to the integral Tate module. -/
private theorem rationalTate_fixed_zero [NumberField K] (J : SAV.AbVar K)
    (G' : OpenSubgroup (GK K F)) (V : ValuationSubring (Kbar K F))
    (hV : Odd (ringChar (IsLocalRing.ResidueField V))) (p : Nat.Primes)
    (v : LogBound.FixedField.V J (Kbar K F) p.val)
    (hv : ∀ g : G', (g : GK K F) ∈ decompositionSubgroup K V →
      LogBound.FixedField.linear J (Kbar K F) p.val (J.map g.val.toAlgHom) v = v) :
    v = 0 := by
  let M := TateModule p.val (J.Point (Kbar K F))
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have : Module.Free ℤ_[p.val] M := by
    obtain ⟨r, hr⟩ := AV.tate_card J (Kbar K F) p.val
    exact TateModule.free_of_natCard hr
  let ι := TensorProduct.mk ℤ_[p.val] ℚ_[p.val] M 1
  let S := (ℤ_[p.val])⁰
  have hι : Function.Injective ι :=
    (IsLocalizedModule.injective_iff_isRegular S ι).mpr fun c ↦
      IsSMulRegular.of_ne_zero (nonZeroDivisors.ne_zero c.property)
  obtain ⟨⟨t, c⟩, ht⟩ := IsLocalizedModule.surj S ι v
  have htzero : t = 0 := tate_fixed_zero J G' V hV p t fun g hg ↦ by
    apply hι
    change LogBound.FixedField.linear J (Kbar K F) p.val (J.map g.val.toAlgHom) (ι t) = ι t
    rw [← ht]
    simp only [Submonoid.smul_def, LinearMap.map_smul_of_tower, hv g hg]
  rw [htzero, map_zero] at ht
  exact IsLocalizedModule.smul_injective ι c (ht.trans (smul_zero c).symm)

/-- **Tate comparison for the pointed cover** in draft Lemma 9.3 (`lem:fibre`), for the
restriction argument of Lemma 8.1 (`lem:avoid`). The cover with group `D s(G_K)` is
geometrically connected since this group maps onto `G_K`. The Abel map identifies `D / D'`
equivariantly with the product of the integral Tate modules of its Jacobian, which embeds
in the product of the rational Tate spaces. A positive power of the element supplied by
`ci.logarithm.scalar` lies in `G'` and still acts by a scalar different from one.
Local fixed vectors vanish since the Jacobian has finite torsion over each finite extension
of a completion at an odd place. This needs further decomposition. -/
theorem exists_pointedCover_tateComparison [NumberField K] (ci : ClassicalInputs)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (s : GaloisSection K F)
    (U : OpenNormalSubgroup (Pi1 K F)) (G' : OpenSubgroup (GK K F)) :
    let D := (pi1Res K F).ker ⊓ U.toSubgroup
    let σ := s.toHom.toMonoidHom.comp G'.toSubgroup.subtype
    ∃ T : PartI.AdicSystem G', Nonempty (T.Comparison σ D) ∧
      ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∀ p (v : PartI.AdicSpace p (T.dim p)),
          (∀ g : G', (g : GK K F) ∈ decompositionSubgroup K V → T.ρ p g v = v) → v = 0 := by
  intro D σ
  obtain ⟨J, dim, ρ, e, τ, hcont, hρ, hmul, hτ, he, hker⟩ :=
    exists_pointedCover_tateCoordinates ci.jacobians hF hg s U
  let T : PartI.AdicSystem G' :=
    { dim := dim
      ρ := fun p ↦ (ρ p).comp G'.toSubgroup.subtype
      cont := fun p ↦ (hcont p).comp continuous_subtype_val
      scalar := fun p ↦ exists_tateScalar_onOpen ci J G' p (dim p) (ρ p) (e p) (hρ p) }
  refine ⟨T, ⟨⟨τ, hmul, hτ, fun p g x ↦ he p g x, hker⟩⟩, ?_⟩
  intro V hV p v hv
  apply (e p).injective
  rw [map_zero]
  apply rationalTate_fixed_zero J G' V hV p
  intro g hg
  have hvg : ρ p g v = v := hv g hg
  rw [← hρ p, hvg]

namespace PartI

/-- An integral Tate cocycle for a test in draft Lemma 8.1 (`lem:avoid`). -/
structure TateTest (J : SAV.AbVar K) where
  /-- A torsion prime at which the test is nonzero. -/
  q : Nat.Primes
  /-- The cocycle on the absolute Galois group. -/
  z : GK K K → TateModule q.val (J.Point (Kbar K K))
  /-- The cocycle is continuous in the inverse limit topology. -/
  cont : Continuous z
  /-- The cocycle identity for the natural action on the Tate module. -/
  cocycle : ∀ g h, z (g * h) =
    z g + TateModule.mapLinearMap (J.map g.toAlgHom) (z h)
  /-- The cocycle is not an integral coboundary. -/
  nonzero : ¬ ∃ t, ∀ g, z g = TateModule.mapLinearMap (J.map g.toAlgHom) t - t

/-- The cocycle is an integral coboundary on the decomposition group of a local zero. -/
def TateTest.LocalZero {J : SAV.AbVar K} (C : TateTest J)
    (V : ValuationSubring (Kbar K K)) : Prop :=
  ∃ t : TateModule C.q.val (J.Point (Kbar K K)), ∀ g ∈ decompositionSubgroup K V,
    C.z g = TateModule.mapLinearMap (J.map g.toAlgHom) t - t

end PartI

/-- Realize the integral Kummer tests of draft Lemma 8.1 (`lem:avoid`) in a common
system of rational Tate coordinates. The integral lattice is compact, and every
local integral coboundary supplies a local witness in that lattice. -/
theorem exists_tateTest_coordinates [NumberField K] (ci : ClassicalInputs) (J : SAV.AbVar K) :
    ∃ T : PartI.AdicSystem (GK K K),
      (∀ V : ValuationSubring (Kbar K K), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∀ (q : Nat.Primes) (v : PartI.AdicSpace q (T.dim q)),
          (∀ g ∈ decompositionSubgroup K V, T.ρ q g v = v) → v = 0) ∧
      ∀ C : PartI.TateTest J, ∃ B : T.KummerTest, ∀ V,
        C.LocalZero V → B.LocalZero (decompositionSubgroup K V) := by
  classical
  choose dim ρ e hρc hρ hic hii using fun p ↦ exists_tateCoordinates (F := K) J p
  let G' : OpenSubgroup (GK K K) := ⊤
  let T : PartI.AdicSystem (GK K K) :=
    { dim := dim
      ρ := ρ
      cont := hρc
      scalar := fun q ↦ by
        obtain ⟨g, c, hc, h⟩ := exists_tateScalar_onOpen ci J G' q _ _ _ (hρ q)
        exact ⟨g.val, c, hc, h⟩ }
  refine ⟨T, ?_, ?_⟩
  · intro V hV q v hv
    apply (e q).injective
    rw [map_zero]
    apply rationalTate_fixed_zero J G' V hV q
    intro g hg
    have hg' : ρ q g.val v = v := hv g.val hg
    rw [← hρ q, hg']
  · intro C
    let q := C.q
    let M := TateModule q.val (J.Point (Kbar K K))
    let i : M →ₗ[ℤ_[q.val]] PartI.AdicSpace q (dim q) :=
      ((e q).symm.toLinearMap.restrictScalars ℤ_[q.val]).comp
        (TensorProduct.mk ℤ_[q.val] ℚ_[q.val] M 1)
    have hact (g : GK K K) (x : M) :
        ρ q g (i x) = i (TateModule.mapLinearMap (J.map g.toAlgHom) x) := by
      apply (e q).injective
      rw [hρ q]
      change LogBound.FixedField.linear J (Kbar K K) q.val (J.map g.toAlgHom)
          ((e q) ((e q).symm (1 ⊗ₜ[ℤ_[q.val]] x))) =
        (e q) ((e q).symm (1 ⊗ₜ[ℤ_[q.val]] (TateModule.mapLinearMap (J.map g.toAlgHom) x)))
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      exact LinearMap.baseChange_tmul _ _ _
    have : IsAlgClosed (Kbar K K) := IsAlgClosure.isAlgClosed K
    obtain ⟨r, hr⟩ := AV.tate_card J (Kbar K K) q.val
    have (n : ℕ) : Finite (TateModuleLevel q.val (J.Point (Kbar K K)) n) :=
      Nat.finite_of_card_ne_zero (by rw [hr n]; exact pow_ne_zero _ (pow_ne_zero _ q.property.ne_zero))
    let B : T.KummerTest :=
      { q := q
        z := i ∘ C.z
        S := Set.range i
        compact := isCompact_range (hic q)
        cont := (hic q).comp C.cont
        cocycle := by
          intro g h
          change i (C.z (g * h)) = i (C.z g) + ρ q g (i (C.z h))
          rw [C.cocycle, map_add, hact]
        nonzero := by
          rintro ⟨_, ⟨a, rfl⟩, h⟩
          apply C.nonzero
          refine ⟨a, fun g ↦ ?_⟩
          apply hii q
          change i (C.z g) = i (TateModule.mapLinearMap (J.map g.toAlgHom) a - a)
          rw [map_sub, ← hact]
          exact h g }
    refine ⟨B, fun V hV ↦ ?_⟩
    obtain ⟨a, ha⟩ := hV
    refine ⟨i a, ⟨a, rfl⟩, fun g hg ↦ ?_⟩
    change i (C.z g) = ρ q g (i a) - i a
    rw [ha g hg, map_sub, hact]

end TateComparison

/-! ### Specialization of the finite-place Kummer tests -/

section SpecializedTests

/-- A change of algebraic closure is continuous for the Krull topologies. -/
theorem continuous_autCongr {k A B : Type*} [Field k] [Field A] [Field B] [Algebra k A]
    [Algebra k B] (φ : A ≃ₐ[k] B) : Continuous (AlgEquiv.autCongr φ) := by
  refine OAI.NumberTheory.Transcendence.continuous_krull_iff.mpr fun x hx σ ↦ ?_
  filter_upwards
    [OAI.NumberTheory.Transcendence.eventually_krull_apply_eq (hx.algHom φ.symm.toAlgHom) σ]
    with τ hτ
  exact congrArg φ hτ

/-- The projection of the group of a pointed cover to `SAV.GK K` through `φ`
(Prop 9.1, `prop:pairtest`). -/
noncomputable abbrev coverProj (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (U : OpenSubgroup (Pi1 K F)) : U.toSubgroup →* SAV.GK K :=
  (AlgEquiv.autCongr φ : SAV.GK K ≃* GK K F).symm.toMonoidHom.comp
    ((pi1Res K F).comp U.toSubgroup.subtype)

/-- Kummer cocycles of a compatible `ℓ`-power division tower of a point fixed by the group
of a pointed cover, moved to `SAV.GK K` by `φ`. Draft Prop 9.1 (`prop:pairtest`);
`blueprint/PartI.md`, "Remaining application of Criterion 6.1", second test. -/
theorem exists_kummerCoverCocycle [NumberField K] (J : SAV.AbVar K)
    (U : OpenSubgroup (Pi1 K F)) (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (a : J.Point (Ω F)) (hfix : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U →
      J.map (σ.toAlgHom.restrictScalars K) a = a) (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    ∃ (C : PartI.CoverCocycle (coverProj φ U) J ℓ) (β : ℕ → J.Point (Ω F)),
      (∀ n, (ℓ ^ n : ℕ) • β n = a) ∧
      ∀ n (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ U),
        J.map (Kbar K F).val (J.map φ.toAlgHom (C.c n ⟨(σ : Pi1 K F), hσ⟩)) =
          J.map (σ.toAlgHom.restrictScalars K) (β n) - β n := by
  obtain ⟨β, c, hβ, hc, ht, hstep⟩ :=
    exists_division_tower J U.toSubgroup a hfix ⟨ℓ, hℓ.out⟩
  have hβ' : ∀ n, (ℓ ^ n : ℕ) • β n = a := hβ
  have ht' : ∀ n x, (ℓ ^ n : ℕ) • c n x = 0 := ht
  have hstep' : ∀ n x, ℓ • c (n + 1) x = c n x := hstep
  let ψ : Kbar K F →ₐ[K] AlgebraicClosure K := φ.symm.toAlgHom
  have hψ (z : J.Point (Kbar K F)) : J.map φ.toAlgHom (J.map ψ z) = z := by
    rw [← J.map_comp, show φ.toAlgHom.comp ψ = AlgHom.id K (Kbar K F) from
      AlgHom.ext fun t => φ.apply_symm_apply t]
    exact J.map_id z
  refine ⟨⟨fun n x => J.map ψ (c n x),
      fun n => (isLocallyConstant_division_diff J U.toSubgroup (β n) (c n) (hc n)).comp
        (J.map ψ),
      fun n x y => ?_, fun n x => ?_, fun n x => ?_⟩, β, hβ', fun n σ hσ => ?_⟩
  · have hcomm : ψ.comp (pi1Res K F x.val).toAlgHom =
        ((AlgEquiv.autCongr φ).symm (pi1Res K F x.val)).toAlgHom.comp ψ := by
      refine AlgHom.ext fun t ↦ ?_
      change φ.symm (pi1Res K F x.val t) =
        φ.symm (pi1Res K F x.val (φ (φ.symm t)))
      rw [φ.apply_symm_apply]
    show J.map ψ (c n (x * y)) = J.map ψ (c n x) +
      J.act ((AlgEquiv.autCongr φ).symm (pi1Res K F x.val)) (J.map ψ (c n y))
    rw [divisionCocycle_crossed J U.toSubgroup (β n) (c n) (hc n) x y, map_add,
      ← J.map_comp, hcomm, J.map_comp]
    rfl
  · show (ℓ ^ n : ℕ) • J.map ψ (c n x) = 0
    rw [← map_nsmul, ht', map_zero]
  · show ℓ • J.map ψ (c (n + 1) x) = J.map ψ (c n x)
    rw [← map_nsmul, hstep']
  · show J.map (Kbar K F).val (J.map φ.toAlgHom (J.map ψ (c n ⟨(σ : Pi1 K F), hσ⟩))) = _
    rw [hψ, hc n σ hσ]

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

/-- The local point condition in Proposition 9.1 (`prop:pairtest`), together with
specialization on the global field for each comparison compatible with the specified
embedding of constants. The comparison maps are restriction on automorphisms (`j`),
on the corresponding fundamental groups (`M.ι`), and on the constants (`M.γ`). -/
def HasMarkedPlaces [NumberField K] (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (f : GK K F → Pi1 K F) : Prop :=
  ∀ (V : ValuationSubring (Kbar K F))
    (M : LocalCurve (decompositionSubgroup K V) (pi1Res K F).ker),
    Continuous M.γ → Function.Surjective (pi1Res M.k M.L) →
    ∃ (R : Place M.k M.L) (u : GaloisSection M.k M.L),
      R.IsRational ∧ IsPointSection M.k M.L R u ∧
        (∀ g, M.ι (u.toHom g) = f (M.γ g)) ∧
        ∀ (v : SAV.Place K) (e : Ω F →+* Ω M.L) (j : Gal(Ω M.L / M.L) →* Gal(Ω F / F)),
          (∀ σ x, e (j σ x) = σ (e x)) →
          (∀ σ, (j σ : Pi1 K F) = M.ι (σ : Pi1 M.k M.L)) →
          ∀ (ψ : Kbar K F →+* Kbar M.k M.L) (b : Kbar M.k M.L →+* AlgebraicClosure v.Completion),
            (∀ x : Kbar K F, e x = (ψ x : Ω M.L)) →
            (∀ x, b (ψ (φ x)) = (v.lift K).top x) →
            ∀ ρ : SAV.GK v.Completion → GK M.k M.L,
              (∀ g, M.γ (ρ g) = φ.autCongr ((v.lift K).res g)) →
              (∀ g x, b (ρ g x) = g (b x)) → Nonempty (MarkedPlace φ f v)

/-- Pull the place of the local point back along the comparison. The residue-field
identification gives the equivariance required by the Kummer test. -/
theorem HasLocalMarks.markedPlaces [NumberField K] {f : GK K F → Pi1 K F}
    (h : HasLocalMarks f) (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) :
    HasMarkedPlaces φ f := by
  intro V M hc hs
  obtain ⟨R, u, hR, hu, he⟩ := h V M hc hs
  refine ⟨R, u, hR, hu, he, ?_⟩
  intro v e j hj hι ψ b hψ hb ρ hρ hg
  have : CharZero M.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M.p] M.k).injective
  have hbase (x : K) :
      b (ψ (algebraMap K (Kbar K F) x)) = algebraMap K (AlgebraicClosure v.Completion) x := by
    have ht := hb (algebraMap K (AlgebraicClosure K) x)
    rw [φ.commutes, AlgHom.commutes] at ht
    exact ht
  obtain ⟨W, alg, tower, r, c, hcoe, hrc, hlift⟩ :=
    PointKummer.exists_placeHom_pullback_of_isPointSection R hR u hu e j hj ψ hψ b hbase
  refine ⟨⟨W, r, c, hcoe, fun x ↦ (hrc _).trans (hb x), fun g ↦ ?_⟩⟩
  obtain ⟨τ, σ, hτ, hσ, hact⟩ := hlift (ρ g)
  refine ⟨σ, ?_, fun z ↦ ?_⟩
  · rw [hσ, hι, hτ, he, hρ]
  · obtain ⟨x, hx, hx'⟩ := hact z
    rw [hx, hx', hg]

/-- The finite logarithm tests hold on any pointed open subgroup with normal
geometric intersection. The section and the intersection determine the subgroup. -/
theorem HasFiniteCoverTests.apply [NumberField K] {f : GK K F → Pi1 K F}
    (h : HasFiniteCoverTests f) (hr : ∀ g, pi1Res K F (f g) = g)
    (U : OpenSubgroup (Pi1 K F)) (hU : ∀ g, f g ∈ U)
    (hn : (U.toSubgroup ⊓ (pi1Res K F).ker).Normal)
    (hab : (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤
      U.toSubgroup) (e : SAV.GK K ≃* GK K F) (he : Continuous e) :
    PartI.PassesFiniteLogTest
      (e.symm.toMonoidHom.comp ((pi1Res K F).comp U.toSubgroup.subtype))
      (fun g ↦ (⟨f (e g), hU (e g)⟩ : U)) := by
  let Δ := (pi1Res K F).ker
  let D := U.toSubgroup ⊓ Δ
  have : D.Normal := hn
  have : T2Space (GK K F) := krullTopology_t2
  have : T1Space (GK K F) := T2Space.t1Space
  have hπ : Continuous (pi1Res K F) :=
    (QuotientGroup.isQuotientMap_mk (inertiaKernel K F)).continuous_iff.mpr (continuous_res K F)
  have hc : IsClosed (Δ : Set (Pi1 K F)) := isClosed_singleton.preimage hπ
  have hΔ : (⁅Δ, Δ⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤ Δ :=
    Subgroup.topologicalClosure_minimal _ Δ.commutator_le_self hc
  have hDopen : IsOpen (Δ.subtype ⁻¹' (D : Set (Pi1 K F))) := by
    have hcoe : Continuous (Δ.subtype : Δ → Pi1 K F) := continuous_subtype_val
    convert U.isOpen.preimage hcoe using 1
    ext x
    change x.val ∈ U ∧ x.val ∈ Δ ↔ x.val ∈ U
    exact and_iff_left x.property
  obtain ⟨V, hV, hVD, htest⟩ := h D (le_inf hab hΔ) inf_le_right hDopen
  have hmem (W : OpenSubgroup (Pi1 K F)) (hW : ∀ g, f g ∈ W) (x : Pi1 K F) :
      x ∈ W ↔ x * (f (pi1Res K F x))⁻¹ ∈ W.toSubgroup ⊓ Δ := by
    have hk : x * (f (pi1Res K F x))⁻¹ ∈ Δ := by
      change pi1Res K F (x * (f (pi1Res K F x))⁻¹) = 1
      rw [map_mul, map_inv, hr, mul_inv_cancel]
    refine ⟨fun hx ↦ ⟨W.mul_mem hx (W.inv_mem (hW _)), hk⟩, fun hx ↦ ?_⟩
    have hmul := W.mul_mem hx.1 (hW (pi1Res K F x))
    rwa [inv_mul_cancel_right] at hmul
  have hVU : V = U := by
    ext x
    rw [hmem V hV, hmem U hU, hVD]
  subst V
  exact htest e he

open scoped _root_.NumberField
open IsDedekindDomain

set_option maxHeartbeats 400000 in
/-- At each finite place, specialize a single generic point by an equivariant valuation.
The local points then pass the simultaneous logarithm test of §6 (`eq:mv`). -/
theorem HasFiniteCoverTests.span_of_specialization [NumberField K]
    {f : GK K F → Pi1 K F} (h : HasFiniteCoverTests f) (hr : ∀ g, pi1Res K F (f g) = g)
    (U : OpenSubgroup (Pi1 K F)) (hU : ∀ g, f g ∈ U)
    (hn : (U.toSubgroup ⊓ (pi1Res K F).ker).Normal)
    (hab : (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤
      U.toSubgroup) (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (J : SAV.AbVar K) (a : J.Point (Ω F))
    (hfix : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U → J.map (σ.toAlgHom.restrictScalars K) a = a)
    (y : ∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion)
    (hy : ∀ w, let v := SAV.Place.finite w
      ∃ Z : MarkedPlace φ f v, PointKummer.reduce J Z.r a = J.toGeom v.Completion (y w))
    (ℓ : ℕ) [Fact ℓ.Prime] (hodd : Odd ℓ)
    (d : ℕ) (L : (∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion) →+
      (Fin d → ℚ_[ℓ])) (hL : ∃ B : ℝ, ∀ x, ‖L x‖ ≤ B) :
    L y ∈ Submodule.span ℚ_[ℓ] (Set.range fun P : J.Point K =>
      L (fun w => J.map (Algebra.ofId K (SAV.Place.finite w).Completion) P)) := by
  obtain ⟨C, β, hβ, hc⟩ := exists_kummerCoverCocycle J U φ a hfix ℓ
  refine h.apply hr U hU hn hab φ.autCongr (continuous_autCongr φ) ℓ hodd J C y ?_ d L hL
  intro n w
  obtain ⟨Z, hz⟩ := hy w
  let v := SAV.Place.finite w
  let d' (g : SAV.GK v.Completion) := C.c n
    ⟨f (φ.autCongr ((v.lift K).res g)), hU _⟩
  refine PointKummer.exists_local_division_specialization J v φ f Z.W Z.r Z.c Z.coe_c
    Z.on_constants Z.equivariant a (β n) (ℓ ^ n) (hβ n) (y w) hz d' ?_
  intro g σ hσ
  have hm : (σ : Pi1 K F) ∈ U := hσ.symm ▸ hU _
  have he : (⟨(σ : Pi1 K F), hm⟩ : U) =
      ⟨f (φ.autCongr ((v.lift K).res g)), hU _⟩ := Subtype.ext hσ
  unfold d'
  rw [← he]
  exact hc n σ hm

/-- The noncontainment in the logarithmic test (draft, Criterion 6.1, `eq:mv`) yields a bounded
scalar additive map separating `y` from `S`. -/
theorem exists_bounded_scalar_of_notMem_log_span {G : Type*} [AddCommGroup G]
    (ℓ : ℕ) [Fact ℓ.Prime] (S : Set G) (y : G) (d : ℕ)
    (L : G →+ (Fin d → ℚ_[ℓ])) (hb : ∃ B : ℝ, ∀ x, ‖L x‖ ≤ B)
    (hy : L y ∉ Submodule.span ℚ_[ℓ] (L '' S)) :
    ∃ M : G →+ ℚ_[ℓ], (∃ C : ℝ, ∀ x, ‖M x‖ ≤ C) ∧
      (∀ x ∈ S, M x = 0) ∧ M y ≠ 0 := by
  obtain ⟨f, hfy, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy inferInstance
  let fc : (Fin d → ℚ_[ℓ]) →L[ℚ_[ℓ]] ℚ_[ℓ] := ⟨f, f.continuous_of_finiteDimensional⟩
  refine ⟨f.toAddMonoidHom.comp L, ?_, ?_, hfy⟩
  · obtain ⟨B, hB⟩ := hb
    exact ⟨‖fc‖ * B, fun x ↦ fc.le_opNorm_of_le (hB x)⟩
  · intro x hx
    have hm : f (L x) ∈ (Submodule.span ℚ_[ℓ] (L '' S)).map f :=
      ⟨L x, Submodule.subset_span ⟨x, hx, rfl⟩, rfl⟩
    rw [hf, Submodule.mem_bot] at hm
    exact hm

/-- A bounded scalar additive map separating `y` from `S` gives a one-coordinate witness
for the logarithmic test (draft, Criterion 6.1, `eq:mv`). -/
theorem exists_one_coordinate_log_notMem_span_of_scalar {G : Type*} [AddCommGroup G]
    (ℓ : ℕ) [Fact ℓ.Prime] (S : Set G) (y : G)
    (M : G →+ ℚ_[ℓ]) (hb : ∃ C : ℝ, ∀ x, ‖M x‖ ≤ C)
    (hzero : ∀ x ∈ S, M x = 0) (hy : M y ≠ 0) :
    ∃ L : G →+ (Fin 1 → ℚ_[ℓ]), (∃ B : ℝ, ∀ x, ‖L x‖ ≤ B) ∧
      L y ∉ Submodule.span ℚ_[ℓ] (L '' S) := by
  let L : G →+ (Fin 1 → ℚ_[ℓ]) :=
    { toFun := fun x _ ↦ M x
      map_zero' := funext fun _ ↦ M.map_zero
      map_add' := fun x z ↦ funext fun _ ↦ M.map_add x z }
  refine ⟨L, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hb
    exact ⟨C, fun x ↦ (pi_norm_const_le (M x)).trans (hC x)⟩
  · have hspan : Submodule.span ℚ_[ℓ] (L '' S) ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      change L x ∈ (⊥ : Submodule ℚ_[ℓ] (Fin 1 → ℚ_[ℓ]))
      rw [Submodule.mem_bot]
      exact funext fun _ ↦ hzero x hx
    intro hmem
    have hLy := hspan hmem
    rw [Submodule.mem_bot] at hLy
    exact hy (congrFun hLy 0)

/-- A point fixed by equivariant decomposition lifts specializes to a local point. The
specializations `b_n(x_{n,v})` of Proposition 9.1 (`prop:pairtest`) are rational over the
completion. Galois descent applies since the lifts act through the local Galois group on the
residue values. -/
theorem PointKummer.exists_reduce_eq_toGeom [NumberField K] (J : SAV.AbVar K)
    (v : SAV.Place K) {W : ValuationSubring (Ω F)} [Algebra K W] [IsScalarTower K W (Ω F)]
    (r : W →ₐ[K] AlgebraicClosure v.Completion) (a : J.Point (Ω F))
    (h : ∀ g : SAV.GK v.Completion, ∃ τ : decompositionSubgroup F W,
      J.map (τ.val.toAlgHom.restrictScalars K) a = a ∧ ∀ z : W, r (τ • z) = g (r z)) :
    ∃ y : J.Point v.Completion, PointKummer.reduce J r a = J.toGeom v.Completion y := by
  let incl : W →ₐ[K] Ω F := IsScalarTower.toAlgHom K W (Ω F)
  obtain ⟨e, he, hred⟩ : ∃ e : J.Point W ≃+ J.Point (Ω F), (∀ z, e z = J.map incl z) ∧
      ∀ x, PointKummer.reduce J r x = J.map r (e.symm x) := ⟨_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hfix (g : SAV.GK v.Completion) :
      J.act g (PointKummer.reduce J r a) = PointKummer.reduce J r a := by
    obtain ⟨τ, hτa, hτr⟩ := h g
    let t : W →ₐ[K] W :=
      { MulSemiringAction.toRingHom (decompositionSubgroup F W) W τ with
        commutes' := fun k => by
          apply Subtype.ext
          change (τ.val.toAlgHom.restrictScalars K) (incl (algebraMap K W k)) =
            incl (algebraMap K W k)
          rw [AlgHom.commutes, AlgHom.commutes] }
    have ht : (τ.val.toAlgHom.restrictScalars K).comp incl = incl.comp t :=
      AlgHom.ext fun _ => rfl
    have hg : r.comp t = (SAV.galHom K g).comp r := AlgHom.ext hτr
    obtain ⟨z, rfl⟩ := e.surjective a
    have hz : J.map (τ.val.toAlgHom.restrictScalars K) (e z) = e (J.map t z) := by
      rw [he, he, ← J.map_comp, ht, J.map_comp]
    rw [hz, e.injective.eq_iff] at hτa
    rw [hred, e.symm_apply_apply, SAV.AbVar.act, ← J.map_comp, ← hg, J.map_comp, hτa]
  obtain ⟨y, hy⟩ := J.descent _ hfix
  exact ⟨y, hy.symm⟩

/-- The completion at a finite place is algebraic over `ℚ_p` for its residue characteristic
`p`. The `ℚ`-completion maps continuously into it, and Mathlib's finiteness of completions
of a number field over those of `ℚ` applies. Used to compare `G_{K_v}` with decomposition
groups in Proposition 9.1 (`prop:pairtest`). -/
theorem exists_padic_completion [NumberField K] (w : HeightOneSpectrum (𝓞 K)) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (ι : ℚ_[p] →+* (SAV.Place.finite w).Completion),
      Continuous ι ∧
      (letI := ι.toAlgebra; Algebra.IsAlgebraic ℚ_[p] (SAV.Place.finite w).Completion) := by
  let v := w.under (𝓞 ℚ)
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hu := HeightOneSpectrum.uniformContinuous_algebraMap_liesOver (A := 𝓞 ℚ) ℚ K v w
  let ι0 : v.adicCompletion ℚ →+* w.adicCompletion K :=
    (HeightOneSpectrum.adicCompletion.equiv K w).symm.toRingHom.comp
      ((UniformSpace.Completion.mapRingHom _ hu.continuous).comp
        (HeightOneSpectrum.adicCompletion.equiv ℚ v).toRingHom)
  have hι0 : Continuous ι0 :=
    (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K w).comp
      ((UniformSpace.Completion.continuous_map).comp
        (HeightOneSpectrum.adicCompletion.continuous_toCompletion ℚ v))
  let : Algebra (v.adicCompletion ℚ) (w.adicCompletion K) := ι0.toAlgebra
  have : ContinuousSMul (v.adicCompletion ℚ) (w.adicCompletion K) :=
    continuousSMul_of_algebraMap _ _ hι0
  -- The `ℚ`-algebra structures on the completions that Mathlib's statements use (other imports
  -- provide a second one, `DivisionRing.toRatAlgebra`).
  letI : Algebra ℚ (v.adicCompletion ℚ) := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v
  letI : Algebra ℚ (w.adicCompletion K) := HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 K) K w
  -- Mathlib's finiteness of `K_w` over `ℚ_v`, with its scalar tower hypothesis given explicitly.
  have hfin : Module.Finite (v.adicCompletion ℚ) (w.adicCompletion K) :=
    @NumberField.HeightOneSpectrum.instFiniteAdicCompletionRingOfIntegers ℚ K _ _ _ _ _ v w _ _
      (IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _))
  let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v
  let p := (Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes)
  have : Fact p.val.Prime := ⟨p.property⟩
  refine ⟨p.val, inferInstance, ι0.comp e.symm.toRingHom, hι0.comp e.symm.continuous, ?_⟩
  let : Algebra ℚ_[p.val] (v.adicCompletion ℚ) := e.symm.toRingHom.toAlgebra
  let : Algebra ℚ_[p.val] (w.adicCompletion K) := (ι0.comp e.symm.toRingHom).toAlgebra
  have : IsScalarTower ℚ_[p.val] (v.adicCompletion ℚ) (w.adicCompletion K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral ℚ_[p.val] (v.adicCompletion ℚ) :=
    Algebra.isIntegral_of_surjective e.symm.surjective
  have : Algebra.IsAlgebraic (v.adicCompletion ℚ) (w.adicCompletion K) := inferInstance
  exact Algebra.IsAlgebraic.trans ℚ_[p.val] (v.adicCompletion ℚ) (w.adicCompletion K)


open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar GQp integers norm_gqp_apply) in
/-- **Local marks at every finite place** (draft Proposition 9.1, `prop:pairtest`;
`blueprint/PartI.md`, "Tests for a full section"). Let `v` be the finite place `w` and `p`
its residue characteristic. `K_v` is algebraic over `ℚ_p`, so its algebraic closure is
identified with `Qpbar p`. Let `V` be the prolongation of `v` to `Kbar K F` given by
`(v.lift K).top` and `φ`. Realize `D_V` by a finite extension `k` of `ℚ_p` and base change the
curve to `k` (`exists_local_cover_over_constants`). The local Galois group acts on `Qpbar p`
through `k`, since an element of `Gal(Qpbar p / ℚ_p)` is determined on the algebraic constants.
These comparison maps satisfy the hypotheses of `HasMarkedPlaces`, which then gives a marked
place. No condition on the residue characteristic is needed, so this works also above 2. -/
theorem HasMarkedPlaces.nonempty_markedPlace [NumberField K] (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    (h : HasMarkedPlaces φ f) (w : HeightOneSpectrum (𝓞 K)) :
    Nonempty (MarkedPlace φ f (SAV.Place.finite w)) := by
  classical
  let v := SAV.Place.finite w
  obtain ⟨p, _, ι, -, halg⟩ := exists_padic_completion w
  let Kv := v.Completion
  let Av := AlgebraicClosure Kv
  let : Algebra ℚ_[p] Kv := ι.toAlgebra
  have : Algebra.IsAlgebraic ℚ_[p] Kv := halg
  have : IsAlgClosure ℚ_[p] Av := ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ_[p] Kv Av⟩
  let β : Qpbar p ≃ₐ[ℚ_[p]] Av := IsAlgClosure.equiv ℚ_[p] (Qpbar p) Av
  let top := (v.lift K).top
  let t : Kbar K F →+* Qpbar p :=
    β.symm.toRingHom.comp (top.toRingHom.comp φ.symm.toRingHom)
  let V := (integers (Qpbar p)).comap t
  -- The local Galois group acts on `Qpbar p` through `β`.
  let g' (g : SAV.GK v.Completion) : GQp p :=
    AlgEquiv.autCongr β.symm (g.restrictScalars ℚ_[p])
  have hg' (g : SAV.GK v.Completion) (x : Kbar K F) :
      t (φ.autCongr ((v.lift K).res g) x) = g' g (t x) := by
    change β.symm (top (φ.symm (φ ((v.lift K).res g (φ.symm x))))) =
      β.symm (g (β (β.symm (top (φ.symm x)))))
    rw [φ.symm_apply_apply, β.apply_symm_apply]
    exact congrArg β.symm ((v.lift K).res_spec g _)
  have hD (g : SAV.GK v.Completion) :
      φ.autCongr ((v.lift K).res g) ∈ decompositionSubgroup K V := by
    refine MulAction.mem_stabilizer_iff.mpr ?_
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change ‖t ((φ.autCongr ((v.lift K).res g))⁻¹ x)‖ ≤ 1 ↔ ‖t x‖ ≤ 1
    rw [← map_inv, ← map_inv, hg', norm_gqp_apply]
  obtain ⟨k, hk, i, γ, hi, hγi, hγr, hγ⟩ := exists_decomposition_realization ⊤ V p t rfl
  rw [OpenSubgroup.toSubgroup_top, inf_top_eq] at hγr
  have : IsAlgClosure k (Qpbar p) := ⟨inferInstance, inferInstance⟩
  have hsurjF : Function.Surjective (pi1Res K F) := fun g ↦ by
    obtain ⟨σ, rfl⟩ := surjective_res_of_curve hF g
    exact ⟨(σ : Pi1 K F), rfl⟩
  have hH : (⊤ : OpenSubgroup (Pi1 K F)).toSubgroup.map (pi1Res K F) = ⊤ := by
    rw [OpenSubgroup.toSubgroup_top, Subgroup.map_top, MonoidHom.range_eq_top.mpr hsurjF]
  obtain ⟨M, -, hMc, -, e, j, -, hj, hjι, hsurj, ψ, u, ρ, hψ, hu, hργ, huρ⟩ :=
    exists_local_cover_over_constants hF hg ⊤ hH _ p k (Qpbar p) i t γ hi hγi hγr hγ
  let M' : LocalCurve (decompositionSubgroup K V) (pi1Res K F).ker :=
    { M with map_ker := by rw [M.map_ker, OpenSubgroup.toSubgroup_top, inf_top_eq] }
  obtain ⟨-, -, -, -, -, hfin⟩ := h V M' hMc hsurj
  -- Choose the local Galois elements over `k`.
  have hs (g : SAV.GK v.Completion) :
      ∃ s : Gal(Qpbar p / k), γ s = φ.autCongr ((v.lift K).res g) := by
    rw [← hγr] at hD
    exact hD g
  choose s hs using hs
  have hsg (g : SAV.GK v.Completion) (y : Qpbar p) : s g y = g' g y := by
    have h1 : (g' g)⁻¹ * (s g).restrictScalars ℚ_[p] = 1 := by
      refine eq_one_of_fixes_padicEmbedding t _ fun x ↦ ?_
      rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
      change (g' g).symm (s g (t x)) = t x
      rw [← hγ, hs, hg', AlgEquiv.symm_apply_apply]
    have h2 := congrArg (fun σ : GQp p ↦ σ y) (inv_mul_eq_one.mp h1)
    exact h2.symm
  let b : Kbar M'.k M'.L →+* AlgebraicClosure v.Completion := β.toRingHom.comp u
  refine hfin v e j hj hjι ψ b (fun x ↦ hψ x) (fun x ↦ ?_) (fun g ↦ ρ (s g))
    (fun g ↦ (hργ (s g)).trans (hs g)) (fun g x ↦ ?_)
  · change β (u (ψ (φ x))) = top x
    rw [hu]
    change β (β.symm (top (φ.symm (φ x)))) = top x
    rw [β.apply_symm_apply, φ.symm_apply_apply]
  · change β (u (ρ (s g) x)) = g (β (u x))
    rw [huρ, hsg]
    change β (β.symm (g (β (u x)))) = _
    rw [β.apply_symm_apply]

/-- At a finite place the specialization of a point fixed by a pointed cover depends only on
the local section. Specializing a common division point gives the same local Galois differences
for both marks, so the difference of the specializations is divisible by every positive integer.
This is the finite-quotient argument of draft §8, Lemma `lem:avoid`. -/
theorem MarkedPlace.specialization_unique {K F : Type} [Field K] [NumberField K]
    [Field F] [Algebra K F] {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} (U : OpenSubgroup (Pi1 K F)) (hU : ∀ g, f g ∈ U)
    (J : SAV.AbVar K) (a : J.Point (Ω F))
    (hfix : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U →
      J.map (σ.toAlgHom.restrictScalars K) a = a)
    (w : HeightOneSpectrum (𝓞 K)) (Z Z' : MarkedPlace φ f (SAV.Place.finite w))
    (y y' : J.Point (SAV.Place.finite w).Completion)
    (hy : PointKummer.reduce J Z.r a = J.toGeom (SAV.Place.finite w).Completion y)
    (hy' : PointKummer.reduce J Z'.r a = J.toGeom (SAV.Place.finite w).Completion y') :
    y = y' := by
  let v := SAV.Place.finite w
  apply sub_eq_zero.mp
  apply AV.Local.eq_zero_of_forall_nsmul_local (G := J)
  intro N hN
  obtain ⟨b, hb⟩ := SAV.PowAPI.surj J (Ω F) hN a
  change N • b = a at hb
  have hI : ∀ σ ∈ inertiaKernel K F, J.map (σ.toAlgHom.restrictScalars K) b = b := by
    refine PointKummer.fixed_division_of_fixed_inertiaKernel J hN b ?_
    intro τ hτ
    rw [hb]
    apply hfix
    rw [(QuotientGroup.eq_one_iff _).mpr hτ]
    exact U.one_mem
  obtain ⟨c, hc⟩ := exists_divisionCocycle J U.toSubgroup a N hN b hb hfix hI
  let d (g : SAV.GK v.Completion) : J.Point (AlgebraicClosure K) :=
    J.map φ.symm.toAlgHom (c ⟨f (φ.autCongr ((v.lift K).res g)), hU _⟩)
  have hd (g : SAV.GK v.Completion) (σ : Gal(Ω F / F))
      (hσ : (σ : Pi1 K F) = f (φ.autCongr ((v.lift K).res g))) :
      J.map (Kbar K F).val (J.map φ.toAlgHom (d g)) =
        J.map (σ.toAlgHom.restrictScalars K) b - b := by
    have hm : (σ : Pi1 K F) ∈ U := hσ.symm ▸ hU _
    have he : (⟨(σ : Pi1 K F), hm⟩ : U) = ⟨_, hU _⟩ := Subtype.ext hσ
    dsimp only [d]
    rw [← J.map_comp φ.toAlgHom φ.symm.toAlgHom,
      show φ.toAlgHom.comp φ.symm.toAlgHom = AlgHom.id K (Kbar K F) from
      AlgHom.ext φ.apply_symm_apply, J.map_id, ← he, hc]
  obtain ⟨Q, hQ, hQd⟩ := PointKummer.exists_local_division_specialization J v φ f
    Z.W Z.r Z.c Z.coe_c Z.on_constants Z.equivariant a b N hb y hy d hd
  obtain ⟨Q', hQ', hQ'd⟩ := PointKummer.exists_local_division_specialization J v φ f
    Z'.W Z'.r Z'.c Z'.coe_c Z'.on_constants Z'.equivariant a b N hb y' hy' d hd
  have hfixed (g : SAV.GK v.Completion) : J.act g (Q - Q') = Q - Q' := by
    have he := (hQd g).trans (hQ'd g).symm
    change J.act g Q - Q = J.act g Q' - Q' at he
    rw [map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp he
  obtain ⟨R, hR⟩ := J.descent _ hfixed
  change J.toGeom v.Completion R = Q - Q' at hR
  refine ⟨R, ?_⟩
  apply J.map_injective (IsScalarTower.toAlgHom K v.Completion (AlgebraicClosure v.Completion))
  change J.toGeom v.Completion (N • R) = J.toGeom v.Completion (y - y')
  rw [map_nsmul, hR, smul_sub, hQ, hQ', map_sub]

section MarkedComparisons

namespace PartI

open scoped commutatorElement

/-- At each level, a cover cocycle pulls back along an abelian section, as used in
the construction of the classes in draft §8 (`sec:joint`). The restriction of
the cover cocycle to the geometric kernel is a locally constant homomorphism
to an abelian group, so it kills the closed geometric commutator. -/
theorem CoverCocycle.crossed_of_section_mod {K F : Type} [Field K] [NumberField K]
    [Field F] [Algebra K F] (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (f : GK K F → Pi1 K F) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    {J : SAV.AbVar K} {q : ℕ} (C : CoverCocycle (coverProj φ (⊤ : OpenSubgroup (Pi1 K F))) J q)
    (n : ℕ) (g h : SAV.GK K) :
    let s : SAV.GK K → (⊤ : OpenSubgroup (Pi1 K F)).toSubgroup :=
      fun σ ↦ ⟨f (φ.autCongr σ), trivial⟩
    C.c n (s (g * h)) = C.c n (s g) + J.act g (C.c n (s h)) := by
  intro s
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : T2Space (GK K F) := krullTopology_t2
  have : T1Space (GK K F) := T2Space.t1Space
  let U : OpenSubgroup (Pi1 K F) := ⊤
  let D := (pi1Res K F).ker
  let i : Pi1 K F →* U.toSubgroup := (MonoidHom.id _).codRestrict _ (fun _ ↦ trivial)
  have hi (a : Pi1 K F) : coverProj φ U (i a) = (φ.autCongr).symm (pi1Res K F a) := rfl
  have hiD (a : D) : coverProj φ U (i a.val) = 1 := by
    rw [hi, MonoidHom.mem_ker.mp a.property, map_one]
  have hproj : Continuous (pi1Res K F) :=
    (QuotientGroup.isQuotientMap_mk (inertiaKernel K F)).continuous_iff.mpr (continuous_res K F)
  have hD : IsClosed (D : Set (Pi1 K F)) :=
    (isClosed_singleton (x := (1 : GK K F))).preimage hproj
  have hic : Continuous i := by
    change Continuous (fun a : Pi1 K F ↦ (⟨a, trivial⟩ : U.toSubgroup))
    exact continuous_id.subtype_mk _
  let t (a : D) := C.c n (i a.val)
  have ht : IsLocallyConstant t :=
    (C.locallyConstant n).comp_continuous (hic.comp continuous_subtype_val)
  let b : D →* Multiplicative (J.Point (AlgebraicClosure K)) :=
    MonoidHom.mk' (fun a ↦ Multiplicative.ofAdd (t a)) fun a a' ↦ by
      change C.c n (i (a.val * a'.val)) = C.c n (i a.val) + C.c n (i a'.val)
      rw [map_mul, C.crossed, hiD, J.act_one]
  let S := b.ker.map D.subtype
  have hS : IsClosed (S : Set (Pi1 K F)) :=
    hD.isClosedEmbedding_subtypeVal.isClosedMap _ (ht.isClosed_fiber 0)
  have hcomm : (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤ S := by
    apply Subgroup.topologicalClosure_minimal _ _ hS
    exact Subgroup.commutator_le.mpr fun a ha a' ha' ↦
      ⟨⁅(⟨a, ha⟩ : D), (⟨a', ha'⟩ : D)⁆, by
        change b _ = 1
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact mul_comm _ _, rfl⟩
  let r := f (φ.autCongr (g * h)) * (f (φ.autCongr g) * f (φ.autCongr h))⁻¹
  have hr : r ∈ (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
    unfold r
    rw [map_mul]
    exact hab _ _
  obtain ⟨a, ha, he⟩ := hcomm hr
  have hzero : C.c n (i r) = 0 := by
    rw [← he]
    exact ha
  have hπr : coverProj φ U (i r) = 1 := by
    rw [← he]
    exact hiD a
  have hπg : coverProj φ U (s g) = g := by
    change (φ.autCongr).symm (pi1Res K F (f (φ.autCongr g))) = g
    rw [hres, MulEquiv.symm_apply_apply]
  have hmul : i r * (s g * s h) = s (g * h) := by
    apply Subtype.ext
    change r * (f (φ.autCongr g) * f (φ.autCongr h)) = f (φ.autCongr (g * h))
    exact inv_mul_cancel_right _ _
  rw [← hmul, C.crossed, hzero, hπr, J.act_one, zero_add, C.crossed, hπg]

end PartI

namespace PartI

open TauCeti

/-- An integral Tate test that is a coboundary on a subgroup remains a coboundary
on subgroups of its conjugates, as used in draft Lemma 8.1 (`lem:avoid`). -/
theorem TateTest.exists_coboundary_of_conj {L : Type} [Field L] {A : SAV.AbVar L}
    (T : TateTest A) (H H' : Subgroup (GK L L)) (τ : GK L L)
    (hconj : ∀ g ∈ H', τ * g * τ⁻¹ ∈ H)
    (h : ∃ t, ∀ g ∈ H, T.z g = TateModule.mapLinearMap (A.map g.toAlgHom) t - t) :
    ∃ t, ∀ g ∈ H', T.z g = TateModule.mapLinearMap (A.map g.toAlgHom) t - t := by
  let M := TateModule T.q.val (A.Point (Kbar L L))
  let ρ (g : GK L L) : M →ₗ[ℤ_[T.q.val]] M := TateModule.mapLinearMap (A.map g.toAlgHom)
  have hmul (g h : GK L L) (x : M) : ρ (g * h) x = ρ g (ρ h x) := by
    have hm : A.map (g * h).toAlgHom = (A.map g.toAlgHom).comp (A.map h.toAlgHom) :=
      AddMonoidHom.ext (A.map_comp g.toAlgHom h.toAlgHom)
    change TateModule.map (A.map (g * h).toAlgHom) x =
      TateModule.map (A.map g.toAlgHom) (TateModule.map (A.map h.toAlgHom) x)
    rw [hm, TateModule.map_comp, AddMonoidHom.comp_apply]
  have hone (x : M) : ρ 1 x = x := by
    have hm : A.map (1 : GK L L).toAlgHom = AddMonoidHom.id _ :=
      AddMonoidHom.ext A.map_id
    change TateModule.map (A.map (1 : GK L L).toAlgHom) x = x
    rw [hm, TateModule.map_id, AddMonoidHom.id_apply]
  have hinv : Function.LeftInverse (ρ τ⁻¹) (ρ τ) := by
    intro x
    rw [← hmul, inv_mul_cancel, hone]
  obtain ⟨t, ht⟩ := h
  change ∀ g ∈ H, T.z g = ρ g t - t at ht
  let t' := ρ τ⁻¹ (t + T.z τ)
  have ht' : ρ τ t' = t + T.z τ := by
    rw [show t' = ρ τ⁻¹ (t + T.z τ) from rfl, ← hmul, mul_inv_cancel, hone]
  refine ⟨t', fun g hg => ?_⟩
  let a := τ * g * τ⁻¹
  have he : τ * g = a * τ := by simp [a, mul_assoc]
  change T.z g = ρ g t' - t'
  apply hinv.injective
  calc
    ρ τ (T.z g) = T.z (τ * g) - T.z τ := by
      rw [T.cocycle, add_sub_cancel_left]
    _ = ρ a (t + T.z τ) - (t + T.z τ) := by
      rw [he, T.cocycle]
      change T.z a + ρ a (T.z τ) - T.z τ = _
      rw [ht a (hconj g hg), map_add]
      abel
    _ = ρ τ (ρ g t' - t') := by
      rw [← ht', ← hmul a τ t', ← he, hmul τ g t', map_sub]

end PartI

namespace PartI

open _root_.ValuationSubring TauCeti IsDedekindDomain
open scoped _root_.NumberField

variable {L : Type} [Field L] [NumberField L]

local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

namespace DivisionTest

variable {A : SAV.AbVar L} (C : DivisionTest A)

/-- A nonzero value somewhere yields a single integral test. At any place with
zero value the test is locally trivial (draft Lemma 8.1). -/
theorem exists_tateTest {H : Subgroup (GK L L)}
    {w : HeightOneSpectrum (𝓞 L)} {y : A.Point (SAV.Place.finite w).Completion}
    (hy : C.HasValue H w y) (hne : y ≠ 0) :
    ∃ T : TateTest A, ∀ H' w', C.HasValue H' w' 0 →
      ∃ t, ∀ g ∈ H', T.z g = TateModule.mapLinearMap (A.map g.toAlgHom) t - t := by
  obtain ⟨q, hq⟩ := C.exists_not_coboundary hy hne
  exact ⟨⟨q, C.tate q, C.continuous_tate q, C.tate_mul q, hq⟩,
    fun _ _ h ↦ C.local_coboundary_of_zero h q⟩

end DivisionTest

attribute [local instance] MarkedMap.field MarkedMap.alg MarkedPlace.alg MarkedPlace.tower

namespace MarkedMap

variable {A : SAV.AbVar L} (B : MarkedMap A)

omit [NumberField L] in
/-- The generic value is fixed by the arithmetic Galois group. -/
theorem map_generic (σ : Gal(Ω B.F / B.F)) : A.map (σ.toAlgHom.restrictScalars L) B.generic =
    B.generic := by
  unfold generic
  rw [← A.map_comp, show (σ.toAlgHom.restrictScalars L).comp (IsScalarTower.toAlgHom L B.F
    (Ω B.F)) = IsScalarTower.toAlgHom L B.F (Ω B.F) from AlgHom.ext σ.commutes]

/-- Pull the finite Kummer cocycles back along the representative. Only their
restriction to the abelian quotient is needed. -/
theorem exists_localized_cocycles (q : Nat.Primes) :
    ∃ c : ℕ → SAV.GK L → A.Point (AlgebraicClosure L),
      (∀ n, IsLocallyConstant (c n)) ∧ (∀ n g, (q.val ^ n) • c n g = 0) ∧
      (∀ n g, q.val • c (n + 1) g = c n g) ∧
      (∀ n g h, c n (g * h) = c n g + A.act g (c n h)) ∧
      ∀ w y, B.HasValue w y → ∀ n : ℕ, let v := SAV.Place.finite w
        ∃ b : A.Point (AlgebraicClosure v.Completion),
          (q.val ^ n) • b = A.toGeom v.Completion y ∧
          ∀ g, A.act g b - b = A.map (v.lift L).top (c n ((v.lift L).res g)) := by
  let U : OpenSubgroup (Pi1 L B.F) := ⊤
  obtain ⟨C, β, hβ, hc⟩ := exists_kummerCoverCocycle A U B.φ B.generic
    (fun σ _ ↦ B.map_generic σ) q.val
  let s : SAV.GK L → U.toSubgroup := fun g ↦ ⟨B.f (B.φ.autCongr g), trivial⟩
  have hs : Continuous s := (B.cont.comp (continuous_autCongr B.φ)).subtype_mk _
  refine ⟨fun n g ↦ C.c n (s g), fun n ↦ (C.locallyConstant n).comp_continuous hs,
    fun n g ↦ C.torsion n (s g), fun n g ↦ C.compatible n (s g),
    fun n g h ↦ C.crossed_of_section_mod B.φ B.f B.res B.ab n g h, ?_⟩
  rintro w y ⟨Z, hy⟩ n
  let v := SAV.Place.finite w
  let d (g : SAV.GK v.Completion) := C.c n (s ((v.lift L).res g))
  refine PointKummer.exists_local_division_specialization A v B.φ B.f Z.W Z.r Z.c Z.coe_c
    Z.on_constants Z.equivariant B.generic (β n) (q.val ^ n) (hβ n) y hy d ?_
  intro g σ hσ
  have he : s ((v.lift L).res g) = ⟨(σ : Pi1 L B.F), trivial⟩ := Subtype.ext hσ.symm
  unfold d
  rw [he]
  exact hc n σ trivial

/-- **Point and graph differences**, draft §8, `sec:joint`. The two sides of an
equality can be maps on different conjugate factors. Pull their Kummer cocycles
back separately. After subtraction we still obtain a global cocycle at every
level, and its restrictions are the Kummer classes of the actual differences. -/
theorem exists_difference (D : MarkedMap A) (e : AlgebraicClosure L ≃ₐ[L] Kbar L L) :
    ∃ C : DivisionTest A, ∀ w x y, B.HasValue w x → D.HasValue w y →
      C.HasValue (localGaloisRestriction e w).range w (x - y) := by
  choose c hc hct hcs hcm hcl using B.exists_localized_cocycles
  choose d hd hdt hds hdm hdl using D.exists_localized_cocycles
  let z (q : Nat.Primes) (n : ℕ) (g : SAV.GK L) := c q n g - d q n g
  let t (q : Nat.Primes) (n : ℕ) := transportKummerCocycle A e (z q n)
  have hcst : ∀ q n, IsLocallyConstant (t q n) := by
    intro q n
    have hz : IsLocallyConstant (z q n) := (hc q n).sub (hd q n)
    exact (hz.comp_continuous (continuous_autCongr e.symm)).comp (A.map e.toAlgHom)
  have ht (q : Nat.Primes) (n : ℕ) (g : GK L L) : (q.val ^ n) • t q n g = 0 := by
    unfold t transportKummerCocycle z
    rw [← map_nsmul, smul_sub, hct, hdt, sub_self, map_zero]
  have hs (q : Nat.Primes) (n : ℕ) (g : GK L L) : q.val • t q (n + 1) g = t q n g := by
    unfold t transportKummerCocycle z
    rw [← map_nsmul, smul_sub, hcs, hds]
  have hm (q : Nat.Primes) (n : ℕ) (g h : GK L L) :
      t q n (g * h) = t q n g + A.map g.toAlgHom (t q n h) := by
    apply transportKummerCocycle_mul A e (z q n) _ g h
    intro σ τ
    unfold z
    rw [hcm, hdm, map_sub]
    abel
  refine ⟨⟨t, hcst, ht, hs, hm⟩, fun w x y hx hy ↦ ?_⟩
  let v := SAV.Place.finite w
  refine ⟨localConstantEmbedding e w, localGaloisRestriction e w, rfl,
    localConstantEmbedding_equivariant e w, fun q n ↦ ?_⟩
  obtain ⟨b, hb, hb'⟩ := hcl q w x hx n
  obtain ⟨a, ha, ha'⟩ := hdl q w y hy n
  refine ⟨b - a, by rw [smul_sub, hb, ha, map_sub], fun g ↦ ?_⟩
  change A.act g (b - a) - (b - a) =
    A.map (localConstantEmbedding e w) (transportKummerCocycle A e (z q n)
      (localGaloisRestriction e w g))
  rw [map_transportKummerCocycle_localRestriction]
  unfold z
  rw [map_sub, map_sub, ← hb' g, ← ha' g]
  abel

/-- An equality of two marked values which fails somewhere gives a single
integral Tate test. Where the equality holds, the test is a coboundary on
every conjugate decomposition group. Draft Lemma 8.1 (`lem:avoid`). -/
theorem exists_tateTest (D : MarkedMap A) (e : AlgebraicClosure L ≃ₐ[L] Kbar L L)
    (hne : ∃ w x y, B.HasValue w x ∧ D.HasValue w y ∧ x ≠ y) :
    ∃ T : TateTest A, ∀ w x, B.HasValue w x → D.HasValue w x →
      ∀ V : ValuationSubring (Kbar L L), (∃ τ : GK L L,
        ∀ g ∈ decompositionSubgroup L V, τ * g * τ⁻¹ ∈ (localGaloisRestriction e w).range) →
        T.LocalZero V := by
  obtain ⟨C, hC⟩ := B.exists_difference D e
  obtain ⟨w, x, y, hx, hy, hxy⟩ := hne
  obtain ⟨T, hT⟩ := C.exists_tateTest (hC w x y hx hy) (sub_ne_zero.mpr hxy)
  refine ⟨T, ?_⟩
  rintro w' x' h₁ h₂ V ⟨τ, hτ⟩
  have h := hC w' x' x' h₁ h₂
  rw [sub_self] at h
  exact T.exists_coboundary_of_conj _ _ τ hτ (hT _ _ h)

end MarkedMap

end PartI

end MarkedComparisons

section SplitTests

open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar integers)
open Filter

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- **A point section through a given prolongation** (draft §1, the point map). Conjugate any
point section by an automorphism trivial on `K̄` moving its prolongation to `W`. -/
theorem exists_pointSection_of_liesOver [CharZero K] {P : Place K F} (hP : P.IsRational)
    {W : ValuationSubring (Ω F)} (hW : LiesOver K F W P) :
    ∃ t : GaloisSection K F,
      ∀ g, ∃ σ ∈ decompositionSubgroup F W, (σ : Pi1 K F) = t.toHom g := by
  obtain ⟨t₀, W₀, hW₀, ht₀⟩ := exists_pointSection_of_charZero K F hP
  obtain ⟨ρ, hρ⟩ := exists_smul_eq_of_liesOver_of_charZero hW₀ hW
  obtain ⟨ρ', hρW, hres⟩ : ∃ ρ' : Gal(Ω F / F), ρ' • W₀ = W ∧ res K F ρ' = 1 := by
    obtain ⟨τ, hτ, hτres⟩ :=
      exists_mem_decompositionSubgroup_res_eq_of_charZero hP hW₀ (res K F ρ)⁻¹
    refine ⟨ρ * τ, ?_, ?_⟩
    · rw [mul_smul, MulAction.mem_stabilizer_iff.mp hτ, hρ]
    · rw [map_mul, hτres, mul_inv_cancel]
  have hc : (ρ' : Pi1 K F) ∈ (pi1Res K F).ker := MonoidHom.mem_ker.mpr hres
  let t : GaloisSection K F :=
    { toHom :=
        { toMonoidHom := (MulAut.conj (ρ' : Pi1 K F)).toMonoidHom.comp t₀.toHom.toMonoidHom
          continuous_toFun := (continuous_const.mul t₀.toHom.continuous).mul continuous_const }
      isSection := by
        intro g σ hσ
        change (σ : Pi1 K F) = (ρ' : Pi1 K F) * t₀.toHom g * (ρ' : Pi1 K F)⁻¹ at hσ
        change pi1Res K F (σ : Pi1 K F) = g
        rw [hσ, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hc, t₀.pi1Res_apply,
          one_mul, inv_one, mul_one] }
  refine ⟨t, fun g ↦ ?_⟩
  obtain ⟨σ, hσ, he⟩ := ht₀ g
  refine ⟨ρ' * σ * ρ'⁻¹, ?_, ?_⟩
  · rw [← hρW, decompositionSubgroup, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
    exact ⟨σ, hσ, rfl⟩
  · show ((ρ' * σ * ρ'⁻¹ : Gal(Ω F / F)) : Pi1 K F) =
      (ρ' : Pi1 K F) * t₀.toHom g * (ρ' : Pi1 K F)⁻¹
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, he]

/-- **Descent of a geometric point** (draft §8, proof of Lemma 8.2, `lem:graph`, second
paragraph). Let `W` be a place of `Ω` trivial on `K̄` and nontrivial on `F`. If every element of
an odd decomposition group lifts to an automorphism preserving the trace of `W` on `C = K̄ F`,
then so does every element of `G_K`: the lifts form a closed set, its image is compact, and the
odd decomposition groups are dense (`dense_odd_decomposition`). The point then descends to a
rational place (`exists_rational_place_of_invariant_valuation`). -/
theorem exists_rational_place_of_forall_decomposition_invariant [NumberField K]
    (hF : IsCurveFunctionField K F) (W : ValuationSubring (Ω F))
    (hWK : ∀ c : Kbar K F, (c : Ω F) ∈ W) (hproper : ∃ a : F, algebraMap F (Ω F) a ∉ W)
    (hfix : ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
      ∀ g ∈ decompositionSubgroup K V, ∃ σ : Gal(Ω F / F), res K F σ = g ∧
        ∀ x ∈ (Kbar K F).toSubfield ⊔ (algebraMap F (Ω F)).fieldRange, σ x ∈ W ↔ x ∈ W) :
    ∃ P : Place K F, P.IsRational ∧ LiesOver K F W P := by
  have : T2Space (GK K F) := krullTopology_t2
  let C : Subfield (Ω F) := (Kbar K F).toSubfield ⊔ (algebraMap F (Ω F)).fieldRange
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let T : Set Gal(Ω F / F) := ⋂ x : C, {σ | σ (x : Ω F) ∈ W ↔ (x : Ω F) ∈ W}
  have hT : IsClosed T := by
    refine isClosed_iInter fun x => ?_
    by_cases hx : (x : Ω F) ∈ W
    · simp only [hx, iff_true]
      have h1 := isLocallyConstant_apply (x : Ω F) ((W : Set (Ω F))ᶜ)
      rw [Set.preimage_compl] at h1
      exact isOpen_compl_iff.mp h1
    · simp only [hx, iff_false]
      exact (isLocallyConstant_apply (x : Ω F) (W : Set (Ω F))).isClosed_compl
  have hS : IsClosed (res K F '' T) := (hT.isCompact.image (continuous_res K F)).isClosed
  have hsub : {g : GK K F | ∃ V : ValuationSubring (Kbar K F),
      Odd (ringChar (IsLocalRing.ResidueField V)) ∧ g ∈ decompositionSubgroup K V} ⊆
        res K F '' T := by
    rintro g ⟨V, hV, hg⟩
    obtain ⟨σ, hσ, hσW⟩ := hfix V hV g hg
    exact ⟨σ, Set.mem_iInter.mpr fun x => hσW x x.2, hσ⟩
  have hinv (σ : Gal(Ω F / F)) {x : Ω F} (hx : x ∈ C) : σ x ∈ W ↔ x ∈ W := by
    obtain ⟨τ, hτ, hτσ⟩ :=
      closure_minimal hsub hS (dense_odd_decomposition K (Kbar K F) (res K F σ))
    have hagree : C ≤ σ.toRingHom.eqLocusField τ.toRingHom := by
      refine sup_le ?_ ?_
      · intro y hy
        let c : Kbar K F := ⟨y, hy⟩
        change σ (c : Ω F) = τ (c : Ω F)
        rw [← res_apply_coe K F σ c, ← res_apply_coe K F τ c, hτσ]
      · rintro _ ⟨a, rfl⟩
        change σ (algebraMap F (Ω F) a) = τ (algebraMap F (Ω F) a)
        rw [AlgEquiv.commutes, AlgEquiv.commutes]
    rw [show σ x = τ x from hagree hx]
    exact Set.mem_iInter.mp hτ ⟨x, hx⟩
  exact exists_rational_place_of_invariant_valuation hF W C hWK le_sup_left le_sup_right
    hproper hinv

/-- The local mark of `f` at `V` is the geometric point `W` (draft §8, `lem:graph`: "one
coordinate is identically equal to an algebraic point"). For a local comparison `M` at `V`, a
rational place `R` whose point section induces `f` has a prolongation `Z` which restricts along
the embedding `e` of algebraic closures to the same place of the compositum `K̄ F` as `W`. -/
def IsLocalMark (f : GK K F → Pi1 K F) (W : ValuationSubring (Ω F))
    (V : ValuationSubring (Kbar K F)) : Prop :=
  ∃ M : LocalCurve (decompositionSubgroup K V) (pi1Res K F).ker,
    Function.Injective M.γ ∧ Continuous M.γ ∧
    (decompositionSubgroup K V).comap (pi1Res K F) ≤ M.ι.toMonoidHom.range ∧
    ∃ (e : Ω F →+* Ω M.L) (j : Gal(Ω M.L / M.L) →* Gal(Ω F / F)),
      (∀ σ x, e (j σ x) = σ (e x)) ∧ (∀ σ, (j σ : Pi1 K F) = M.ι (σ : Pi1 M.k M.L)) ∧
      ∃ (R : Place M.k M.L) (v : GaloisSection M.k M.L) (Z : ValuationSubring (Ω M.L)),
        R.IsRational ∧ IsPointSection M.k M.L R v ∧ (∀ g, M.ι (v.toHom g) = f (M.γ g)) ∧
        LiesOver M.k M.L Z R ∧
        ∀ x ∈ (Kbar K F).toSubfield ⊔ (algebraMap F (Ω F)).fieldRange, e x ∈ Z ↔ x ∈ W

/-- **A mark equal to a rational point is diagonal** (draft §8, `lem:graph`, "This makes the
family diagonal"). Take a point section `t` through the trace `Z.comap e` of the mark; the lift
of `t ∘ γ` through the comparison is a point section of the same local place `R`. -/
theorem hasSameLocalMark_of_mark_eq [CharZero K] {f : GK K F → Pi1 K F} {P : Place K F}
    (hP : P.IsRational) {W : ValuationSubring (Ω F)} (hWP : LiesOver K F W P)
    {V : ValuationSubring (Kbar K F)} (M : LocalCurve (decompositionSubgroup K V) (pi1Res K F).ker)
    (hγi : Function.Injective M.γ) (hγc : Continuous M.γ)
    (hι : (decompositionSubgroup K V).comap (pi1Res K F) ≤ M.ι.toMonoidHom.range)
    (e : Ω F →+* Ω M.L) (j : Gal(Ω M.L / M.L) →* Gal(Ω F / F))
    (he : ∀ σ x, e (j σ x) = σ (e x)) (hj : ∀ σ, (j σ : Pi1 K F) = M.ι (σ : Pi1 M.k M.L))
    {R : Place M.k M.L} (hR : R.IsRational) {v : GaloisSection M.k M.L}
    (hv : IsPointSection M.k M.L R v) (hvf : ∀ g, M.ι (v.toHom g) = f (M.γ g))
    {Z : ValuationSubring (Ω M.L)} (hZ : LiesOver M.k M.L Z R)
    (hagree : ∀ a : F, e (algebraMap F (Ω F) a) ∈ Z ↔ algebraMap F (Ω F) a ∈ W) :
    HasSameLocalMark f P V := by
  have hW' : LiesOver K F (Z.comap e) P := by
    intro a
    rw [ValuationSubring.mem_comap, hagree a]
    exact hWP a
  obtain ⟨t, ht⟩ := exists_pointSection_of_liesOver hP hW'
  let γ : GK M.k M.L →ₜ* GK K F := ⟨M.γ, hγc⟩
  have hcomap (σ : Gal(Ω M.L / M.L)) (Q : ValuationSubring (Ω M.L)) :
      (σ • Q).comap e = j σ • Q.comap e := by
    ext x
    simp only [ValuationSubring.mem_comap, mem_pointwise_smul_iff_inv_smul_mem,
      AlgEquiv.smul_def, ← he, map_inv]
  have hf (g : GK M.k M.L) : (t.toHom.comp γ) g ∈ M.ι.toMonoidHom.range := by
    apply hι
    show pi1Res K F (t.toHom (M.γ g)) ∈ decompositionSubgroup K V
    rw [t.pi1Res_apply]
    exact M.range_γ.le ⟨g, rfl⟩
  obtain ⟨u, hu, huι⟩ := M.exists_pointSection_lift hγi (t.toHom.comp γ) hf
    (fun g ↦ t.pi1Res_apply (M.γ g)) hR hZ fun σ hσ ↦ by
      have hσW : j σ ∈ decompositionSubgroup F (Z.comap e) := by
        refine MulAction.mem_stabilizer_iff.mpr ?_
        rw [← hcomap σ Z, MulAction.mem_stabilizer_iff.mp hσ]
      rw [← hj σ]
      exact (pointSection_eq_of_mem_decomposition hP hW' ht hσW).trans
        (congrArg t.toHom (M.res_restrict_eq j hj σ))
  exact ⟨M, R, u, v, t, hR, hu, hv, ⟨Z.comap e, hW', ht⟩, huι, hvf⟩

/-- **A coordinate equal to an algebraic point at every odd place** (draft §8, proof of
Lemma 8.2, `lem:graph`, second paragraph). The point descends to a rational place `P` of
`F/K`, and the local marks of `f` are diagonal for `P`. -/
theorem exists_hasSameLocalMark_of_isLocalMark [NumberField K] (hF : IsCurveFunctionField K F)
    {f : GK K F → Pi1 K F} {W : ValuationSubring (Ω F)} (hWK : ∀ c : Kbar K F, (c : Ω F) ∈ W)
    (hproper : ∃ a : F, algebraMap F (Ω F) a ∉ W)
    (hmark : ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
      IsLocalMark f W V) :
    ∃ P : Place K F, P.IsRational ∧ LiesOver K F W P ∧
      ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        HasSameLocalMark f P V := by
  let C : Subfield (Ω F) := (Kbar K F).toSubfield ⊔ (algebraMap F (Ω F)).fieldRange
  have hCstab (τ : Gal(Ω F / F)) {y : Ω F} (hy : y ∈ C) : τ y ∈ C := by
    have hle : C ≤ C.comap τ.toRingHom := by
      refine sup_le ?_ ?_
      · intro z hz
        let c : Kbar K F := ⟨z, hz⟩
        change τ (c : Ω F) ∈ C
        rw [← res_apply_coe K F τ c]
        exact (le_sup_left : (Kbar K F).toSubfield ≤ C) (res K F τ c).2
      · rintro _ ⟨a, rfl⟩
        change τ (algebraMap F (Ω F) a) ∈ C
        rw [AlgEquiv.commutes]
        exact (le_sup_right : (algebraMap F (Ω F)).fieldRange ≤ C)
          (RingHom.mem_fieldRange.mpr ⟨a, rfl⟩)
    exact hle hy
  obtain ⟨P, hP, hWP⟩ := exists_rational_place_of_forall_decomposition_invariant hF W hWK
    hproper fun V hV g hg ↦ by
      obtain ⟨M, -, -, -, e, j, he, hj, R, -, Z, hR, -, -, hZ, hagree⟩ := hmark V hV
      have : CharZero M.k :=
        charZero_of_injective_algebraMap (algebraMap ℚ_[M.p] M.k).injective
      rw [← M.range_γ] at hg
      obtain ⟨x, rfl⟩ := hg
      obtain ⟨σ, hσ, hσx⟩ :=
        exists_mem_decompositionSubgroup_res_eq_of_charZero (K := M.k) (F := M.L) hR hZ x
      refine ⟨j σ, by rw [M.res_restrict_eq j hj, hσx], fun y hy ↦ ?_⟩
      have hσZ : σ • Z = Z := MulAction.mem_stabilizer_iff.mp hσ
      rw [← hagree _ (hCstab (j σ) hy), he, ← hagree y hy]
      simpa only [hσZ, AlgEquiv.smul_def] using
        smul_mem_pointwise_smul_iff (g := σ) (x := e y) (S := Z)
  refine ⟨P, hP, hWP, fun V hV ↦ ?_⟩
  obtain ⟨M, hγi, hγc, hι, e, j, he, hj, R, v, Z, hR, hv, hvf, hZ, hagree⟩ := hmark V hV
  exact hasSameLocalMark_of_mark_eq hP hWP M hγi hγc hι e j he hj hR hv hvf hZ
    fun a ↦ hagree _ ((le_sup_right : (algebraMap F (Ω F)).fieldRange ≤ C)
      (RingHom.mem_fieldRange.mpr ⟨a, rfl⟩))

/-- In the nondiagonal case every algebraic point differs from the mark at some odd place
(draft §8, `lem:graph`: "in the nondiagonal case the marks in any one coordinate are dense"). -/
theorem exists_not_isLocalMark_of_no_diagonal [NumberField K] (hF : IsCurveFunctionField K F)
    {f : GK K F → Pi1 K F}
    (hnd : ¬ ∃ P : Place K F, P.IsRational ∧
      ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∃ γ : GK K F, HasSameLocalMark f P (γ • V))
    {W : ValuationSubring (Ω F)} (hWK : ∀ c : Kbar K F, (c : Ω F) ∈ W)
    (hproper : ∃ a : F, algebraMap F (Ω F) a ∉ W) :
    ∃ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) ∧
      ¬ IsLocalMark f W V := by
  by_contra! h
  obtain ⟨P, hP, -, hsame⟩ := exists_hasSameLocalMark_of_isLocalMark hF hWK hproper h
  exact hnd ⟨P, hP, fun V hV ↦ ⟨1, by rw [one_smul]; exact hsame V hV⟩⟩

section RationalDomain

open Filter IsDedekindDomain _root_.ValuationSubring IsLocalRing
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar GQp integers mem_integers norm_gqp_apply)
open scoped _root_.NumberField Pointwise Topology

attribute [local instance] MarkedPlace.alg MarkedPlace.tower
attribute [local instance] LocalCurve.prime LocalCurve.fieldK LocalCurve.algebraK
  LocalCurve.finiteK LocalCurve.fieldL LocalCurve.algebraL

variable [NumberField K]
variable {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}

/-- Pull a rational local residue mark back along a comparison of algebraic closures.
Equivariance only requires a compatible automorphism at each element of the local
Galois group. The resulting domain is the full pullback of the prolongation. -/
theorem exists_maximal_markedPlace_of_pointwise_pullback
    {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    {R : Place k L} (hR : R.IsRational) {Z : ValuationSubring (Ω L)} (hZ : LiesOver k L Z R)
    (v : SAV.Place K) (e : Ω F →+* Ω L)
    (ψ : Kbar K F →+* Kbar k L) (hψ : ∀ x : Kbar K F, e x = (ψ x : Ω L))
    (b : Kbar k L →+* AlgebraicClosure v.Completion)
    (hb : ∀ x, b (ψ (φ x)) = (v.lift K).top x)
    (ρ : SAV.GK v.Completion → GK k L)
    (hρ : ∀ g x, b (ρ g x) = g (b x))
    (ha : ∀ g : SAV.GK v.Completion, ∃ (σ : Gal(Ω L / L)),
      σ ∈ decompositionSubgroup L Z ∧ ∃ τ : Gal(Ω F / F),
        (∀ x, e (τ x) = σ (e x)) ∧
        (τ : Pi1 K F) = f (φ.autCongr ((v.lift K).res g)) ∧ res k L σ = ρ g) :
    ∃ T : MarkedPlace φ f v, T.HasMaximalDomain ∧ T.W = Z.comap e := by
  obtain ⟨algZ, towerZ, r₀, c₀, hc₀, hr₀, hz₀, he₀⟩ :=
    PointKummer.exists_equivariant_residue_of_liesOver hR hZ
  let W := Z.comap e
  have hW (x : Kbar K F) : (x : Ω F) ∈ W := by
    change e x ∈ Z
    rw [hψ x, ← hc₀ (ψ x)]
    exact (c₀ (ψ x)).property
  have hbase (x : K) : algebraMap K (Ω F) x ∈ W := hW (algebraMap K (Kbar K F) x)
  let : Algebra K W := ((algebraMap K (Ω F)).codRestrict W.toSubring hbase).toAlgebra
  have : IsScalarTower K W (Ω F) := .of_algebraMap_eq fun _ ↦ rfl
  let c : Kbar K F →ₐ[K] W :=
    ⟨(Kbar K F).val.toRingHom.codRestrict W.toSubring hW, fun _ ↦ Subtype.ext rfl⟩
  let l : W →+* Z := (e.comp W.subtype).codRestrict Z.toSubring fun z ↦ z.property
  have hlc (x : Kbar K F) : l (c x) = c₀ (ψ x) :=
    Subtype.ext ((hψ x).trans (hc₀ (ψ x)).symm)
  have hrl (x : Kbar K F) : r₀ (l (c x)) = ψ x := by
    rw [hlc]
    exact DFunLike.congr_fun hr₀ (ψ x)
  let r : W →ₐ[K] AlgebraicClosure v.Completion :=
    ⟨b.comp (r₀.toRingHom.comp l), fun x ↦ by
      change b (r₀ (l (algebraMap K W x))) = algebraMap K (AlgebraicClosure v.Completion) x
      rw [← c.commutes, hrl, ← φ.commutes, hb, AlgHom.commutes]⟩
  let T : MarkedPlace φ f v :=
    { W := W
      r := r
      c := c
      coe_c := fun _ ↦ rfl
      on_constants := fun x ↦ (congrArg b (hrl (φ x))).trans (hb x)
      equivariant := fun g ↦ by
        obtain ⟨σ, hσ, τ, hτσ, hπ, hσr⟩ := ha g
        have hstabZ : σ • Z = Z := MulAction.mem_stabilizer_iff.mp hσ
        have hpres (x : Ω F) : τ x ∈ W ↔ x ∈ W := by
          change e (τ x) ∈ Z ↔ e x ∈ Z
          rw [hτσ]
          simpa only [hstabZ, AlgEquiv.smul_def] using
            (smul_mem_pointwise_smul_iff (g := σ) (x := e x) (S := Z))
        have hstab : τ ∈ decompositionSubgroup F W := by
          apply MulAction.mem_stabilizer_iff.mpr
          ext x
          rw [mem_pointwise_smul_iff_inv_smul_mem]
          change (τ⁻¹ : Gal(Ω F / F)) x ∈ W ↔ x ∈ W
          simpa only [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] using (hpres (τ⁻¹ x)).symm
        let τ' : decompositionSubgroup F W := ⟨τ, hstab⟩
        refine ⟨τ', hπ, fun z ↦ ?_⟩
        have hl : l (τ' • z) = (⟨σ, hσ⟩ : decompositionSubgroup L Z) • l z :=
          Subtype.ext (hτσ (z : Ω F))
        change b (r₀ (l (τ' • z))) = g (b (r₀ (l z)))
        rw [hl, he₀]
        change b (res k L σ (r₀ (l z))) = _
        rw [hσr, hρ] }
  refine ⟨T, fun z hz ↦ ?_, rfl⟩
  have hres : residue Z (l z) ≠ 0 := fun h ↦ hz (by
    change b (r₀ (l z)) = 0
    rw [hz₀ _ h, map_zero])
  have hu : IsUnit (l z) :=
    (inferInstance : IsLocalHom (residue Z)).map_nonunit _ (isUnit_iff_ne_zero.mpr hres)
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
  have heq : (y : Ω L) = (e (z : Ω F))⁻¹ :=
    eq_inv_of_mul_eq_one_right (congrArg Subtype.val hy)
  change e ((z : Ω F)⁻¹) ∈ Z
  rw [map_inv₀, ← heq]
  exact y.property

/-- The residue mark obtained from a local rational point retains the pullback of its
prolongation as its domain. Draft Proposition 9.1 (`prop:pairtest`). -/
theorem exists_maximal_markedPlace_of_pullback
    {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    {R : Place k L} (hR : R.IsRational) {Z : ValuationSubring (Ω L)} (hZ : LiesOver k L Z R)
    (v : SAV.Place K) (e : Ω F →+* Ω L) (j : Gal(Ω L / L) →* Gal(Ω F / F))
    (hj : ∀ σ x, e (j σ x) = σ (e x))
    (ψ : Kbar K F →+* Kbar k L) (hψ : ∀ x : Kbar K F, e x = (ψ x : Ω L))
    (b : Kbar k L →+* AlgebraicClosure v.Completion)
    (hb : ∀ x, b (ψ (φ x)) = (v.lift K).top x)
    (ρ : SAV.GK v.Completion → GK k L)
    (hρ : ∀ g x, b (ρ g x) = g (b x))
    (ha : ∀ g : SAV.GK v.Completion, ∃ σ ∈ decompositionSubgroup L Z,
      (j σ : Pi1 K F) = f (φ.autCongr ((v.lift K).res g)) ∧ res k L σ = ρ g) :
    ∃ T : MarkedPlace φ f v, T.HasMaximalDomain ∧ T.W = Z.comap e := by
  refine exists_maximal_markedPlace_of_pointwise_pullback hR hZ v e ψ hψ b hb ρ hρ ?_
  intro g
  obtain ⟨σ, hσ, hπ, hσr⟩ := ha g
  exact ⟨σ, hσ, j σ, hj σ, hπ, hσr⟩

private theorem norm_le_one_iff_of_maps_unit_ball {A B : Type*} [NormedField A] [NormedField B]
    (j : A →+* B) (c : A) (hc : 0 < ‖c‖) (hjc : ‖j c‖ < 1)
    (h : ∀ a : A, ‖a‖ ≤ 1 → ‖j a‖ ≤ 1) (a : A) : ‖j a‖ ≤ 1 ↔ ‖a‖ ≤ 1 := by
  exact PartI.norm_le_one_iff_of_maps_unitBall j c hc hjc h a

private theorem norm_map_le_one_of_continuous_compact {A B : Type*}
    [NormedField A] [ProperSpace A] [NormedField B]
    (j : A →+* B) (hj : Continuous j) (a : A) (ha : ‖a‖ ≤ 1) : ‖j a‖ ≤ 1 := by
  obtain ⟨r, hr⟩ := ((isCompact_closedBall (0 : A) 1).image hj).isBounded.subset_ball (0 : B)
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt r h
  have hm : a ^ n ∈ Metric.closedBall (0 : A) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ha
  have hi := hr ⟨a ^ n, hm, rfl⟩
  rw [Metric.mem_ball, dist_zero_right, map_pow, norm_pow] at hi
  exact (not_lt_of_ge hn.le) hi

/-- The graph coming from the local point at the canonical prolongation retains the
domain of that point, and the canonical prolongation lies over the specified place of `K`.
Used for draft Lemma 8.2 (`lem:graph`). -/
theorem exists_isLocalMark_of_rational_domains_at_canonical
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (hmarks : HasMarkedPlaces φ f)
    (W : ValuationSubring (Ω F)) (p : Nat.Primes) [Fact p.val.Prime]
    (t : Kbar K F →+* Qpbar p)
    (hdom : ∀ G ∈ PartI.markedResidueGraphs φ f p, ∀ x ∈ PartI.geomField K F,
      x ∈ W ↔ ∃ z, (x, z) ∈ G) :
    ∃ V₀ : ValuationSubring (Kbar K F),
      V₀.comap (algebraMap K (Kbar K F)) =
        ((integers (Qpbar p)).comap t).comap (algebraMap K (Kbar K F)) ∧
      IsLocalMark f W V₀ := by
  classical
  obtain ⟨w, hw, β₁, hβ₁, htK⟩ :=
    PartI.exists_compatibleLocalEmbedding (algebraMap K (Kbar K F)) p t
  let v := SAV.Place.finite w
  let Kv := v.Completion
  let Av := AlgebraicClosure Kv
  obtain ⟨ι, hι, hfin⟩ := PartI.exists_padic_of_norm_lt_one p.val w hw
  let : Algebra ℚ_[p.val] Kv := ι.toAlgebra
  have : FiniteDimensional ℚ_[p.val] Kv := hfin
  have : ContinuousSMul ℚ_[p.val] Kv := continuousSMul_of_algebraMap _ _ hι
  have : IsAlgClosure ℚ_[p.val] Av :=
    ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ_[p.val] Kv Av⟩
  let β : Qpbar p ≃ₐ[ℚ_[p.val]] Av := IsAlgClosure.equiv ℚ_[p.val] (Qpbar p) Av
  let top := (v.lift K).top
  let t₀ : Kbar K F →+* Qpbar p :=
    β.symm.toRingHom.comp (top.toRingHom.comp φ.symm.toRingHom)
  let V₀ := (integers (Qpbar p)).comap t₀
  let j₀ := β.symm.toAlgHom.comp (IsScalarTower.toAlgHom ℚ_[p.val] Kv Av)
  let j₁ := β₁.comp (algebraMap Kv Av)
  have hc : 0 < ‖(p.val : Kv)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero)
  have hpq : ‖(p.val : Qpbar p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p.val] (Qpbar p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have hj₀ (a : Kv) : ‖j₀ a‖ ≤ 1 ↔ ‖a‖ ≤ 1 :=
    norm_le_one_iff_of_maps_unit_ball j₀.toRingHom p.val hc (by rw [map_natCast]; exact hpq)
      (norm_map_le_one_of_continuous_compact j₀.toRingHom
        j₀.toLinearMap.continuous_of_finiteDimensional) a
  have hj₁le (a : w.adicCompletion K) (ha : ‖a‖ ≤ 1) : ‖j₁ a‖ ≤ 1 :=
    mem_integers.mp (hβ₁ a (Valued.toNormedField.norm_le_one_iff.mp ha))
  have hj₁ (a : Kv) : ‖j₁ a‖ ≤ 1 ↔ ‖a‖ ≤ 1 :=
    norm_le_one_iff_of_maps_unit_ball j₁ p.val hc (by rw [map_natCast]; exact hpq) hj₁le a
  have ht₀K (a : K) : t₀ (algebraMap K (Kbar K F) a) = j₀ (algebraMap K Kv a) := by
    change β.symm (top (φ.symm (algebraMap K (Kbar K F) a))) = _
    rw [φ.symm.commutes, (v.lift K).comm]
    rfl
  have hvcomap : V₀.comap (algebraMap K (Kbar K F)) =
      ((integers (Qpbar p)).comap t).comap (algebraMap K (Kbar K F)) := by
    ext a
    change ‖t₀ (algebraMap K (Kbar K F) a)‖ ≤ 1 ↔ ‖t (algebraMap K (Kbar K F) a)‖ ≤ 1
    rw [ht₀K, hj₀, htK a]
    exact (hj₁ (algebraMap K Kv a)).symm
  let g' (g : SAV.GK v.Completion) : GQp p.val :=
    AlgEquiv.autCongr β.symm (g.restrictScalars ℚ_[p.val])
  have hg' (g : SAV.GK v.Completion) (x : Kbar K F) :
      t₀ (φ.autCongr ((v.lift K).res g) x) = g' g (t₀ x) := by
    change β.symm (top (φ.symm (φ ((v.lift K).res g (φ.symm x))))) =
      β.symm (g (β (β.symm (top (φ.symm x)))))
    rw [φ.symm_apply_apply, β.apply_symm_apply]
    exact congrArg β.symm ((v.lift K).res_spec g _)
  have hD (g : SAV.GK v.Completion) :
      φ.autCongr ((v.lift K).res g) ∈ decompositionSubgroup K V₀ := by
    refine MulAction.mem_stabilizer_iff.mpr ?_
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change ‖t₀ ((φ.autCongr ((v.lift K).res g))⁻¹ x)‖ ≤ 1 ↔ ‖t₀ x‖ ≤ 1
    rw [← map_inv, ← map_inv, hg', norm_gqp_apply]
  obtain ⟨k, hk, i, γ, hi, hγi, hγr, hγ⟩ := exists_decomposition_realization ⊤ V₀ p.val t₀ rfl
  rw [OpenSubgroup.toSubgroup_top, inf_top_eq] at hγr
  have : IsAlgClosure k (Qpbar p) := ⟨inferInstance, inferInstance⟩
  have hsurjF : Function.Surjective (pi1Res K F) := fun g ↦ by
    obtain ⟨σ, rfl⟩ := surjective_res_of_curve hF g
    exact ⟨(σ : Pi1 K F), rfl⟩
  have hH : (⊤ : OpenSubgroup (Pi1 K F)).toSubgroup.map (pi1Res K F) = ⊤ := by
    rw [OpenSubgroup.toSubgroup_top, Subgroup.map_top, MonoidHom.range_eq_top.mpr hsurjF]
  obtain ⟨M, hMγi, hMc, hMι, e, j, -, hj, hjι, hsurj, ψ, u, ρ, hψ, hu, hργ, huρ⟩ :=
    exists_local_cover_over_constants hF hg ⊤ hH _ p.val k (Qpbar p) i t₀ γ hi hγi hγr hγ
  let M' : LocalCurve (decompositionSubgroup K V₀) (pi1Res K F).ker :=
    { M with map_ker := by rw [M.map_ker, OpenSubgroup.toSubgroup_top, inf_top_eq] }
  have hMι' : (decompositionSubgroup K V₀).comap (pi1Res K F) ≤ M'.ι.toMonoidHom.range := by
    change _ ≤ M.ι.toMonoidHom.range
    rw [hMι, OpenSubgroup.toSubgroup_top, top_inf_eq]
  obtain ⟨R, r, hR, hr, hrf, -⟩ := hmarks V₀ M' hMc hsurj
  obtain ⟨Z, hZ, hZr⟩ := hr
  have : CharZero M'.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M'.p] M'.k).injective
  have hs (g : SAV.GK v.Completion) :
      ∃ s : Gal(Qpbar p / k), γ s = φ.autCongr ((v.lift K).res g) := by
    rw [← hγr] at hD
    exact hD g
  choose s hs using hs
  have hsg (g : SAV.GK v.Completion) (y : Qpbar p) : s g y = g' g y := by
    have h1 : (g' g)⁻¹ * (s g).restrictScalars ℚ_[p.val] = 1 := by
      refine eq_one_of_fixes_padicEmbedding t₀ _ fun x ↦ ?_
      rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
      change (g' g).symm (s g (t₀ x)) = t₀ x
      rw [← hγ, hs, hg', AlgEquiv.symm_apply_apply]
    have h2 := congrArg (fun σ : GQp p.val ↦ σ y) (inv_mul_eq_one.mp h1)
    exact h2.symm
  let b : Kbar M'.k M'.L →+* AlgebraicClosure v.Completion := β.toRingHom.comp u
  have hb (x : AlgebraicClosure K) : b (ψ (φ x)) = top x := by
    change β (u (ψ (φ x))) = top x
    rw [hu]
    change β (β.symm (top (φ.symm (φ x)))) = top x
    rw [β.apply_symm_apply, φ.symm_apply_apply]
  have hρ (g : SAV.GK v.Completion) (x : Kbar M'.k M'.L) : b (ρ (s g) x) = g (b x) := by
    change β (u (ρ (s g) x)) = g (β (u x))
    rw [huρ, hsg]
    change β (β.symm (g (β (u x)))) = _
    rw [β.apply_symm_apply]
  have ha (g : SAV.GK v.Completion) : ∃ σ ∈ decompositionSubgroup M'.L Z,
      (j σ : Pi1 K F) = f (φ.autCongr ((v.lift K).res g)) ∧
      res M'.k M'.L σ = ρ (s g) := by
    obtain ⟨σ, hσ, hπ⟩ := hZr (ρ (s g))
    refine ⟨σ, hσ, ?_, r.isSection _ σ hπ⟩
    rw [hjι, hπ]
    change M'.ι (r.toHom (ρ (s g))) = _
    rw [hrf]
    exact congrArg f ((hργ (s g)).trans (hs g))
  obtain ⟨T, hT, hTZ⟩ := exists_maximal_markedPlace_of_pullback hR hZ v e j hj ψ hψ b hb
    (fun g ↦ ρ (s g)) hρ ha
  have hG : PartI.twistedMarkedGraph T 1 β₁ ∈ PartI.markedResidueGraphs φ f p :=
    ⟨w, T, 1, β₁, hT, hβ₁, rfl⟩
  refine ⟨V₀, hvcomap, M', hMγi, hMc, hMι', e, j, hj, hjι, R, r, Z,
    hR, ⟨Z, hZ, hZr⟩, hrf, hZ, fun x hx ↦ ?_⟩
  have h := (hdom _ hG x hx).trans (PartI.exists_mem_twistedMarkedGraph_iff T 1 β₁ x)
  have h' := h.trans (and_iff_right hx)
  change (x ∈ W ↔ x ∈ T.W) at h'
  rw [hTZ, ValuationSubring.mem_comap] at h'
  exact h'.symm



/-- Conjugacy to the rational point modulo the geometric commutator identifies the
mark at a fixed prolongation. Use the actual rational local point supplied by
`HasMarkedPlaces` and compare it with the base-changed rational point. -/
theorem isLocalMark_of_rational_conj_mod_commutator
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (hmarks : HasMarkedPlaces φ f)
    {W : ValuationSubring (Ω F)} {P : Place K F} (hP : P.IsRational)
    (hWP : LiesOver K F W P) {t : GaloisSection K F}
    (htW : ∀ g, ∃ τ ∈ decompositionSubgroup F W, (τ : Pi1 K F) = t.toHom g)
    {V : ValuationSubring (Kbar K F)} (hV : Odd (ringChar (ResidueField V)))
    {a : Pi1 K F} (ha : a ∈ (pi1Res K F).ker)
    (h : ∀ g ∈ decompositionSubgroup K V, a * t.toHom g * a⁻¹ * (f g)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) :
    IsLocalMark f W V := by
  let H : OpenSubgroup (Pi1 K F) := ⊤
  have hsurjF : Function.Surjective (pi1Res K F) := fun g ↦ by
    obtain ⟨σ, rfl⟩ := surjective_res_of_curve hF g
    exact ⟨(σ : Pi1 K F), rfl⟩
  have hH : H.toSubgroup.map (pi1Res K F) = ⊤ := by
    change (⊤ : Subgroup (Pi1 K F)).map _ = _
    rw [Subgroup.map_top, MonoidHom.range_eq_top.mpr hsurjF]
  obtain ⟨M₀, hγi, hγ, hι₀, e, j, hbase, he, hj⟩ :=
    exists_local_cover_comparison hF hg H hH hV ⊤
  let M : LocalCurve (decompositionSubgroup K V) (pi1Res K F).ker :=
    { M₀ with
      range_γ := by rw [M₀.range_γ, OpenSubgroup.toSubgroup_top, inf_top_eq]
      map_ker := by rw [M₀.map_ker, show H.toSubgroup = ⊤ from rfl, inf_top_eq] }
  have hι : M.ι.toMonoidHom.range = (decompositionSubgroup K V).comap (pi1Res K F) := by
    change M₀.ι.toMonoidHom.range = _
    rw [hι₀, show H.toSubgroup = ⊤ from rfl, OpenSubgroup.toSubgroup_top, inf_top_eq, top_inf_eq]
  have : CharZero M.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M.p] M.k).injective
  have hsurj : Function.Surjective (pi1Res M.k M.L) := fun g ↦ by
    obtain ⟨σ, rfl⟩ := surjective_res_of_curve M.curve g
    exact ⟨(σ : Pi1 M.k M.L), rfl⟩
  obtain ⟨S, v, hS, hv, hvf, -⟩ := hmarks V M hγ hsurj
  have hfix (σ : Gal(Ω M.L / M.L)) : ∃ τ : Gal(Ω F / F),
      (τ : Pi1 K F) ∈ H ∧ res K F τ = res K F (j σ) ∧ τ • W = W := by
    obtain ⟨τ, hτ, hr⟩ := exists_mem_decompositionSubgroup_res_eq hP hWP (res K F (j σ))
    exact ⟨τ, Subgroup.mem_top _, hr, MulAction.mem_stabilizer_iff.mp hτ⟩
  obtain ⟨R, Z, hR, hZR, hZW⟩ := exists_rational_place_of_invariant_prolongation
    hF H M e j he hbase (fun _ ↦ Subgroup.mem_top _) hP hWP hfix
  let g : GK M.k M.L →ₜ* Pi1 K F := t.toHom.comp ⟨M.γ, hγ⟩
  have hmem (x : GK M.k M.L) : g x ∈ M.ι.toMonoidHom.range := by
    rw [hι]
    change pi1Res K F (t.toHom (M.γ x)) ∈ decompositionSubgroup K V
    rw [t.pi1Res_apply]
    exact M.range_γ.le ⟨x, rfl⟩
  obtain ⟨u, hu, hut⟩ := M.exists_pointSection_lift hγi g hmem
    (fun x ↦ t.pi1Res_apply (M.γ x)) hR hZR fun σ hσ ↦ by
      have hcomap : (σ • Z).comap e = j σ • W := by
        rw [← hZW]
        ext x
        simp only [ValuationSubring.mem_comap, mem_pointwise_smul_iff_inv_smul_mem,
          AlgEquiv.smul_def, ← he, map_inv]
      have hσW : j σ ∈ decompositionSubgroup F W := by
        refine MulAction.mem_stabilizer_iff.mpr ?_
        rw [← hcomap, MulAction.mem_stabilizer_iff.mp hσ, hZW]
      rw [← hj σ]
      exact (pointSection_eq_of_mem_decomposition hP hWP htW hσW).trans
        (congrArg t.toHom (M.res_restrict_eq j hj σ))
  have hRS : R = S := M.eq_of_conj_mod_commutator hR hS hu hv ha fun x ↦ by
    rw [hut x, hvf x]
    exact h (M.γ x) (M.range_γ.le ⟨x, rfl⟩)
  subst S
  exact ⟨M, hγi, hγ, hι.ge, e, j, he, hj, R, v, Z, hR, hv, hvf, hZR,
    fun x _ ↦ by rw [← ValuationSubring.mem_comap, hZW]⟩

/-- Domain equality at the finite prime suffices at every prolongation above a place
of `K`. Identify one canonical prolongation with the rational point, then transport its
conjugator in the geometric abelianization. Draft Lemma 8.2 (`lem:graph`). -/
theorem isLocalMark_of_rational_domains_of_padicEmbedding
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (hmarks : HasMarkedPlaces φ f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (W : ValuationSubring (Ω F)) (P : Place K F) (hP : P.IsRational) (hWP : LiesOver K F W P)
    (V : ValuationSubring (Kbar K F)) (p : Nat.Primes) [Fact p.val.Prime]
    (hV : Odd (ringChar (ResidueField V)))
    (t : Kbar K F →+* Qpbar p) (ht : V = (integers (Qpbar p)).comap t)
    (hdom : ∀ G ∈ PartI.markedResidueGraphs φ f p, ∀ x ∈ PartI.geomField K F,
      x ∈ W ↔ ∃ z, (x, z) ∈ G) : IsLocalMark f W V := by
  obtain ⟨V₀, hV₀, hmark⟩ :=
    exists_isLocalMark_of_rational_domains_at_canonical hF hg hmarks W p t hdom
  rw [← ht] at hV₀
  obtain ⟨γ, hγ⟩ := exists_smul_eq_of_eq_comap V₀ V hV₀
  obtain ⟨u, hu⟩ := exists_pointSection_of_liesOver hP hWP
  obtain ⟨M, hγi, hγc, hι, e, j, he, hj, R, v, Z, hR, hv, hvf, hZ, hagree⟩ := hmark
  have hs : HasSameLocalMark f P V₀ := hasSameLocalMark_of_mark_eq hP hWP M hγi hγc hι
    e j he hj hR hv hvf hZ fun a ↦
      hagree _ ((le_sup_right : (algebraMap F (Ω F)).fieldRange ≤ PartI.geomField K F)
        (RingHom.mem_fieldRange.mpr ⟨a, rfl⟩))
  obtain ⟨b, hb, hb'⟩ := hs.exists_conj hP ⟨W, hWP, hu⟩
  obtain ⟨a, ha, ha'⟩ := transport_conjugator f hres hab hb hb' γ
  rw [hγ] at ha'
  exact isLocalMark_of_rational_conj_mod_commutator hF hg hmarks hP hWP hu hV ha ha'

end RationalDomain

/-- **Simultaneous avoidance for integral Tate classes** (draft Lemma 8.1,
`lem:avoid`). Work over the common field of definition and take for `A` the product
of the targets. If the field is Galois over the rationals, local degree one gives
complete splitting. For Criterion 6.1 we only need one embedding at one such prime. -/
theorem exists_split_avoiding_tateTests [NumberField K] (ci : ClassicalInputs)
    (A : SAV.AbVar K) {ι : Type} [Finite ι] (C : ι → PartI.TateTest A)
    (P : Nat.Primes → Prop) (hP : ∀ᶠ p in cofinite, P p) :
    ∃ p : Nat.Primes, P p ∧ Odd p.val ∧ ∃ j : Kbar K K →+* Qpbar p,
      (∀ a : K, ∃ t : ℚ_[p.val], j (algebraMap K (Kbar K K) a) =
        algebraMap ℚ_[p.val] (Qpbar p) t) ∧
      ∀ i, ¬ (C i).LocalZero ((integers (Qpbar p)).comap j) := by
  obtain ⟨T, hfix, hc⟩ := exists_tateTest_coordinates ci A
  choose B hB using fun i ↦ hc (C i)
  obtain ⟨p, hp, ho, j, hj, h⟩ := PartI.AdicSystem.exists_avoiding_localZeros B P hP hfix
  exact ⟨p, hp, ho, j, hj, fun i hzero ↦ h i (hB i _ hzero)⟩

section MarkedExtensions

open scoped Pointwise
attribute [local instance] PartI.MarkedConstantExtension.field PartI.MarkedConstantExtension.algebra

section
variable {L E : Type} [Field L] [Field E] [Algebra L E]

/-- At a rational place the conjugating automorphism between two prolongations
can be chosen to act trivially on the algebraic constants. -/
theorem exists_smul_eq_of_rational_liesOver [CharZero L] {P : Place L E}
    (hP : P.IsRational) {W W' : ValuationSubring (Ω E)}
    (hW : LiesOver L E W P) (hW' : LiesOver L E W' P) :
    ∃ σ : Gal(Ω E / E), σ • W = W' ∧ res L E σ = 1 := by
  obtain ⟨ρ, hρ⟩ := exists_smul_eq_of_liesOver_of_charZero hW hW'
  obtain ⟨τ, hτ, hτres⟩ :=
    exists_mem_decompositionSubgroup_res_eq_of_charZero hP hW (res L E ρ)⁻¹
  refine ⟨ρ * τ, ?_, ?_⟩
  · rw [mul_smul, MulAction.mem_stabilizer_iff.mp hτ, hρ]
  · rw [map_mul, hτres, mul_inv_cancel]

namespace PartI

/-- An automorphism over the function field that fixes the algebraic constants
fixes their compositum. -/
theorem fixes_geomField_of_res_eq_one {σ : Gal(Ω E / E)} (hσ : res L E σ = 1) :
    ∀ x ∈ geomField L E, σ x = x := by
  have hle : geomField L E ≤ σ.toRingHom.eqLocusField (RingHom.id (Ω E)) := by
    refine sup_le ?_ ?_
    · intro x hx
      let c : Kbar L E := ⟨x, hx⟩
      change σ (c : Ω E) = c
      rw [← res_apply_coe L E σ c, hσ]
      rfl
    · rintro _ ⟨a, rfl⟩
      exact σ.commutes a
  exact fun _ hx ↦ hle hx

/-- Two prolongations of one rational place have the same domain on the
geometric function field, as needed in draft §8, Lemma 8.2 (`lem:graph`). -/
theorem mem_iff_mem_of_rational_liesOver [CharZero L] {P : Place L E}
    (hP : P.IsRational) {W W' : ValuationSubring (Ω E)}
    (hW : LiesOver L E W P) (hW' : LiesOver L E W' P) :
    ∀ x ∈ geomField L E, x ∈ W ↔ x ∈ W' := by
  obtain ⟨σ, hσW, hσ⟩ := exists_smul_eq_of_rational_liesOver hP hW' hW
  have hσinv : res L E σ⁻¹ = 1 := by rw [map_inv, hσ, inv_one]
  intro x hx
  rw [← hσW, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def,
    fixes_geomField_of_res_eq_one hσinv x hx]

end PartI
end

namespace PartI

section
variable {K F L : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [Field L] [CharZero L]

/-- Restrict the given continuous abelian section representative to the
marked factor over the coefficient field. Draft §8, `lem:graph`. -/
theorem exists_marked_section_extension (hF : IsCurveFunctionField K F)
    (jK : K →+* L) (i : L →+* Kbar K F)
    (hi : ∀ a : K, i (jK a) = algebraMap K (Kbar K F) a)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) :
    ∃ B : MarkedConstantExtension i, ∃ fL : GK L B.fieldType → Pi1 L B.fieldType,
      Continuous fL ∧ (∀ g, pi1Res L B.fieldType (fL g) = g) ∧
        (∀ g h, fL (g * h) * (fL g * fL h)⁻¹ ∈
          (⁅(pi1Res L B.fieldType).ker, (pi1Res L B.fieldType).ker⁆ :
            Subgroup (Pi1 L B.fieldType)).topologicalClosure) ∧
        ∀ g, B.ι (fL g) = f (B.γ g) := by
  obtain ⟨B⟩ := exists_markedConstantExtension hF jK i hi
  exact ⟨B, exists_abelian_section_lift B.γ B.γ_injective B.γ_continuous B.ι B.ι_injective
    B.ι_commutes B.ι_geometric B.ι_range f hcont hres hab⟩

end

section
variable {K F L : Type} [Field K] [Field F] [Algebra K F] [Field L]

/-- For the rational point in draft §8, `lem:graph`, one checks its geometric
domain by checking that the pulled back valuation lies over the same rational
place of the coefficient-extended function field. -/
theorem MarkedConstantExtension.mem_domain_iff [CharZero L] {j : L →+* Kbar K F}
    (B : MarkedConstantExtension j) (W W' : ValuationSubring (Ω F))
    {P : Place L B.fieldType} (hP : P.IsRational)
    (hW : LiesOver L B.fieldType (W.comap B.e.symm.toRingHom) P) :
    (∀ x ∈ geomField K F, x ∈ W ↔ x ∈ W') ↔
      LiesOver L B.fieldType (W'.comap B.e.symm.toRingHom) P := by
  constructor
  · intro h a
    have hm : B.e.symm (algebraMap B.fieldType (Ω B.fieldType) a) ∈ geomField K F := by
      rw [← B.geomField_map_symm]
      have hbase : (algebraMap B.fieldType (Ω B.fieldType)).fieldRange ≤
          geomField L B.fieldType := le_sup_right
      exact ⟨_, hbase ⟨a, rfl⟩, rfl⟩
    exact (h _ hm).symm.trans (hW a)
  · intro h x hx
    rw [← B.geomField_map_symm] at hx
    obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.mp hx
    exact mem_iff_mem_of_rational_liesOver hP hW h y hy

/-- The rational place construction also applies to the conjugate coefficient
embedding at a point defined over the original common Galois field. -/
theorem MarkedConstantExtension.exists_rational_place_twist [NumberField K] [NumberField L]
    [IsGalois ℚ L] (i : L →+* Kbar K F) (τ : RingAut (Kbar K F))
    (B : MarkedConstantExtension (τ.symm.toRingHom.comp i))
    (W : ValuationSubring (Ω F)) (hW : PointDefinedOver W i) :
    ∃ P : Place L B.fieldType, P.IsRational ∧
      LiesOver L B.fieldType (W.comap B.e.symm.toRingHom) P :=
  B.exists_rational_place W (pointDefinedOver_twist i τ W hW)

end

section
open Filter IsDedekindDomain _root_.ValuationSubring IsLocalRing
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar GQp integers norm_gqp_apply)
open scoped _root_.NumberField Pointwise Topology

attribute [local instance] MarkedPlace.alg MarkedPlace.tower
attribute [local instance] LocalCurve.prime LocalCurve.fieldK LocalCurve.algebraK
  LocalCurve.finiteK LocalCurve.fieldL LocalCurve.algebraL
attribute [local instance] MarkedConstantExtension.field MarkedConstantExtension.algebra

variable {K F L : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
  [Field L] [NumberField L]

set_option maxHeartbeats 400000 in
/-- Each finite place of the coefficient field has a residue mark for the lifted
section representative, with the specified identification of its algebraic constants.
The domain is the full valuation ring pulled back from the local point.
This is the local comparison for the constant extension in draft §8, `lem:graph`. -/
theorem MarkedConstantExtension.exists_maximal_markedPlace
    {i : L →+* Kbar K F} (B : MarkedConstantExtension i)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    (hmarks : HasMarkedPlaces φ f) (fL : GK L B.fieldType → Pi1 L B.fieldType)
    (hfL : ∀ g, B.ι (fL g) = f (B.γ g))
    (φL : AlgebraicClosure L ≃ₐ[L] Kbar L B.fieldType) (w : HeightOneSpectrum (𝓞 L)) :
    ∃ T : MarkedPlace φL fL (SAV.Place.finite w), T.HasMaximalDomain := by
  classical
  let v := SAV.Place.finite w
  obtain ⟨p, _, ι, -, halg⟩ := exists_padic_completion w
  let Kv := v.Completion
  let Av := AlgebraicClosure Kv
  let : Algebra ℚ_[p] Kv := ι.toAlgebra
  have : Algebra.IsAlgebraic ℚ_[p] Kv := halg
  have : IsAlgClosure ℚ_[p] Av := ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ_[p] Kv Av⟩
  let β : Qpbar p ≃ₐ[ℚ_[p]] Av := IsAlgClosure.equiv ℚ_[p] (Qpbar p) Av
  let top := (v.lift L).top
  let t : Kbar K F →+* Qpbar p :=
    β.symm.toRingHom.comp (top.toRingHom.comp (φL.symm.toRingHom.comp B.w.toRingHom))
  let V := (integers (Qpbar p)).comap t
  let gL (g : SAV.GK v.Completion) : GK L B.fieldType :=
    φL.autCongr ((v.lift L).res g)
  let g' (g : SAV.GK v.Completion) : GQp p :=
    AlgEquiv.autCongr β.symm (g.restrictScalars ℚ_[p])
  have hg' (g : SAV.GK v.Completion) (x : Kbar K F) :
      t (B.γ (gL g) x) = g' g (t x) := by
    change β.symm (top (φL.symm (B.w (B.γ (gL g) x)))) =
      β.symm (g (β (β.symm (top (φL.symm (B.w x))))))
    rw [B.γ_apply, β.apply_symm_apply]
    change β.symm (top (φL.symm (φL ((v.lift L).res g (φL.symm (B.w x)))))) = _
    rw [φL.symm_apply_apply]
    exact congrArg β.symm ((v.lift L).res_spec g _)
  have hD (g : SAV.GK v.Completion) : B.γ (gL g) ∈ decompositionSubgroup K V := by
    refine MulAction.mem_stabilizer_iff.mpr ?_
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change ‖t ((B.γ (φL.autCongr ((v.lift L).res g)))⁻¹ x)‖ ≤ 1 ↔ ‖t x‖ ≤ 1
    rw [← map_inv, ← map_inv, ← map_inv, hg', norm_gqp_apply]
  obtain ⟨k, hk, jK, γ, hi, hγi, hγr, hγ⟩ := exists_decomposition_realization ⊤ V p t rfl
  rw [OpenSubgroup.toSubgroup_top, inf_top_eq] at hγr
  have : IsAlgClosure k (Qpbar p) := ⟨inferInstance, inferInstance⟩
  have hsurjF : Function.Surjective (pi1Res K F) := fun g ↦ by
    obtain ⟨σ, rfl⟩ := surjective_res_of_curve hF g
    exact ⟨(σ : Pi1 K F), rfl⟩
  have hH : (⊤ : OpenSubgroup (Pi1 K F)).toSubgroup.map (pi1Res K F) = ⊤ := by
    rw [OpenSubgroup.toSubgroup_top, Subgroup.map_top, MonoidHom.range_eq_top.mpr hsurjF]
  obtain ⟨M, -, hMc, -, eK, jKgal, -, hjK, hιjK, hsurj, ψ, u, ρ, hψ, hu, hργ, huρ⟩ :=
    exists_local_cover_over_constants hF hg ⊤ hH _ p k (Qpbar p) jK t γ hi hγi hγr hγ
  let M' : LocalCurve (decompositionSubgroup K V) (pi1Res K F).ker :=
    { M with map_ker := by rw [M.map_ker, OpenSubgroup.toSubgroup_top, inf_top_eq] }
  obtain ⟨R, r, hR, hr, hrf, -⟩ := hmarks V M' hMc hsurj
  obtain ⟨Z, hZ, hdecomp⟩ := hr
  have : CharZero M'.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M'.p] M'.k).injective
  have hs (g : SAV.GK v.Completion) : ∃ s : Gal(Qpbar p / k), γ s = B.γ (gL g) := by
    rw [← hγr] at hD
    exact hD g
  choose s hs using hs
  have hsg (g : SAV.GK v.Completion) (y : Qpbar p) : s g y = g' g y := by
    have h1 : (g' g)⁻¹ * (s g).restrictScalars ℚ_[p] = 1 := by
      refine eq_one_of_fixes_padicEmbedding t _ fun x ↦ ?_
      rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
      change (g' g).symm (s g (t x)) = t x
      rw [← hγ, hs, hg', AlgEquiv.symm_apply_apply]
    have h2 := congrArg (fun σ : GQp p ↦ σ y) (inv_mul_eq_one.mp h1)
    exact h2.symm
  let eL := eK.comp B.e.symm.toRingHom
  let ψL := ψ.comp B.w.symm.toRingHom
  let b : Kbar M'.k M'.L →+* AlgebraicClosure v.Completion := β.toRingHom.comp u
  have heψ (a : Kbar L B.fieldType) : eL a = (ψL a : Ω M'.L) := by
    have h : B.e.symm (a : Ω B.fieldType) = (B.w.symm a : Ω F) :=
      B.e.injective (by rw [B.e.apply_symm_apply, B.e_constants, B.w.apply_symm_apply])
    change eK (B.e.symm (a : Ω B.fieldType)) = (ψ (B.w.symm a) : Ω M'.L)
    rw [h, hψ]
  have hb (a : AlgebraicClosure L) : b (ψL (φL a)) = top a := by
    change β (u (ψ (B.w.symm (φL a)))) = top a
    rw [hu]
    change β (β.symm (top (φL.symm (B.w (B.w.symm (φL a)))))) = _
    rw [β.apply_symm_apply, B.w.apply_symm_apply, φL.symm_apply_apply]
  have hρb (g : SAV.GK v.Completion) (x : Kbar M'.k M'.L) :
      b (ρ (s g) x) = g (b x) := by
    change β (u (ρ (s g) x)) = g (β (u x))
    rw [huρ, hsg]
    change β (β.symm (g (β (u x)))) = _
    rw [β.apply_symm_apply]
  have ha (g : SAV.GK v.Completion) :
      ∃ (σ : Gal(Ω M'.L / M'.L)), σ ∈ decompositionSubgroup M'.L Z ∧
        ∃ τ : Gal(Ω B.fieldType / B.fieldType),
          (∀ x, eL (τ x) = σ (eL x)) ∧ (τ : Pi1 L B.fieldType) = fL (gL g) ∧
            res M'.k M'.L σ = ρ (s g) := by
    obtain ⟨σ, hσ, hσπ⟩ := hdecomp (ρ (s g))
    have hπ : (jKgal σ : Pi1 K F) = f (B.γ (gL g)) := by
      rw [hιjK, hσπ]
      change M'.ι (r.toHom (ρ (s g))) = _
      rw [hrf]
      exact congrArg f ((hργ (s g)).trans (hs g))
    have hconst : res K F (jKgal σ) = B.γ (gL g) := by
      change pi1Res K F (jKgal σ : Pi1 K F) = _
      rw [hιjK, hσπ]
      change pi1Res K F (M'.ι (r.toHom (ρ (s g)))) = _
      rw [M'.commutes, r.pi1Res_apply]
      exact (hργ (s g)).trans (hs g)
    have hjm : jKgal σ ∈ B.j.range := by
      rw [B.j_range]
      exact ⟨gL g, hconst.symm⟩
    obtain ⟨τ, hτ⟩ := hjm
    have hτπ : (τ : Pi1 L B.fieldType) = fL (gL g) := by
      apply B.ι_injective
      rw [← B.ι_apply, hτ, hfL, hπ]
    refine ⟨σ, hσ, τ, fun x ↦ ?_, hτπ, ?_⟩
    · have hτx : B.e.symm (τ x) = jKgal σ (B.e.symm x) := B.e.injective (by
        rw [← hτ, B.j_apply, B.e.apply_symm_apply, B.e.apply_symm_apply])
      change eK (B.e.symm (τ x)) = σ (eK (B.e.symm x))
      rw [hτx, hjK]
    · exact r.isSection _ σ hσπ
  obtain ⟨T, hT, -⟩ := exists_maximal_markedPlace_of_pointwise_pullback (φ := φL) (f := fL)
    hR hZ v eL ψL heψ b hb (fun g ↦ ρ (s g)) hρb ha
  exact ⟨T, hT⟩

end

open IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar)
open scoped _root_.NumberField

namespace MarkedMap
attribute [local instance] MarkedMap.field MarkedMap.alg MarkedPlace.alg MarkedPlace.tower

variable {L : Type} [Field L] [NumberField L] {A : SAV.AbVar L} (B : MarkedMap A)

/-- The constant map with value the identity of the target, on the same marked factor and
with the same section. It is the second side of a point condition in draft §8 (proof of
Lemma 8.2, `lem:graph`). -/
noncomputable abbrev withZero : MarkedMap A where
  F := B.F
  field := B.field
  alg := B.alg
  φ := B.φ
  f := B.f
  cont := B.cont
  res := B.res
  ab := B.ab
  a := 0

omit [NumberField L] in
/-- The constant map has generic value zero. -/
theorem withZero_generic : B.withZero.generic = 0 :=
  map_zero (A.map (IsScalarTower.toAlgHom L B.F (Ω B.F)))

/-- The constant map takes the value zero at every mark of its factor. -/
theorem withZero_hasValue {w : HeightOneSpectrum (𝓞 L)}
    (Z : MarkedPlace B.φ B.f (SAV.Place.finite w)) : B.withZero.HasValue w 0 := by
  refine ⟨Z, ?_⟩
  rw [withZero_generic, map_zero, map_zero]

/-- Wherever a marked map has a local value, the constant map zero on the same marks has
the value zero (draft §8, `lem:graph`). -/
theorem HasValue.withZero {M : MarkedMap A} {w : HeightOneSpectrum (𝓞 L)}
    {x : A.Point (SAV.Place.finite w).Completion} (h : M.HasValue w x) :
    M.withZero.HasValue w 0 := by
  obtain ⟨Z, -⟩ := h
  exact M.withZero_hasValue Z

/-- Specializing a map defined on the marked factor gives a rational local
value. Its vanishing can be checked in the algebraic closure. -/
theorem exists_value_iff_reduce_zero {w : HeightOneSpectrum (𝓞 L)}
    (Z : MarkedPlace B.φ B.f (SAV.Place.finite w)) :
    ∃ x, B.HasValue w x ∧ (x = 0 ↔ PointKummer.reduce A Z.r B.generic = 0) := by
  let v := SAV.Place.finite w
  have h : ∃ y : A.Point v.Completion,
      PointKummer.reduce A Z.r B.generic = A.toGeom v.Completion y := by
    refine PointKummer.exists_reduce_eq_toGeom A v Z.r B.generic fun g ↦ ?_
    obtain ⟨τ, -, hτ⟩ := Z.equivariant g
    refine ⟨τ, ?_, hτ⟩
    unfold generic
    rw [← A.map_comp]
    have eq : (τ.val.toAlgHom.restrictScalars L).comp
        (IsScalarTower.toAlgHom L B.F (Ω B.F)) =
        IsScalarTower.toAlgHom L B.F (Ω B.F) := by
      ext a
      exact τ.val.commutes a
    rw [eq]
  obtain ⟨x, hx⟩ := h
  refine ⟨x, ⟨Z, hx⟩, ?_⟩
  rw [hx]
  exact ⟨fun h ↦ h ▸ map_zero _, fun h ↦
    A.map_injective (IsScalarTower.toAlgHom L v.Completion (AlgebraicClosure v.Completion))
      (h.trans (map_zero (A.toGeom v.Completion)).symm)⟩

end MarkedMap


end PartI

end MarkedExtensions

namespace PartI

open TopologicalSpace

/-- A pointed level as used in (6.1), with its Abel value and local specializations.
After the descent of Lemma 8.2 the level is pulled back to the original field. -/
structure MarkedLevel [NumberField K] (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (f : GK K F → Pi1 K F) where
  /-- Arithmetic subgroup of the cover. -/
  U : OpenSubgroup (Pi1 K F)
  /-- The cover is pointed by the given section. -/
  pointed : ∀ g, f g ∈ U
  /-- Geometric normality. -/
  normal : (U.toSubgroup ⊓ (pi1Res K F).ker).Normal
  /-- The geometric cover is abelian. -/
  abelian : (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤
    U.toSubgroup
  /-- Target of the Abel map. -/
  J : SAV.AbVar K
  /-- Generic value of the map on the cover. -/
  a : J.Point (Ω F)
  /-- The generic value is defined over the function field of the cover. -/
  fixed : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U → J.map (σ.toAlgHom.restrictScalars K) a = a
  /-- Values at the local lifts of the marks. -/
  y : ∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion
  /-- The local values come from the same generic point. -/
  specializes : ∀ w, let v := SAV.Place.finite w
    ∃ Z : MarkedPlace φ f v, PointKummer.reduce J Z.r a = J.toGeom v.Completion (y w)

/-- Base tuples at odd split primes passing the simultaneous test at level `n`.
The set `T p` records the tuples over all split embeddings at `p`. -/
def testedTuples [NumberField K] {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} {X : Type}
    (T : Nat.Primes → Set X) (C : ℕ → MarkedLevel φ f) (n : ℕ) : Set X :=
  {x | ∃ p : Nat.Primes, Odd p.val ∧ JointLogTest (C n).J (C n).y p.val ∧ x ∈ T p}

/-- On each finite list of exceptional loci from Theorem 7.5, realize the
point or graph containing each locus by a pair of marked maps over a common
field. At each split place the same base tuple works for the whole list.
The unequal values witness that none of the chosen conditions holds
identically on the permitted marks (Lemma 8.2). -/
def RealizesExceptions {X : Type} (T : Nat.Primes → Set X) (Exc : Set (Set X)) : Prop :=
  ∀ C : Finset (Set X), (↑C ⊆ Exc) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (A : SAV.AbVar L) (B D : C → MarkedMap A),
      (∀ i, ∃ w x y, (B i).HasValue w x ∧ (D i).HasValue w y ∧ x ≠ y) ∧
      ∀ᶠ p : Nat.Primes in cofinite, Odd p.val →
        ∀ w : HeightOneSpectrum (𝓞 L), ‖(p.val : (SAV.Place.finite w).Completion)‖ < 1 →
          Nonempty ((SAV.Place.finite w).Completion ≃+* ℚ_[p.val]) →
            ∃ x ∈ T p, ∀ i : C, x ∈ i.val → ∃ z, (B i).HasValue w z ∧ (D i).HasValue w z

section

variable [NumberField K] (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (f : GK K F → Pi1 K F)

/-- An odd place witnessing failure of the point condition, or an odd
prime where the graph fails to permute the family of marked values. -/
def MarkCondition.Separated : MarkCondition K F → Prop
  | .point _ W => (∀ c : Kbar K F, (c : Ω F) ∈ W) ∧ (∃ a : F, algebraMap F (Ω F) a ∉ W) ∧
      ∃ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) ∧
        ¬ IsLocalMark f W V
  | .graph _ σ => (∀ x, x ∈ geomField K F ↔ σ x ∈ geomField K F) ∧
      ∃ (p : Nat.Primes) (_ : Odd p.val) (G : Set (Ω F × Qpbar p)),
        ¬ (G ∈ markedResidueGraphs φ f p ↔ (Prod.map σ id) ⁻¹' G ∈ markedResidueGraphs φ f p)

/-- After passing to the fixed field, no graph between distinct coordinates
can preserve the marks everywhere (draft Lemma 8.2, `lem:graph`). -/
theorem MarkCondition.separated_of_allowed
    (hne : ∀ W : ValuationSubring (Ω F), (∀ c : Kbar K F, (c : Ω F) ∈ W) →
      (∃ a : F, algebraMap F (Ω F) a ∉ W) →
        ∃ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) ∧
          ¬ IsLocalMark f W V)
    (D : MarkCondition K F) (hD : D.Allowed (fixedConstantsField K (markGraphSubgroup φ f))) :
    D.Separated φ f := by
  cases D with
  | point τ W => exact ⟨hD.1, hD.2, hne W hD.1 hD.2⟩
  | graph τ σ =>
    obtain ⟨hC, a, ha, hmove⟩ := hD
    refine ⟨hC, ?_⟩
    by_contra hf
    apply hmove
    refine (mem_fixedConstantsField_iff K _ a).mp ha σ ⟨hC, ?_⟩
    intro p hp ho G
    exact of_not_not fun h ↦ hf ⟨⟨p, hp.out⟩, ho, G, h⟩

end

section

variable [NumberField K]

/-- Exceptional loci in the product of the conjugate curves at the fixed
field of the marked subgroup. For each odd split embedding one tuple
works for all the loci (draft Theorem 7.5 and Lemma 8.2). -/
def HasExceptionalConditions (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (f : GK K F → Pi1 K F) {X : Type} (T : Nat.Primes → Set X) (Exc : Set (Set X)) : Prop :=
  ∃ D : Exc → MarkCondition K F,
    (∀ i, (D i).Allowed (fixedConstantsField K (markGraphSubgroup φ f))) ∧
    ∀ᶠ p : Nat.Primes in cofinite, Odd p.val → ∀ e : Kbar K F →+* Qpbar p,
      SplitsConjugates p e → ∀ t : MarkedTuple φ f p e,
        ∃ x ∈ T p, ∀ i : Exc, x ∈ i.val → t.Satisfies (D i)

section

variable (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (f : GK K F → Pi1 K F)

/-- An unequal pair for a graph can always be witnessed over one embedding
of the algebraic constants, in either direction of the failed comparison. -/
theorem exists_graph_comparison_of_separated
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (hmarks : HasMarkedPlaces φ f)
    (τ : RingAut (Kbar K F)) (σ : RingAut (Ω F))
    (hD : (MarkCondition.graph τ σ).Separated φ f) :
    ∃ (p : Nat.Primes) (_ : Odd p.val) (e : Kbar K F →+* Qpbar p),
      (MarkCondition.graph τ σ).Comparison φ f p e False := by
  obtain ⟨_, p, hp, G, hG⟩ := hD
  have hmax (v : HeightOneSpectrum (𝓞 K)) :
      ∃ Z : MarkedPlace φ f (SAV.Place.finite v), Z.HasMaximalDomain := by
    obtain ⟨Z⟩ := hmarks.nonempty_markedPlace hF hg v
    exact Z.exists_maximalDomain
  have haligned (j : Kbar K F →+* Qpbar p) : ∃ H ∈ markedResidueGraphs φ f p,
      ∀ a : Kbar K F, ((a : Ω F), j a) ∈ H := by
    obtain ⟨w, -, β, hβ, he⟩ := exists_compatibleLocalEmbedding (algebraMap K (Kbar K F)) p j
    exact exists_aligned_markedResidueGraph_of_local_embedding hF φ f hmax p j w β hβ
      fun a ↦ (he a).symm
  obtain ⟨e, G₁, H, hg, hh, he, he', hne⟩ :=
    exists_distinct_markedGraphs_of_graph_failure τ σ hG haligned
  exact ⟨p, hp, e, G₁, hg, H, hh, he, he', iff_of_false id hne⟩


/-- For a fixed coordinate, if no odd comparison separates the marks from
a geometric point, all Galois twists have the same domain there. The
point is therefore rational (draft Lemma 8.2, second paragraph). -/
theorem exists_point_comparison_of_separated
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (hmarks : HasMarkedPlaces φ f)
    (τ : RingAut (Kbar K F)) (W : ValuationSubring (Ω F))
    (hD : (MarkCondition.point τ W).Separated φ f)
    (hrat : ∀ (P : Place K F), P.IsRational → LiesOver K F W P →
      ∀ (V : ValuationSubring (Kbar K F)) (p : Nat.Primes),
      Odd p.val → ringChar (IsLocalRing.ResidueField V) = p.val →
      (∀ G ∈ markedResidueGraphs φ f p, ∀ x ∈ geomField K F,
        x ∈ W ↔ ∃ z, (x, z) ∈ G) → IsLocalMark f W V) :
    ∃ (p : Nat.Primes) (_ : Odd p.val) (e : Kbar K F →+* Qpbar p),
      (MarkCondition.point τ W).Comparison φ f p e False := by
  obtain ⟨hc, hproper, V, hV, hne⟩ := hD
  let p : Nat.Primes := ⟨ringChar (IsLocalRing.ResidueField V),
    (CharP.char_is_prime_or_zero (IsLocalRing.ResidueField V) _).resolve_right
      (by obtain ⟨k, hk⟩ := hV; omega)⟩
  have hp : Odd p.val := hV
  have : Fact p.val.Prime := ⟨p.property⟩
  by_contra hn
  have hall (G) (hG : G ∈ markedResidueGraphs φ f p) :
      ∀ x ∈ geomField K F, x ∈ W ↔ ∃ z, (x, z) ∈ G := by
    obtain ⟨j, hj⟩ := exists_constants_of_mem_markedResidueGraphs hG
    let e := j.comp τ.symm.toRingHom
    have he (a : Kbar K F) : ((a : Ω F), e (τ a)) ∈ G :=
      (hj _ _).mpr (congrArg j (τ.symm_apply_apply a).symm)
    exact of_not_not fun h ↦ hn ⟨p, hp, e, G, hG, he, iff_of_false id h⟩
  have : CharZero (Kbar K F) :=
    charZero_of_injective_algebraMap (algebraMap K (Kbar K F)).injective
  have : Algebra.IsAlgebraic ℚ (Kbar K F) := Algebra.IsAlgebraic.trans ℚ K (Kbar K F)
  let j := (IsAlgClosed.lift (R := ℚ) (S := Kbar K F) (M := Qpbar p.val)).toRingHom
  obtain ⟨w, -, β, hβ, -⟩ := exists_compatibleLocalEmbedding (algebraMap K (Kbar K F)) p j
  obtain ⟨Z⟩ := hmarks.nonempty_markedPlace hF hg w
  obtain ⟨Z, hz⟩ := Z.exists_maximalDomain
  let G := twistedMarkedGraph Z 1 β
  have hG : G ∈ markedResidueGraphs φ f p := ⟨w, Z, 1, β, hz, hβ, rfl⟩
  obtain ⟨P, hP, hWP⟩ :=
    exists_rational_place_of_invariant_valuation hF W (geomField K F) hc le_sup_left
      le_sup_right hproper fun σ x hx ↦ by
        have hσ : IsMarkGraph φ f σ.toRingEquiv := mem_markGraphSubgroup_galois φ f σ
        exact (hall G hG _ ((hσ.1 _).mp hx)).trans
          (hall _ ((hσ.2 p.val hp G).mp hG) x hx).symm
  exact hne (hrat P hP hWP V p hp rfl hall)

end

section AbelTests

attribute [local instance] MarkedConstantExtension.field MarkedConstantExtension.algebra
attribute [local instance] MarkedPlace.alg MarkedPlace.tower

variable (ci : ClassicalInputs) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)

include hF hg hres hab hmarks

/-- **Local comparison at a rational point** (draft §8, `lem:graph`,
second paragraph, and §9, `prop:pairtest`). If the marked residue graphs
at an odd prime all have the domain of the same rational point, the
section at each prolongation above that prime has this local mark.
Compare the chosen completion with the one defining the graph. Use
local injectivity on abelianized point classes when changing the
prolongation. -/
theorem isLocalMark_of_rational_domains
    (W : ValuationSubring (Ω F)) (P : Place K F) (hP : P.IsRational) (hWP : LiesOver K F W P)
    (V : ValuationSubring (Kbar K F)) (p : Nat.Primes) (ho : Odd p.val)
    (hp : ringChar (IsLocalRing.ResidueField V) = p.val)
    (hdom : ∀ G ∈ markedResidueGraphs φ f p, ∀ x ∈ geomField K F,
      x ∈ W ↔ ∃ z, (x, z) ∈ G) : IsLocalMark f W V := by
  have hV : Odd (ringChar (IsLocalRing.ResidueField V)) := by simpa only [hp] using ho
  obtain ⟨q, t, hq, ht⟩ := exists_padicEmbedding_comap_integers V hV
  have hqp : q = p := Subtype.ext (hq.symm.trans hp)
  subst q
  exact isLocalMark_of_rational_domains_of_padicEmbedding hF hg hmarks hres hab W P hP hWP V p
    hV t ht hdom

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (jK : K →+* L) (i : L →+* Kbar K F) (hi : ∀ a : K, i (jK a) = algebraMap K (Kbar K F) a)

include ci hcont hi

/-- **One Abel map and a constant** (draft §8, `lem:graph`, first paragraph).
The point is defined over the given Galois field. On the indicated
conjugate curve, base the Abel map at that point and use zero for
the other map. Base change the section and marks to this field and use
injectivity of the Abel map on the specialized points. The comparison
uses the whole domain on the geometric function field, also for
transcendental local marks. Agreement on constants fixes the place.
Use division points and local divisibility to compare the reductions
after passage to the geometric abelianization. -/
theorem hasTestOver_point (τ : RingAut (Kbar K F)) (W : ValuationSubring (Ω F))
    (hW : PointDefinedOver W i) :
    (MarkCondition.point τ W).HasTestOver φ f i := by
  obtain ⟨j, hj⟩ := exists_markedBase_conjugate_constants jK i hi τ
  obtain ⟨B, fL, hcontL, hresL, habL, hfL⟩ :=
    exists_marked_section_extension hF j _ hj f hcont hres hab
  obtain ⟨P, hP, hWP⟩ := B.exists_rational_place_twist i τ W hW
  obtain ⟨A, a, ha⟩ := exists_abel_detecting_place B.curve (B.genus_eq.symm ▸ hg) hP
  let φL := IsAlgClosure.equiv L (AlgebraicClosure L) (Kbar L B.fieldType)
  let M : MarkedMap A := ⟨B.fieldType, φL, fL, hcontL, hresL, habL, a⟩
  refine ⟨A, M, M.withZero, fun p _ w _ e he R hR ↦ ?_⟩
  obtain ⟨G, hG, hc, hR⟩ := hR
  obtain ⟨T, _⟩ := B.exists_maximal_markedPlace hF hg hmarks fL hfL φL w
  obtain ⟨x, hx, hx0⟩ := M.exists_value_iff_reduce_zero T
  refine ⟨x, 0, hx, hx.withZero, hx0.trans ?_⟩
  obtain ⟨v, Z, g, β, hZ, hβ, rfl⟩ := hG
  have he' : CompatibleLocalEmbedding (τ.symm.toRingHom.comp i) p w (e.comp τ.toRingHom) := by
    obtain ⟨b, hb, hbe⟩ := he
    exact ⟨b, hb, fun t ↦ (congrArg e (τ.apply_symm_apply (i t))).trans (hbe t)⟩
  obtain ⟨u, hu, alg, tower, r, hr, hred⟩ :=
    B.exists_aligned_reduction j hj hres hab hfL Z hZ T g he' hβ hc
  change PointKummer.reduce A T.r
    (A.map (IsScalarTower.toAlgHom L B.fieldType (Ω B.fieldType)) a) = 0 ↔ R
  rw [hred A a, ha _ _ r hr, hR]
  let V := Z.W.comap g.toRingHom
  have hdom (y : Ω F) (hy : y ∈ geomField K F) :
      (∃ z, (y, z) ∈ twistedMarkedGraph Z g β) ↔ y ∈ V :=
    ⟨fun ⟨_, _, h, _⟩ ↦ h, fun h ↦ ⟨β (Z.r ⟨g y, h⟩), hy, h, rfl⟩⟩
  refine Iff.trans ?_ ((B.mem_domain_iff W V hP hWP).symm.trans ?_)
  · apply forall_congr'
    intro y
    refine iff_congr ?_ Iff.rfl
    change u (B.e.symm (algebraMap B.fieldType (Ω B.fieldType) y)) ∈ Z.W ↔
      g (B.e.symm (algebraMap B.fieldType (Ω B.fieldType) y)) ∈ Z.W
    rw [B.apply_eq_of_res_eq hu y]
  · exact forall_congr' fun y ↦ forall_congr' fun hy ↦ iff_congr Iff.rfl (hdom y hy).symm

/-- **Two Abel maps on an isomorphism graph** (draft §8, `lem:graph`,
first paragraph). The graph preserves the compositum with the given
Galois field. Use the specified rational base point on the first
conjugate curve and transport the other map along the isomorphism.
Base change the sections and the marks. After comparing constants at
each finite place, injectivity of the Abel embedding detects equality
of the full residue graphs. This needs further decomposition. -/
theorem hasTestOver_graph (τ : RingAut (Kbar K F)) (σ : RingAut (Ω F))
    (hσ : ∀ x, x ∈ geomField K F ↔ σ x ∈ geomField K F)
    (hL : let M := ((Kbar K F).val.toRingHom.comp i).fieldRange
      ∀ x : Ω F, x ∈ M ⊔ (algebraMap F (Ω F)).fieldRange ↔
        σ x ∈ M ⊔ (algebraMap F (Ω F)).fieldRange)
    (W : ValuationSubring (Ω F)) (hW : PointDefinedOver W i) :
    (MarkCondition.graph τ σ).HasTestOver φ f i := by
  have hloc : HasLocalMarks f := fun V M hc hs ↦ by
    obtain ⟨R, u, hR, hu, he, -⟩ := hmarks V M hc hs
    exact ⟨R, u, hR, hu, he⟩
  refine MarkCondition.hasTestOver_graph_of_baseChange ci hF hg f hcont hres hab φ
    (fun φ' w ↦ (hloc.markedPlaces φ').nonempty_markedPlace hF hg w) ?_ jK i hi τ σ hσ hL W hW
  intro A B w Z
  let _ : Field B.F := B.field
  let _ : Algebra L B.F := B.alg
  refine PointKummer.exists_reduce_eq_toGeom A _ Z.r B.generic fun g ↦ ?_
  obtain ⟨τ', -, hτ'⟩ := Z.equivariant g
  exact ⟨τ', B.map_generic τ'.val, hτ'⟩

end AbelTests

/-- **Realization of separated point and graph conditions** (draft §8,
`lem:graph`, first two paragraphs). Work over a common Galois field
containing the conjugates of the original field and defining the listed
points and isomorphisms. Use a product of Jacobians, with an Abel map
against a constant in the point case and two Abel maps after identification
in the graph case. Base change the marks to that field. Separation gives
unequal values at a place for each pair by injectivity of the Abel map.
At a split place choose one comparison of algebraic closures for all the
conditions. This needs further decomposition. -/
theorem exists_marked_maps_of_separated
    (ci : ClassicalInputs) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)
    {ι : Type} [Finite ι] (D : ι → MarkCondition K F) (hD : ∀ i, (D i).Separated φ f) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (A : SAV.AbVar L) (B C : ι → MarkedMap A),
      (∀ i, ∃ w x y, (B i).HasValue w x ∧ (C i).HasValue w y ∧ x ≠ y) ∧
      ∀ᶠ p : Nat.Primes in cofinite, Odd p.val →
        ∀ w : HeightOneSpectrum (𝓞 L), ‖(p.val : (SAV.Place.finite w).Completion)‖ < 1 →
          Nonempty ((SAV.Place.finite w).Completion ≃+* ℚ_[p.val]) →
            ∃ e : Kbar K F →+* Qpbar p, SplitsConjugates p e ∧
              ∀ i, (D i).Holds φ f p e → ∃ z, (B i).HasValue w z ∧ (C i).HasValue w z := by
  refine exists_marked_maps_of_tests φ f D ?_ ?_
  · intro j
    have hj := hD j
    generalize D j = C at hj ⊢
    cases C with
    | point τ W =>
      obtain ⟨S, hS, hW⟩ := exists_point_support hF W hj.1 hj.2.1
      refine ⟨S, hS, ?_⟩
      intro L _ _ _ jK i hi hL
      exact hasTestOver_point ci hF hg f hcont hres hab φ hmarks jK i hi τ W (hW L jK i hi hL)
    | graph τ σ =>
      obtain ⟨W, hc, hn⟩ := exists_geometric_place hF
      obtain ⟨S, hS, hW⟩ := exists_point_support hF W hc hn
      obtain ⟨T, hT, hσ⟩ := exists_graphField_support hF σ hj.1
      refine ⟨S ∪ T, hS.union hT, ?_⟩
      intro L _ _ _ jK i hi hL
      exact hasTestOver_graph ci hF hg f hcont hres hab φ hmarks jK i hi τ σ hj.1
        (hσ L i (fun x hx ↦ hL x (.inr hx))) W (hW L jK i hi (fun x hx ↦ hL x (.inl hx)))
  · intro j
    have hj := hD j
    generalize D j = C at hj ⊢
    cases C with
    | point τ W =>
      exact exists_point_comparison_of_separated φ f hF hg hmarks τ W hj
        (isLocalMark_of_rational_domains hF hg f hres hab φ hmarks W)
    | graph τ σ =>
      exact exists_graph_comparison_of_separated φ f hF hg hmarks τ σ hj

open IsDedekindDomain in
open scoped _root_.NumberField in
/-- **The descent of Lemma 8.2** (`lem:graph`, cutjoint.tex l.125–163, from "Take $Z=X$" to the
end of "Descending the tests"): the curve, the geometrically abelian section and the marks over
a subfield `E` of the constants `K`. The data are:
* the function field `FE` of a curve over `E` of the same genus;
* an isomorphism `e : Ω_{FE} ≃ Ω_F` that is the inclusion `E ⊆ K` on constants and carries `FE`
  into `F`, with `F = K · e(FE)`; so `F` is the constant extension of `FE` to `K`;
* a continuous geometrically abelian section `fE` over `E` whose base change to `K` is `f`
  modulo the closures of the commutator subgroups. Only the geometrically abelian section
  descends: "In the geometrically abelian arithmetic fundamental group over `F`, the normalizer
  of `s_L(G_L)` maps onto `G_F` … recovering our section up to conjugacy over `K`." The
  conjugacy is absorbed into `e`;
* marks at every finite place of `E`, for sections that agree with `fE` modulo the closure of the
  commutator subgroup ("The marked points descend as well … Equality of local sections descends
  by the same centralizer argument"). -/
structure MarkDescent (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (f : GK K F → Pi1 K F)
    (E : IntermediateField ℚ K) where
  /-- The function field of the descended curve. -/
  FE : Type
  /-- It is a field. -/
  [field : Field FE]
  /-- It is an extension of `E`. -/
  [algebra : Algebra E FE]
  /-- It is the function field of a curve over `E`. -/
  curve : IsCurveFunctionField E FE
  /-- The genus does not change under the constant extension to `K`. -/
  genus_eq : genus E FE = genus K F
  /-- The identification of the algebraic closures. -/
  e : Ω FE ≃+* Ω F
  /-- On constants, `e` is the inclusion `E ⊆ K`. -/
  e_constants : ∀ a : E, e (algebraMap FE (Ω FE) (algebraMap E FE a)) = algebraMap K (Ω F) a
  /-- `e` carries `FE` into `F`. -/
  e_field : ∀ x : FE, ∃ y : F, e (algebraMap FE (Ω FE) x) = algebraMap F (Ω F) y
  /-- `F` is generated by `e(FE)` over `K`. -/
  generates : ∀ y : F, algebraMap F (Ω F) y ∈
    IntermediateField.adjoin K (Set.range fun x : FE ↦ e (algebraMap FE (Ω FE) x))
  /-- The descended section. -/
  fE : GK E FE → Pi1 E FE
  /-- It is continuous. -/
  continuous_fE : Continuous fE
  /-- It is a section. -/
  res_fE : ∀ g, pi1Res E FE (fE g) = g
  /-- It is geometrically abelian. -/
  ab_fE : ∀ g h, fE (g * h) * (fE g * fE h)⁻¹ ∈
    (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure
  /-- Its base change to `K` is `f`, modulo the closures of the commutator subgroups: for
  `σ ∈ Gal(Ω_F/F)` and `τ = e⁻¹ σ e`, `σ` represents a value of `f` modulo `closure ⁅Δ_K, Δ_K⁆`
  exactly when `τ` represents a value of `fE` modulo `closure ⁅Δ_E, Δ_E⁆`. -/
  compat : ∀ (σ : Gal(Ω F / F)) (τ : Gal(Ω FE / FE)), (∀ x, e (τ x) = σ (e x)) →
    ((σ : Pi1 K F) * (f (res K F σ))⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ↔
      (τ : Pi1 E FE) * (fE (res E FE τ))⁻¹ ∈
        (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure)
  /-- The identification of the algebraic closures of `E` for the marks. -/
  φE : AlgebraicClosure E ≃ₐ[E] Kbar E FE
  /-- The descended marks, at every finite place of `E`: marks of a section that agrees with
  `fE` modulo `closure ⁅Δ_E, Δ_E⁆`. -/
  marks : ∀ w : HeightOneSpectrum (𝓞 E), ∃ fw : GK E FE → Pi1 E FE,
    (∀ g, fw g * (fE g)⁻¹ ∈
      (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure) ∧
    Nonempty (MarkedPlace φE fw (SAV.Place.finite w))

attribute [instance] MarkDescent.field MarkDescent.algebra

/-- **A descent of the curve to `E` compatible with the marks** (draft Lemma 8.2, `lem:graph`,
cutjoint.tex l.125–140, "Take $Z=X$" to "Thus the curve descends"). This is the curve part of
`MarkDescent`:
* the function field `FE` of a curve over `E` of the same genus;
* an isomorphism `e : Ω_{FE} ≃ Ω_F` that is the inclusion `E ⊆ K` on constants and carries `FE`
  into `F`, with `F = K · e(FE)`;
* the descent data preserve the marks: for every `τ ∈ Gal(Ω_{FE}/FE)`, the automorphism
  `e τ e⁻¹` of `Ω_F` lies in `markGraphSubgroup φ f`. -/
structure CurveDescent (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (f : GK K F → Pi1 K F)
    (E : IntermediateField ℚ K) where
  /-- The function field of the descended curve. -/
  FE : Type
  /-- It is a field. -/
  [field : Field FE]
  /-- It is an extension of `E`. -/
  [algebra : Algebra E FE]
  /-- It is the function field of a curve over `E`. -/
  curve : IsCurveFunctionField E FE
  /-- The genus does not change under the constant extension to `K`. -/
  genus_eq : genus E FE = genus K F
  /-- The identification of the algebraic closures. -/
  e : Ω FE ≃+* Ω F
  /-- On constants, `e` is the inclusion `E ⊆ K`. -/
  e_constants : ∀ a : E, e (algebraMap FE (Ω FE) (algebraMap E FE a)) = algebraMap K (Ω F) a
  /-- `e` carries `FE` into `F`. -/
  e_field : ∀ x : FE, ∃ y : F, e (algebraMap FE (Ω FE) x) = algebraMap F (Ω F) y
  /-- `F` is generated by `e(FE)` over `K`. -/
  generates : ∀ y : F, algebraMap F (Ω F) y ∈
    IntermediateField.adjoin K (Set.range fun x : FE ↦ e (algebraMap FE (Ω FE) x))
  /-- The descent data preserve the marks. -/
  conj_mem : ∀ τ : Gal(Ω FE / FE),
    e.symm.trans (τ.toRingEquiv.trans e) ∈ markGraphSubgroup φ f

attribute [instance] CurveDescent.field CurveDescent.algebra

/-- **A descent of the curve and of the section to `E` compatible with the marks** (draft
Lemma 8.2, `lem:graph`, cutjoint.tex l.125–157, "Take $Z=X$" to "recovering our section up to
conjugacy over `K`"). This is `MarkDescent` without the marks: a descent of the curve compatible
with the marks (`CurveDescent`), and a continuous geometrically abelian section `fE` over `E`
whose base change to `K` is `f` modulo the closures of the commutator subgroups. -/
structure SectionDescent (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (f : GK K F → Pi1 K F)
    (E : IntermediateField ℚ K) extends CurveDescent φ f E where
  /-- The descended section. -/
  fE : GK E FE → Pi1 E FE
  /-- It is continuous. -/
  continuous_fE : Continuous fE
  /-- It is a section. -/
  res_fE : ∀ g, pi1Res E FE (fE g) = g
  /-- It is geometrically abelian. -/
  ab_fE : ∀ g h, fE (g * h) * (fE g * fE h)⁻¹ ∈
    (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure
  /-- Its base change to `K` is `f`, modulo the closures of the commutator subgroups, as in
  `MarkDescent.compat`. -/
  compat : ∀ (σ : Gal(Ω F / F)) (τ : Gal(Ω FE / FE)), (∀ x, e (τ x) = σ (e x)) →
    ((σ : Pi1 K F) * (f (res K F σ))⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ↔
      (τ : Pi1 E FE) * (fE (res E FE τ))⁻¹ ∈
        (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure)

open IsDedekindDomain in
open scoped _root_.NumberField in
/-- **A mark avoiding finitely many places** (draft Lemma 8.2, `lem:graph`, cutjoint.tex
l.118–122: "More generally if any coordinate has its family of values in a finite set of
algebraic points, use the same argument with just those tests and Lemma 8.1"). Let `W i` be
finitely many places of `Ω_F`, trivial on `K̄` and nontrivial on `F`. Then there are an odd prime
`p` and a mark graph at `p` whose domain differs on `K̄ · F` from each `W i`.

Proof: by `hne` the point conditions at the `W i` are separated, and
`exists_marked_maps_of_separated` realizes them by Abel maps. Lemma 8.1 (`lem:avoid`,
`exists_split_avoiding_tateTests`) gives an odd split prime at which none of them holds. The
mark graph with these constants (`exists_aligned_markedResidueGraph_of_local_embedding`) then
avoids every `W i`. -/
theorem exists_markedResidueGraph_avoiding
    (ci : ClassicalInputs) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)
    (hne : ∀ W : ValuationSubring (Ω F), (∀ c : Kbar K F, (c : Ω F) ∈ W) →
      (∃ a : F, algebraMap F (Ω F) a ∉ W) →
        ∃ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) ∧
          ¬ IsLocalMark f W V)
    {ι : Type} [Finite ι] (W : ι → ValuationSubring (Ω F))
    (hW : ∀ i, (∀ c : Kbar K F, (c : Ω F) ∈ W i) ∧ ∃ a : F, algebraMap F (Ω F) a ∉ W i) :
    ∃ p : Nat.Primes, Odd p.val ∧ ∃ G ∈ markedResidueGraphs φ f p.val,
      ∀ i, ∃ x ∈ geomField K F, ¬ (x ∈ W i ↔ ∃ z, (x, z) ∈ G) := by
  let D : ι → MarkCondition K F := fun i ↦ .point 1 (W i)
  have hD (i : ι) : (D i).Separated φ f := ⟨(hW i).1, (hW i).2, hne (W i) (hW i).1 (hW i).2⟩
  obtain ⟨L, _, _, _, A, B, C, hsep, hm⟩ :=
    exists_marked_maps_of_separated ci hF hg f hcont hres hab φ hmarks D hD
  let e := IsAlgClosure.equiv L (AlgebraicClosure L) (Kbar L L)
  choose T hT using fun i ↦ (B i).exists_tateTest (C i) e (hsep i)
  obtain ⟨p, hp, ho, j, hj, havoid⟩ := exists_split_avoiding_tateTests ci A T _ hm
  obtain ⟨w, χ, hχ, hw⟩ := exists_completion_equiv_of_split_embedding L p j hj
  obtain ⟨e', -, heq⟩ := hp ho w hw ⟨χ⟩
  have hnot (i : ι) : ¬ (D i).Holds φ f p e' := fun h ↦ by
    obtain ⟨z, hz, hz'⟩ := heq i h
    exact havoid i (hT i w z hz hz' _ (exists_splitConjugacy w e p.val j χ hχ))
  have hmax (v : HeightOneSpectrum (𝓞 K)) :
      ∃ Z : MarkedPlace φ f (SAV.Place.finite v), Z.HasMaximalDomain := by
    obtain ⟨Z⟩ := hmarks.nonempty_markedPlace hF hg v
    exact Z.exists_maximalDomain
  obtain ⟨w', -, β, hβ, he⟩ := exists_compatibleLocalEmbedding (algebraMap K (Kbar K F)) p e'
  obtain ⟨G, hG, hGe⟩ := exists_aligned_markedResidueGraph_of_local_embedding hF φ f hmax p e'
    w' β hβ fun a ↦ (he a).symm
  refine ⟨p, ho, G, hG, fun i ↦ ?_⟩
  by_contra! h
  exact hnot i ⟨G, hG, hGe, h⟩

/-- **The marks determine the descent data** (draft Lemma 8.2, `lem:graph`, cutjoint.tex
l.130–133: an isomorphism carrying the marks to the conjugate marks "is unique if it exists,
since a nonidentity automorphism has only finitely many fixed points and the marks are Zariski
dense on each curve"). An automorphism of `Ω_F` that preserves the marks and is trivial on the
constants `K̄` is trivial on the geometric function field `K̄ · F`.

Proof sketch. The restriction `α` of `σ` to `K̄ · F` is an automorphism of the curve over `K̄`.
It carries the graph of each mark to the graph of a mark with the same constants, so at the same
place. A place carries only one mark for given constants, by the injectivity of the local Kummer
map, so `α` fixes every mark. If `α ≠ 1`, its fixed points are finitely many algebraic points.
But the marks do not all lie among finitely many algebraic points `Q_1, …, Q_m`: by `hne` no
point test `x = Q_i` vanishes identically (`exists_marked_maps_of_separated`), and Lemma 8.1
(`lem:avoid`, `exists_split_avoiding_tateTests`) gives a place avoiding all of them ("More
generally if any coordinate has its family of values in a finite set of algebraic points, use the
same argument with just those tests and Lemma 8.1").

Proof: from `exists_finite_fixed_points`, `exists_markedResidueGraph_avoiding` and
`markedResidueGraphs_eq_of_constants`. -/
theorem apply_eq_of_mem_markGraphSubgroup
    (ci : ClassicalInputs) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)
    (hne : ∀ W : ValuationSubring (Ω F), (∀ c : Kbar K F, (c : Ω F) ∈ W) →
      (∃ a : F, algebraMap F (Ω F) a ∉ W) →
        ∃ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) ∧
          ¬ IsLocalMark f W V)
    {σ : RingAut (Ω F)} (hσ : σ ∈ markGraphSubgroup φ f)
    (hK : ∀ c : Kbar K F, σ (c : Ω F) = c) {x : Ω F} (hx : x ∈ geomField K F) :
    σ x = x := by
  change IsMarkGraph φ f σ at hσ
  by_contra hσx
  obtain ⟨ι, _, W, hW, hfix⟩ := exists_finite_fixed_points hF hσ.1 hK hx hσx
  obtain ⟨p, ho, G, hG, hGW⟩ :=
    exists_markedResidueGraph_avoiding ci hF hg f hcont hres hab φ hmarks hne W hW
  -- `σ` fixes the marked graph `G`: the pullback has the same constants.
  have hσG : (Prod.map σ id) ⁻¹' G = G := by
    obtain ⟨j, hj⟩ := exists_constants_of_mem_markedResidueGraphs hG
    refine markedResidueGraphs_eq_of_constants ci hF hg hres hab ((hσ.2 p.val ho G).mp hG) hG
      (e := j) (fun a ↦ ?_) fun a ↦ (hj a _).mpr rfl
    change (σ a, j a) ∈ G
    rw [hK a]
    exact (hj a _).mpr rfl
  obtain ⟨w, Z, g, β, -, -, rfl⟩ := hG
  let V := Z.W.comap (g : Ω F →+* Ω F)
  have hdom (y : Ω F) (hy : y ∈ geomField K F) :
      (∃ z, (y, z) ∈ twistedMarkedGraph Z g β) ↔ y ∈ V :=
    (exists_mem_twistedMarkedGraph_iff Z g β y).trans (and_iff_right hy)
  have hVc (c : Kbar K F) : (c : Ω F) ∈ V := by
    change g (c : Ω F) ∈ Z.W
    rw [← res_apply_coe K F g c, ← Z.coe_c]
    exact (Z.c _).property
  have hVσ (y : Ω F) (hy : y ∈ geomField K F) : σ y ∈ V ↔ y ∈ V := by
    rw [← hdom y hy, ← hdom (σ y) ((hσ.1 y).mp hy)]
    conv_rhs => rw [← hσG]
    rfl
  by_cases hV : ∃ y ∈ geomField K F, y ∉ V
  · obtain ⟨i, hi⟩ := hfix V hVc hV hVσ
    obtain ⟨y, hy, hny⟩ := hGW i
    exact hny ((hi y hy).symm.trans (hdom y hy).symm)
  · push Not at hV
    have hσx' : σ x ∈ geomField K F := (hσ.1 x).mp hx
    have hgx : g x ∈ Z.W := hV x hx
    have hmem : (x, β (Z.r ⟨g x, hgx⟩)) ∈ twistedMarkedGraph Z g β := ⟨hx, hgx, rfl⟩
    rw [← hσG] at hmem
    obtain ⟨-, h', hval⟩ := hmem
    have hr : Z.r ⟨g (σ x), h'⟩ = Z.r ⟨g x, hgx⟩ := β.injective hval
    have hd : σ x - x ≠ 0 := sub_ne_zero.mpr hσx
    have hdmem : (σ x - x)⁻¹ ∈ geomField K F := inv_mem (sub_mem hσx' hx)
    have hgd : g (σ x - x)⁻¹ ∈ Z.W := hV _ hdmem
    have hunit : (⟨g (σ x), h'⟩ - ⟨g x, hgx⟩ : Z.W) * ⟨g (σ x - x)⁻¹, hgd⟩ = 1 := by
      apply Subtype.ext
      change (g (σ x) - g x) * g (σ x - x)⁻¹ = 1
      rw [← map_sub, ← map_mul, mul_inv_cancel₀ hd, map_one]
    have h1 := congrArg Z.r hunit
    rw [map_mul, map_sub, hr, sub_self, zero_mul, map_one] at h1
    exact zero_ne_one h1

/-- **The curve descends to the fixed constants** (draft Lemma 8.2, `lem:graph`, cutjoint.tex
l.130–140, "Conjugation permutes the permitted places … Thus the curve descends"). Suppose that
an automorphism of `Ω_F` preserving the marks is trivial on `K̄ · F` once it is trivial on `K̄`
(`apply_eq_of_mem_markGraphSubgroup`). Then the curve descends, compatibly with the marks, to the
fixed constants `E` of `H = markGraphSubgroup φ f`.

Proof. `H` contains `Gal(Ω_F/F)` (`mem_markGraphSubgroup_galois`), and membership in `H` depends
only on the restriction to `K̄ · F` (`mem_markGraphSubgroup_of_eqOn`). Let `FE = (K̄ · F)^H`, which
lies in `F` (`descentFE`). Galois descent along the normal closure of `K/ℚ`, using `hrig`, shows
that `F` is generated by `FE` over `K`. So `FE` is the function field of a curve over `E` of the
same genus (`isCurveFunctionField_descentFE`, `genus_descentFE`). Take for `e` an
`FE`-isomorphism of algebraic closures. For `τ ∈ Gal(Ω_{FE}/FE)`, the automorphism `e τ e⁻¹` fixes
`FE`, so it agrees on `K̄ · F` with an element of `H`, and lies in `H`
(`mem_of_fixes_descentField`). -/
theorem nonempty_curveDescent (hF : IsCurveFunctionField K F)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (f : GK K F → Pi1 K F)
    (hrig : ∀ σ ∈ markGraphSubgroup φ f, (∀ c : Kbar K F, σ (c : Ω F) = c) →
      ∀ x ∈ geomField K F, σ x = x) :
    Nonempty (CurveDescent φ f (fixedConstantsField K (markGraphSubgroup φ f))) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hgal := mem_markGraphSubgroup_galois φ f
  exact ⟨{
    FE := descentFE K (markGraphSubgroup φ f)
    curve := isCurveFunctionField_descentFE hF hgal hrig
    genus_eq := genus_descentFE hF hgal hrig
    e := descentEquiv hF hgal hrig
    e_constants := descentEquiv_constants hF hgal hrig
    e_field := fun x ↦ ⟨x, descentEquiv_algebraMap hF hgal hrig x⟩
    generates := generates_descentFE hF hgal hrig
    conj_mem := fun τ ↦ mem_of_fixes_descentField hF hgal hrig
      (fun _ _ hσ h ↦ mem_markGraphSubgroup_of_eqOn hσ h)
      fun _ hx ↦ conj_apply_of_mem_descentField hF hgal hrig τ hx }⟩

/-- The closed commutator subgroup `Δ'` of the geometric fundamental group `Δ` is the intersection
of the levels `Δ_n = abelianLevel K F p n`, over all primes `p` and all `n`. This is how draft
Lemma 8.2 (`lem:graph`, cutjoint.tex l.141–144) passes from the Tate modules of the Jacobian to
`Δ'`. A continuous finite abelian quotient of `Δ` of order `N` is detected by its `p`-parts, the
`(N / p^k)`-th powers for `p^k ∥ N`. The `p`-part has exponent dividing `p^k`, so it kills
`Δ_k` (`mem_derived_of_finite_abelian`). -/
private theorem mem_closure_commutator_of_forall_mem_abelianLevel
    {a : Pi1 K F} (ha : a ∈ (pi1Res K F).ker)
    (hlev : ∀ p : ℕ, p.Prime → ∀ n, a ∈ abelianLevel K F p n) :
    a ∈ (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  refine mem_derived_of_finite_abelian (pi1Res K F).ker ⟨a, ha⟩ fun A _ _ φ hφ ↦ ?_
  have hN : Nat.card A ≠ 0 := Nat.card_pos.ne'
  have hpart (p : ℕ) (hp : p.Prime) : φ ⟨a, ha⟩ ^ (ordCompl[p] (Nat.card A)) = 1 := by
    let ψ : (pi1Res K F).ker →* A := (powMonoidHom (ordCompl[p] (Nat.card A))).comp φ
    have hψ (y : (pi1Res K F).ker) : ψ y ^ (p ^ (Nat.card A).factorization p) = 1 := by
      change (φ y ^ ordCompl[p] (Nat.card A)) ^ p ^ (Nat.card A).factorization p = 1
      rw [← pow_mul, mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
      exact pow_card_eq_one'
    let S : Subgroup (Pi1 K F) := ψ.ker.map (pi1Res K F).ker.subtype
    have hS : IsClosed (S : Set (Pi1 K F)) := by
      have hψo : IsOpen (ψ.ker : Set ↥(pi1Res K F).ker) :=
        Subgroup.isOpen_mono (fun y hy ↦ by
          change φ y ^ ordCompl[p] (Nat.card A) = 1
          rw [MonoidHom.mem_ker.mp hy, one_pow]) hφ
      have hψc : IsClosed (ψ.ker : Set ↥(pi1Res K F).ker) := Subgroup.isClosed_of_isOpen _ hψo
      rw [Subgroup.coe_map]
      exact (isClosed_ker_pi1Res K F).isClosedEmbedding_subtypeVal.isClosedMap _ hψc
    have hle : abelianLevel K F p ((Nat.card A).factorization p) ≤ S := by
      refine Subgroup.topologicalClosure_minimal _ (sup_le ?_ ?_) hS
      · have h1 : (pi1Res K F).ker =
            (⊤ : Subgroup ↥(pi1Res K F).ker).map (pi1Res K F).ker.subtype := by
          rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
        rw [h1, ← Subgroup.map_commutator]
        exact Subgroup.map_mono (Abelianization.commutator_subset_ker ψ)
      · refine (Subgroup.closure_le S).mpr fun x hx ↦ ?_
        obtain ⟨_, ⟨y, hy, rfl⟩, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
        obtain ⟨c, rfl⟩ := isConj_iff.mp hconj
        refine ⟨⟨c * y * c⁻¹, (pi1Res K F).normal_ker.conj_mem y hy c⟩ ^
          p ^ (Nat.card A).factorization p, ?_, ?_⟩
        · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
          exact hψ _
        simp only [map_pow, Subgroup.coe_subtype, conj_pow]
    obtain ⟨y, hy, hya⟩ := hle (hlev p hp _)
    rwa [show y = ⟨a, ha⟩ from Subtype.ext hya] at hy
  rw [← orderOf_eq_one_iff]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  exact Nat.not_dvd_ordCompl hp hN (hpd.trans (orderOf_dvd_of_pow_eq_one (hpart p hp)))

/-- **Abelian sections have no geometric centralizer** (draft Lemma 8.2, `lem:graph`,
cutjoint.tex l.141–144: "Their geometric centralizer is zero over a number field … by finiteness
of rational torsion"). Let `f` be a section of `Pi1 K F → G_K`, not necessarily a homomorphism,
and `U` an open subgroup of `G_K`. Write `Δ` for the geometric fundamental group and `Δ'` for the
closure of its commutator subgroup. A geometric element `a` that commutes with `f(g)` modulo `Δ'`
for every `g ∈ U` lies in `Δ'`.

Proof. Conjugation by `f(g)` acts on `Δ/Δ'` through the Galois action of `g`. So the image
of `a` in each Tate module of the Jacobian (`exists_geometricAbelianization_tateModule`) is fixed
by `U`. It vanishes, since the Jacobian has finite torsion over the finite extension of `K` fixed
by `U`, even locally at an odd place (`tate_fixed_zero`). So `a` lies in every
`abelianLevel K F p n`, hence in `Δ'` (`mem_closure_commutator_of_forall_mem_abelianLevel`). -/
theorem mem_closure_commutator_of_conj_section (hF : IsCurveFunctionField K F)
    (f : GK K F → Pi1 K F) (hres : ∀ g, pi1Res K F (f g) = g) (U : OpenSubgroup (GK K F))
    {a : Pi1 K F} (ha : a ∈ (pi1Res K F).ker)
    (hc : ∀ g ∈ U, a * f g * a⁻¹ * (f g)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) :
    a ∈ (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  refine mem_closure_commutator_of_forall_mem_abelianLevel ha fun p hp n ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨φ, -, -, -, hlev, hconj⟩ := Standard.exists_geometricAbelianization_tateModule hF p
  have hkill (δ : (pi1Res K F).ker)
      (hδ : (δ : Pi1 K F) ∈ (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ :
        Subgroup (Pi1 K F)).topologicalClosure) : (φ δ).toAdd = 0 :=
    TauCeti.TateModule.ext fun m ↦ by
      rw [(hlev m δ).mpr (closure_commutator_le_abelianLevel p m hδ), map_zero]
  obtain ⟨_, V, hV, -⟩ := (dense_odd_decomposition K (Kbar K F)).nonempty
  have h0 : (φ ⟨a, ha⟩).toAdd = 0 := by
    refine tate_fixed_zero hF.jacobian U V hV ⟨p, hp⟩ _ fun g _ ↦ ?_
    have hfg := hconj (f g) ⟨a, ha⟩
    rw [hres] at hfg
    rw [TauCeti.TateModule.mapLinearMap_apply, ← hfg]
    have hmem : ((⟨a, ha⟩ * (MulAut.conjNormal (f g) ⟨a, ha⟩)⁻¹ : (pi1Res K F).ker) :
        Pi1 K F) ∈ (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ :
          Subgroup (Pi1 K F)).topologicalClosure := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]
      convert hc g g.2 using 1
      group
    have h1 := hkill _ hmem
    rw [map_mul, map_inv, toAdd_mul, toAdd_inv, ← sub_eq_add_neg, sub_eq_zero] at h1
    exact h1.symm
  exact (hlev n ⟨a, ha⟩).mp (by rw [h0, map_zero])

open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar GQp) in
/-- **The marks carry the section at every place** (draft §8, `sec:joint`, first paragraph: the
marks are the points of the local sections; `lem:graph`, cutjoint.tex l.130–134). Write `Δ'` for
the closure of the commutator subgroup of the geometric fundamental group. Let `V` be a place of
`K̄` over a prime `p`. Then some valuation subring `W` of `Ω_F` with a residue map `r : W → ℚ̄_p`
has a marked residue graph on `K̄ · F` (`markedResidueGraphs`), with maximal domain (every element
of nonzero residue is a unit of `W`, as in `MarkedPlace.HasMaximalDomain`), and carries the values
of `f` on the decomposition group of `V` modulo `Δ'`. That is, each of these values is, modulo `Δ'`, the class
of an element of the decomposition group of `W` that acts on `r` through `Gal(ℚ̄_p/ℚ_p)`.

Proof (PartI/MarkedValuation.lean). Let `w` be the place of `K` below `V`. Then `V` is the
pullback of the integers of `ℚ̄_p` along an embedding `e : K̄ → ℚ̄_p` that is, on `K`, an integral
embedding `β` of the local algebraic closure into `ℚ̄_p` (`exists_padicEmbedding_comap_eq`). Take a
mark `Z` of `f` at `w` with maximal domain (`HasMarkedPlaces.nonempty_markedPlace`,
`MarkedPlace.exists_maximalDomain`). Its value map `β ∘ Z.r ∘ Z.c` on `K̄` is `e ∘ h` for some
`h ∈ G_K`. Lift `f(h)` to `h̃ ∈ Gal(Ω_F/F)`. Then `W = h̃ • Z.W` and `r = β ∘ Z.r ∘ h̃⁻¹` work. Their
graph is `twistedMarkedGraph Z h̃⁻¹ β`. A decomposition element `x` of `V` acts on `e` through
`Gal(ℚ̄_p/ℚ_p)` (`exists_gqp_of_mem_decompositionSubgroup`), so `y = h⁻¹ x h` comes from the local
Galois group (`exists_localGal_of_fixes`), on which `MarkedPlace.equivariant` describes `f`. The
decomposition elements are the conjugates by `h̃` of those of `Z.W` given by
`MarkedPlace.equivariant`, and `f(h) f(y) f(h)⁻¹ = f(h y h⁻¹)` modulo `Δ'`
(`exists_markedValuation_of_markedPlace`). -/
theorem HasMarkedPlaces.exists_markedValuation (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (hmarks : HasMarkedPlaces φ f) {p : ℕ} [Fact p.Prime] (V : ValuationSubring (Kbar K F))
    (hpV : V.valuation (p : Kbar K F) < 1) :
    ∃ (W : ValuationSubring (Ω F)) (r : W →+* Qpbar p),
      {z : Ω F × Qpbar p | z.1 ∈ geomField K F ∧ ∃ hz : z.1 ∈ W, r ⟨z.1, hz⟩ = z.2} ∈
        markedResidueGraphs φ f p ∧ (∀ z : W, r z ≠ 0 → (z : Ω F)⁻¹ ∈ W) ∧
      ∀ x ∈ decompositionSubgroup K V, ∃ σ ∈ decompositionSubgroup F W,
        (∃ g : GQp p, ∀ z (hz : z ∈ W) (hz' : σ z ∈ W), r ⟨σ z, hz'⟩ = g (r ⟨z, hz⟩)) ∧
        (σ : Pi1 K F) * (f x)⁻¹ ∈
          (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  obtain ⟨w, β, hβ, e, hV, he⟩ := exists_padicEmbedding_comap_eq V hpV
  obtain ⟨Z₀⟩ := HasMarkedPlaces.nonempty_markedPlace hF hg hmarks w
  obtain ⟨Z, hZ⟩ := Z₀.exists_maximalDomain
  rw [← hV]
  exact exists_markedValuation_of_markedPlace hab Z hZ hβ e he

open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar GQp) in
/-- **A place carries only one mark** (draft Lemma 8.2, `lem:graph`, cutjoint.tex l.130–133, with
the local injectivity of l.45–48: "The full local Kummer map is injective over a local field";
draft §8, `sec:joint`, where the marks are the points of the local sections). Write `Δ'` for the
closure of the commutator subgroup of the geometric fundamental group. Let `W` be a valuation
subring of `Ω_F` with a residue map `r : W → ℚ̄_p` whose graph on `K̄ · F` is a marked residue graph
(`markedResidueGraphs`), with maximal domain: every element of nonzero residue is a unit of `W`.
Then one geometric conjugate `a f a⁻¹` of `f` takes, modulo `Δ'`, the
class of every element of the decomposition group of `W` that acts on `r` through
`Gal(ℚ̄_p/ℚ_p)`.

Proof (`exists_conj_of_markedValuation`, PartI/MarkRigidity.lean). The graph is
`twistedMarkedGraph Z g₀ β` for a mark `Z` at a place `w` of `K`, with maximal domain. So `W` and
`g₀⁻¹ Z.W` agree on `K̄ · F`, and they are conjugate by some `κ ∈ Gal(Ω_F/K̄ · F)`
(`exists_smul_eq_of_agree_on_subfield`). Both residue maps have the maximal ideal as kernel and
agree on `K̄ · F`, so they have the same image (`exists_apply_eq_of_agree`). So after changing `κ`
by a decomposition element over `K̄ · F` (`exists_galois_apply_eq_of_agree`), the two residue maps
agree on all of `W`. Now let `σ` act on `r` through `g`. Then `σ'' = g₀ κ σ κ⁻¹ g₀⁻¹` lies in
the decomposition group of `Z.W` and acts on `Z.r` through `β⁻¹ g β`. This element fixes `K_w`,
since it fixes `K` and is continuous. By `MarkedPlace.equivariant`, some decomposition element `τ`
with the same action has class `f(σ''|_K̄)`. Then `τ⁻¹ σ''` acts trivially on the residue field of
`Z.W`. If `Z.W` is trivial on `F`, then `Z.r` is injective and `τ = σ''`. Otherwise `τ⁻¹ σ''` lies
in the inertia group of a place over a place of `F/K`, hence in `inertiaKernel`. So `σ''` has
class `f(σ''|_K̄)`, and `σ` has class `c⁻¹ f(σ''|_K̄) c`, where `c` is the class of `g₀ κ` and
depends only on `(W, r)`. Since `f` is a homomorphism modulo `Δ'`, this is `a f(σ|_K̄) a⁻¹` modulo
`Δ'`, for a geometric `a` determined by `c`. -/
theorem exists_conj_of_mem_markedResidueGraphs (hF : IsCurveFunctionField K F)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    {p : ℕ} [Fact p.Prime] (W : ValuationSubring (Ω F)) (r : W →+* Qpbar p)
    (hW : {z : Ω F × Qpbar p | z.1 ∈ geomField K F ∧ ∃ hz : z.1 ∈ W, r ⟨z.1, hz⟩ = z.2} ∈
      markedResidueGraphs φ f p) (hr : ∀ z : W, r z ≠ 0 → (z : Ω F)⁻¹ ∈ W) :
    ∃ a ∈ (pi1Res K F).ker, ∀ σ ∈ decompositionSubgroup F W,
      (∃ g : GQp p, ∀ z (hz : z ∈ W) (hz' : σ z ∈ W), r ⟨σ z, hz'⟩ = g (r ⟨z, hz⟩)) →
      (σ : Pi1 K F) * (a * f (res K F σ) * a⁻¹)⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure :=
  exists_conj_of_markedValuation hF hres hab W r hW hr

/-- **The descent data preserve the class of the section at each odd place** (draft Lemma 8.2,
`lem:graph`, cutjoint.tex l.133–134 and l.155–156: "Conjugation permutes the permitted places",
whence the conjugate sections are "conjugate at every permitted place"). Let `D` be a descent of
the curve to `E` compatible with the marks, `τ ∈ Gal(Ω_{FE}/FE)`, and `ρ = e τ e⁻¹`. Write `Δ'`
for the closure of the commutator subgroup of the geometric fundamental group. Let `V` be a place
of `K̄` over an odd prime. Then there is a geometric `a` such that the following holds whenever
`σ ∈ Gal(Ω_F/F)` agrees with `f(σ|_K̄)` modulo `Δ'`, and `σ' = ρ σ ρ⁻¹` lies in `Gal(Ω_F/F)` and
restricts into the decomposition group of `V`: the element `σ'` agrees with `a f(σ'|_K̄) a⁻¹`
modulo `Δ'`. This is the local form of `CurveDescent.exists_conj_of_conj`, with a conjugator that
may depend on `V`.

Proof. Let `p` be the residue characteristic of `V`. Put `V₀ = ρ⁻¹(V)`, so that `σ|_K̄` lies in the
decomposition group of `V₀`. On that decomposition group, `f` is carried by a marked valuation at
`V₀` (`HasMarkedPlaces.exists_markedValuation`). Since `ρ` permutes the marked residue graphs at
odd primes (`conj_mem`), the image of this marked valuation under `ρ` is again a marked valuation,
and it carries the conjugate of `f` by `ρ` on the decomposition group of `V`. A place carries only
one mark (`exists_conj_of_mem_markedResidueGraphs`), so this conjugate agrees with one geometric
conjugate of `f` there (`exists_local_conj_of_markedValuations`). -/
theorem CurveDescent.exists_local_conj_of_conj (ci : ClassicalInputs)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (f : GK K F → Pi1 K F)
    (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)
    {E : IntermediateField ℚ K} (D : CurveDescent φ f E) (τ : Gal(Ω D.FE / D.FE))
    (V : ValuationSubring (Kbar K F)) (hV : Odd (ringChar (IsLocalRing.ResidueField V))) :
    ∃ a ∈ (pi1Res K F).ker, ∀ σ σ' : Gal(Ω F / F),
      (∀ x, σ' (D.e (τ (D.e.symm x))) = D.e (τ (D.e.symm (σ x)))) →
      res K F σ' ∈ decompositionSubgroup K V →
      (σ : Pi1 K F) * (f (res K F σ))⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure →
      (σ' : Pi1 K F) * (a * f (res K F σ') * a⁻¹)⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  set p := ringChar (IsLocalRing.ResidueField V) with hpdef
  have hp : p.Prime := (CharP.char_is_prime_or_zero (IsLocalRing.ResidueField V) p).resolve_right
    hV.pos.ne'
  have : Fact p.Prime := ⟨hp⟩
  have hpV : V.valuation (p : Kbar K F) < 1 := by
    have h1 : IsLocalRing.residue V (p : V) = 0 := by
      rw [map_natCast]
      exact CharP.cast_eq_zero _ p
    have h2 := (V.valuation_lt_one_iff (p : V)).mp ((IsLocalRing.residue_eq_zero_iff _).mp h1)
    simpa using h2
  exact exists_local_conj_of_markedValuations D.e_field D.e_constants hF D.generates D.curve φ f
    hres τ (D.conj_mem τ) hV V hpV
    (fun V' hV' ↦ HasMarkedPlaces.exists_markedValuation hF hg hres hab hmarks V' hV')
    (fun W r hW hr ↦ exists_conj_of_mem_markedResidueGraphs hF hres hab W r hW hr)

section LocalGlobal

open TauCeti
open scoped TensorProduct commutatorElement

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- **A Tate cocycle that vanishes on the kernel of the action and at one odd place is zero**
(draft Lemma 8.2, `lem:graph`, cutjoint.tex l.147–153, by the scalar argument of Lemma 8.1,
`lem:avoid`, l.60–66, and its torsion case, l.40–48). Let `J` be an abelian variety over `K`,
`G'` an open subgroup of `G_K` and `z : G' → T_p J` a continuous cocycle. Suppose that `z`
vanishes on the closed subgroup of the elements of `G'` acting trivially on `T_p J`, and on
`G' ∩ D_V` for a place `V` of `K̄` over an odd prime. Then `z = 0`.

In rational coordinates (`exists_tateCoordinates`), the homothety of `ci.logarithm.scalar` that
lies in `G'` (`exists_tateScalar_onOpen`) makes `z` the coboundary `g ↦ g·v − v` of some
`v ∈ V_p J`, by Sah's argument (`AdicSystem.exists_coboundary_of_eq_zero_on_ker`). Then `v` is
fixed by `G' ∩ D_V`. So `v = 0`, since `J` has finite torsion over every finite extension of the
completion (`rationalTate_fixed_zero`). -/
theorem tateCocycle_eq_zero_of_odd (ci : ClassicalInputs) (J : SAV.AbVar K)
    (G' : OpenSubgroup (GK K F)) (p : Nat.Primes)
    (z : G' → TateModule p.val (J.Point (Kbar K F))) (hz : Continuous z)
    (hcoc : ∀ g h, z (g * h) = z g + TateModule.map (J.map (g : GK K F).toAlgHom) (z h))
    (hker : ∀ g : G', (∀ t : TateModule p.val (J.Point (Kbar K F)),
      TateModule.map (J.map (g : GK K F).toAlgHom) t = t) → z g = 0)
    {V : ValuationSubring (Kbar K F)} (hV : Odd (ringChar (IsLocalRing.ResidueField V)))
    (hzV : ∀ g : G', (g : GK K F) ∈ decompositionSubgroup K V → z g = 0) (g : G') :
    z g = 0 := by
  classical
  have : IsTopologicalGroup G' := inferInstanceAs (IsTopologicalGroup G'.toSubgroup)
  have : CompactSpace G' := isCompact_iff_compactSpace.mp G'.isClosed.isCompact
  choose dim ρ e hρc hρ hic hii using fun q : Nat.Primes ↦ exists_tateCoordinates (F := F) J q
  let T : AdicSystem G' :=
    { dim := dim
      ρ := fun q ↦ (ρ q).comp G'.toSubgroup.subtype
      cont := fun q ↦ (hρc q).comp continuous_subtype_val
      scalar := fun q ↦ exists_tateScalar_onOpen ci J G' q (dim q) (ρ q) (e q) (hρ q) }
  -- The integral Tate module in rational coordinates.
  let i (t : TateModule p.val (J.Point (Kbar K F))) : AdicSpace p (dim p) :=
    (e p).symm (1 ⊗ₜ[ℤ_[p.val]] t)
  have hadd (s t) : i (s + t) = i s + i t := by simp [i, TensorProduct.tmul_add]
  have h0 : i 0 = 0 := by simp [i]
  have hact (g : GK K F) (t) : ρ p g (i t) = i (TateModule.map (J.map g.toAlgHom) t) := by
    apply (e p).injective
    rw [hρ p]
    change LogBound.FixedField.linear J (Kbar K F) p.val (J.map g.toAlgHom)
        ((e p) ((e p).symm (1 ⊗ₜ[ℤ_[p.val]] t))) =
      (e p) ((e p).symm (1 ⊗ₜ[ℤ_[p.val]] (TateModule.map (J.map g.toAlgHom) t)))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact LinearMap.baseChange_tmul _ _ _
  -- The rational class vanishes, since `z` vanishes where the action is trivial.
  obtain ⟨w, hw⟩ := T.exists_coboundary_of_eq_zero_on_ker p (fun g ↦ i (z g))
    ((hic p).comp hz) (fun g h ↦ by
      change i (z (g * h)) = i (z g) + ρ p g (i (z h))
      rw [hcoc, hadd, hact]) fun g hg ↦ by
      have hg' : ρ p g = 1 := hg
      change i (z g) = 0
      rw [hker g fun t ↦ hii p (by
        change i _ = i t
        rw [← hact, hg', one_apply_eq_self]), h0]
  -- The rational vector is fixed by `G' ∩ D_V`, so it vanishes.
  have hw0 : w = 0 := by
    apply (e p).injective
    rw [map_zero]
    refine rationalTate_fixed_zero J G' V hV p _ fun g hg ↦ ?_
    have h := hw g
    change i (z g) = ρ p g w - w at h
    rw [hzV g hg, h0, eq_comm, sub_eq_zero] at h
    rw [← hρ p, h]
  have h := hw g
  change i (z g) = ρ p g w - w at h
  rw [hw0, map_zero, sub_zero] at h
  exact hii p (h.trans h0.symm)

/-- **Two geometrically abelian sections, conjugate at each element and equal at one odd place,
are equal** (draft Lemma 8.2, `lem:graph`, cutjoint.tex l.144–153). Write `Δ'` for the closure of
the commutator subgroup of the geometric fundamental group `Δ`. Let `u` and `w` be continuous
sections of `Pi1 K F → G_K` over an open subgroup `G'` of `G_K`, both homomorphisms modulo `Δ'`.
Suppose that at each `g ∈ G'` some geometric `a`, which may depend on `g`, gives
`u(g) ≡ a w(g) a⁻¹` modulo `Δ'`, and that `u ≡ w` modulo `Δ'` on `G' ∩ D_V` for a place `V` of
`K̄` over an odd prime. Then `u ≡ w` modulo `Δ'` on all of `G'`.

Modulo `Δ'`, `d(g) = u(g) w(g)⁻¹` is a cocycle with values in `Δ/Δ'`. Its image `z_p` in the
Tate module `T_p J` of the Jacobian (`exists_geometricAbelianization_tateModule`) is a continuous
cocycle. At each `g`, `z_p(g) = t − g·t` for the image `t` of a conjugator, so `z_p` vanishes
where `g` acts trivially on `T_p J`. It also vanishes on `G' ∩ D_V`. Hence `z_p = 0`
(`tateCocycle_eq_zero_of_odd`). So `d(g)` lies in every `abelianLevel K F p n`, hence in `Δ'`
(`mem_closure_commutator_of_forall_mem_abelianLevel`). -/
theorem mul_inv_mem_closure_commutator_of_forall_conj (ci : ClassicalInputs)
    (hF : IsCurveFunctionField K F) (G' : OpenSubgroup (GK K F)) (u w : G' → Pi1 K F)
    (hu : Continuous u) (hw : Continuous w)
    (hures : ∀ g, pi1Res K F (u g) = g) (hwres : ∀ g, pi1Res K F (w g) = g)
    (huab : ∀ g h, u (g * h) * (u g * u h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (hwab : ∀ g h, w (g * h) * (w g * w h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (hconj : ∀ g, ∃ a ∈ (pi1Res K F).ker, u g * (a * w g * a⁻¹)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    {V : ValuationSubring (Kbar K F)} (hV : Odd (ringChar (IsLocalRing.ResidueField V)))
    (hwV : ∀ g : G', (g : GK K F) ∈ decompositionSubgroup K V → u g * (w g)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (g : G') : u g * (w g)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  set Δ := (pi1Res K F).ker
  set D' := (⁅Δ, Δ⁆ : Subgroup (Pi1 K F)).topologicalClosure
  have hD'n : D'.Normal := Subgroup.is_normal_topologicalClosure _
  -- The difference `d(g) = u(g) w(g)⁻¹ ∈ Δ`.
  have hdΔ (g : G') : u g * (w g)⁻¹ ∈ Δ := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hures, hwres, mul_inv_cancel]
  let d (g : G') : Δ := ⟨u g * (w g)⁻¹, hdΔ g⟩
  have hd : Continuous d := (hu.mul hw.inv).subtype_mk hdΔ
  refine mem_closure_commutator_of_forall_mem_abelianLevel (hdΔ g) fun p hp n ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨φ, hφc, -, -, hφlev, hφeq⟩ := Standard.exists_geometricAbelianization_tateModule hF p
  -- `φ` kills `Δ'`.
  have hφD (x : Δ) (hx : (x : Pi1 K F) ∈ D') : φ x = 1 := by
    apply Multiplicative.toAdd.injective
    refine TateModule.ext fun k ↦ ?_
    rw [(hφlev k x).mpr (closure_commutator_le_abelianLevel p k hx), toAdd_one, map_zero]
  -- The Tate cocycle of the difference.
  let z (g : G') : TateModule p (hF.jacobian.Point (Kbar K F)) := (φ (d g)).toAdd
  have hz : Continuous z := continuous_toAdd.comp (hφc.comp hd)
  have hcoc (g h : G') :
      z (g * h) = z g + TateModule.map (hF.jacobian.map (g : GK K F).toAlgHom) (z h) := by
    have hm : φ (d (g * h)) = φ (MulAut.conjNormal (u g) (d h) * d g) := by
      have hx := hφD (d (g * h) * (MulAut.conjNormal (u g) (d h) * d g)⁻¹) (by
        change u (g * h) * (w (g * h))⁻¹ *
          (u g * (u h * (w h)⁻¹) * (u g)⁻¹ * (u g * (w g)⁻¹))⁻¹ ∈ D'
        have key : u (g * h) * (w (g * h))⁻¹ *
            (u g * (u h * (w h)⁻¹) * (u g)⁻¹ * (u g * (w g)⁻¹))⁻¹ =
            u (g * h) * (u g * u h)⁻¹ * ((u g * u h * (w g * w h)⁻¹) *
              (w (g * h) * (w g * w h)⁻¹)⁻¹ * (u g * u h * (w g * w h)⁻¹)⁻¹) := by
          group
        rw [key]
        exact mul_mem (huab g h) (hD'n.conj_mem _ (inv_mem (hwab g h)) _))
      rwa [map_mul, map_inv, mul_inv_eq_one] at hx
    change (φ (d (g * h))).toAdd = (φ (d g)).toAdd + _
    rw [hm, map_mul, toAdd_mul, hφeq, hures, add_comm]
  -- At each element, `z` is the coboundary of the Tate image of a conjugator.
  have hker (g : G')
      (hg : ∀ t : TateModule p (hF.jacobian.Point (Kbar K F)),
        TateModule.map (hF.jacobian.map (g : GK K F).toAlgHom) t = t) : z g = 0 := by
    obtain ⟨b, hb, hbg⟩ := hconj g
    have hm := hφD (MulAut.conjNormal (u g) ⟨b, hb⟩ * d g * (⟨b, hb⟩ : Δ)⁻¹) (by
      change u g * b * (u g)⁻¹ * (u g * (w g)⁻¹) * b⁻¹ ∈ D'
      convert hbg using 1
      group)
    rw [map_mul, map_mul, map_inv] at hm
    apply_fun Multiplicative.toAdd at hm
    rw [toAdd_mul, toAdd_mul, toAdd_inv, hφeq, hures, hg, toAdd_one, add_comm,
      ← add_assoc, neg_add_cancel, zero_add] at hm
    exact hm
  have hzV (g : G') (hg : (g : GK K F) ∈ decompositionSubgroup K V) : z g = 0 := by
    change (φ (d g)).toAdd = 0
    rw [hφD (d g) (hwV g hg), toAdd_one]
  refine (hφlev n (d g)).mp ?_
  change TateModule.proj n (z g) = 0
  rw [tateCocycle_eq_zero_of_odd ci hF.jacobian G' ⟨p, hp⟩ z hz hcoc hker hV hzV g, map_zero]

end LocalGlobal

/-- **Local-global principle for geometrically abelian sections** (draft Lemma 8.2, `lem:graph`,
cutjoint.tex l.144–154: "Over a number field two such sections conjugate at every permitted place
are globally conjugate … This proves the claim, also over any finite extension"). Write `Δ'` for
the closure of the commutator subgroup of the geometric fundamental group. Let `u` and `v` be
continuous sections of `Pi1 K F → G_K` over an open subgroup `G'` of `G_K`, both homomorphisms
modulo `Δ'`. Suppose that at each place `V` of `K̄` over an odd prime, `v` is conjugate to `u`
modulo `Δ'` by a geometric element on the decomposition group of `V`. Then one geometric element
conjugates `v` to `u` modulo `Δ'` on all of `G'`.

Proof sketch (cutjoint.tex l.147–153). Let `L` be the fixed field of `G'`. Modulo `Δ'`, the
difference of `u` and `v` is a class `c ∈ H¹(L, ∏_l T_l J)`, where `J` is the Jacobian
(`exists_geometricAbelianization_tateModule`). The hypothesis says that `c` vanishes on every
decomposition group at an odd place. Suppose some component `c_l` has nonzero image in
`H¹(L, V_l J)`. The homotheties in the image of Galois (`exists_tateScalar_onOpen`) make this image
nonzero on the closed subgroup acting trivially on `J[l^∞]`. A Chebotarev set of Frobenius elements
close to an element where it is nonzero then detects `c_l` at unramified odd places not over `l`,
as in the scalar argument of Lemma 8.1 (`lem:avoid`, `AdicSystem.Comparison.detected`).
Otherwise `c_l` is the Kummer image of a point of `J[l^∞](L)`, which injects into its completion at
every finite place. So `c = 0`.

Proof: from `exists_conj_apply_of_forall_odd_conj` and
`mul_inv_mem_closure_commutator_of_forall_conj`, with the conjugator at one odd place. -/
theorem exists_conj_of_forall_odd_conj (ci : ClassicalInputs) (hF : IsCurveFunctionField K F)
    (G' : OpenSubgroup (GK K F)) (u v : G' → Pi1 K F) (hu : Continuous u) (hv : Continuous v)
    (hures : ∀ g, pi1Res K F (u g) = g) (hvres : ∀ g, pi1Res K F (v g) = g)
    (huab : ∀ g h, u (g * h) * (u g * u h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (hvab : ∀ g h, v (g * h) * (v g * v h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (hloc : ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
      ∃ a ∈ (pi1Res K F).ker, ∀ g : G', (g : GK K F) ∈ decompositionSubgroup K V →
        u g * (a * v g * a⁻¹)⁻¹ ∈
          (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) :
    ∃ a ∈ (pi1Res K F).ker, ∀ g : G', u g * (a * v g * a⁻¹)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  have hn : (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ :
      Subgroup (Pi1 K F)).topologicalClosure.Normal :=
    Subgroup.is_normal_topologicalClosure _
  obtain ⟨-, V, hV, -⟩ := (dense_odd_decomposition K (Kbar K F)).nonempty
  obtain ⟨a, ha, hVa⟩ := hloc V hV
  refine ⟨a, ha, mul_inv_mem_closure_commutator_of_forall_conj ci hF G' u (a * v · * a⁻¹) hu
    ((continuous_const.mul hv).mul continuous_const) hures (fun g ↦ ?_) huab (fun g h ↦ ?_)
    (fun g ↦ ?_) hV hVa⟩
  · rw [map_mul, map_mul, map_inv, hvres, MonoidHom.mem_ker.mp ha, one_mul, inv_one, mul_one]
  · convert hn.conj_mem _ (hvab g h) a using 1
    group
  · obtain ⟨b, hb, hbg⟩ := exists_conj_apply_of_forall_odd_conj G' u v hu hv hloc g
    refine ⟨b * a⁻¹, mul_mem hb (inv_mem ha), ?_⟩
    convert hbg using 1
    group

/-- **The class of the section is invariant under the descent data** (draft Lemma 8.2,
`lem:graph`, cutjoint.tex l.144–156, "Over a number field two such sections" to "The class of
`s` over `L` is therefore invariant under the descent data"). Let `D` be a descent of the curve to
`E` compatible with the marks. For `τ ∈ Gal(Ω_{FE}/FE)` put `ρ = e τ e⁻¹`. Then conjugation by `ρ`
carries `f` to a geometric conjugate of `f`, modulo the closure `Δ'` of the commutator subgroup of
the geometric fundamental group. That is, there is a geometric `δ` with the following
property. Whenever `σ ∈ Gal(Ω_F/F)` agrees with `f(σ|_K̄)` modulo `Δ'` and `σ' = ρ σ ρ⁻¹` lies in
`Gal(Ω_F/F)`, the element `σ'` agrees with `δ f(σ'|_K̄) δ⁻¹` modulo `Δ'`.

Proof. The elements `σ'` that occur form `Gal(Ω_F/F · ρ(K))`, which lies over an open subgroup of
`G_K`. Conjugating `f` by `ρ` gives a second continuous geometrically abelian section over it.
The two sections are conjugate at every place over an odd prime
(`CurveDescent.exists_local_conj_of_conj`), hence globally conjugate
(`exists_conj_of_forall_odd_conj`). The conjugate section is built inside `Pi1 E FE`, through
the comparison of fundamental groups (`exists_conj_of_local_conj`). -/
theorem CurveDescent.exists_conj_of_conj (ci : ClassicalInputs) (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (f : GK K F → Pi1 K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)
    {E : IntermediateField ℚ K} (D : CurveDescent φ f E) (τ : Gal(Ω D.FE / D.FE)) :
    ∃ δ ∈ (pi1Res K F).ker, ∀ σ σ' : Gal(Ω F / F),
      (∀ x, σ' (D.e (τ (D.e.symm x))) = D.e (τ (D.e.symm (σ x)))) →
      (σ : Pi1 K F) * (f (res K F σ))⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure →
      (σ' : Pi1 K F) * (δ * f (res K F σ') * δ⁻¹)⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure :=
  exists_conj_of_local_conj D.e_field D.e_constants hF D.generates D.curve f hcont hres hab τ
    (fun V hV ↦ CurveDescent.exists_local_conj_of_conj ci hF hg f hcont hres hab φ hmarks D τ V hV)
    (fun G' u v hu hv hures hvres huab hvab hloc ↦
      exists_conj_of_forall_odd_conj ci hF G' u v hu hv hures hvres huab hvab hloc)

/-- **The normalizer of the section is a section over `E`** (draft Lemma 8.2, `lem:graph`,
cutjoint.tex l.156–162: "In the geometrically abelian arithmetic fundamental group over `F`, the
normalizer of `s_L(G_L)` maps onto `G_F` … Thus the normalizer itself is the image of a section
over `F`, recovering our section up to conjugacy over `K`"). Let `D` be a descent of the curve to
`E`. Suppose that no geometric element centralizes `f` over an open subgroup of `G_K`
(`mem_closure_commutator_of_conj_section`), and that conjugation by each element of
`Gal(Ω_{FE}/FE)`, transported by `e`, carries `f` to a geometric conjugate of `f`
(`CurveDescent.exists_conj_of_conj`). Both conditions are modulo the closure `Δ'` of the
commutator subgroup of the geometric fundamental group. Then `f` descends to a section `fE` over
`E`, with the same descent `D` of the curve.

Proof. Through `e`, `Pi1 K F` is a subgroup of `Pi1 E FE` over `G_K ⊆ G_E`, with the same
geometric subgroup (`exists_pi1_descent`). Work modulo `Δ'`, and let `H` be an open normal
subgroup of `G_E` contained in `G_K` (`exists_isOpen_le_range`). By the invariance, every element
of `G_E` lifts to the normalizer of the image of `f` over `H`. By the centralizer condition this
normalizer is the image of a continuous section `t` over `G_E` that extends `f` on `H`, and `t`
agrees with `f` on all of `G_K` (`exists_descended_section`). Lift `t` continuously to
`Pi1 E FE`. Both directions of `compat` hold because `Pi1 K F → Pi1 E FE` is injective and carries
`Δ'` onto `Δ'` over `E` (`exists_sectionDescent`). -/
theorem CurveDescent.nonempty_sectionDescent_of_conj (hF : IsCurveFunctionField K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) {E : IntermediateField ℚ K}
    (D : CurveDescent φ f E)
    (hcent : ∀ (U : OpenSubgroup (GK K F)) (a : Pi1 K F), a ∈ (pi1Res K F).ker →
      (∀ g ∈ U, a * f g * a⁻¹ * (f g)⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) →
      a ∈ (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (hconj : ∀ τ : Gal(Ω D.FE / D.FE), ∃ δ ∈ (pi1Res K F).ker, ∀ σ σ' : Gal(Ω F / F),
      (∀ x, σ' (D.e (τ (D.e.symm x))) = D.e (τ (D.e.symm (σ x)))) →
      (σ : Pi1 K F) * (f (res K F σ))⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure →
      (σ' : Pi1 K F) * (δ * f (res K F σ') * δ⁻¹)⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) :
    Nonempty (SectionDescent φ f E) := by
  obtain ⟨fE, hfEc, hfEres, hfEab, hcompat⟩ := exists_sectionDescent D.e_field D.e_constants hF
    D.generates D.curve f hcont hres hab hcent hconj
  exact ⟨⟨D, fE, hfEc, hfEres, hfEab, hcompat⟩⟩

/-- **The geometrically abelian section descends** (draft Lemma 8.2, `lem:graph`, cutjoint.tex
l.142–157, "Descending the tests" to "recovering our section up to conjugacy over `K`"). Given a
descent of the curve compatible with the marks, the section `f` descends as well, with the same
descent of the curve.

Proof. The class of `f` is invariant under the descent data (`CurveDescent.exists_conj_of_conj`,
by the marks and the local-global principle for abelian sections), and `f` has no geometric
centralizer over any open subgroup of `G_K` (`mem_closure_commutator_of_conj_section`). So the
normalizer of the image of `f` is the image of a section over `E`
(`CurveDescent.nonempty_sectionDescent_of_conj`). -/
theorem nonempty_sectionDescent
    (ci : ClassicalInputs) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)
    {E : IntermediateField ℚ K} (D : CurveDescent φ f E) :
    Nonempty (SectionDescent φ f E) :=
  CurveDescent.nonempty_sectionDescent_of_conj hF f hcont hres hab φ D
    (fun U _ ha hc ↦ mem_closure_commutator_of_conj_section hF f hres U ha hc)
    (CurveDescent.exists_conj_of_conj ci hF hg f hcont hres hab φ hmarks D)

open IsDedekindDomain in
open scoped _root_.NumberField in
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar GQp) in
/-- The restriction `G_{E_w} → G_E` along the chosen embedding of algebraic closures
`(SAV.Place.finite w).lift E` is injective, for a finite place `w`: an automorphism of `Ē_w`
over `E_w` that fixes the image of `Ē` is trivial (`eq_one_of_fixes_padicEmbedding`). Used for
draft Lemma 8.2 (`lem:graph`), to define the descended local sections on the image of `G_{E_w}`. -/
theorem lift_res_injective {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) :
    Function.Injective ((SAV.Place.finite w).lift E).res := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨p, _, ι, -, halg⟩ := exists_padic_completion w
  let v := SAV.Place.finite w
  let Av := AlgebraicClosure v.Completion
  let : Algebra ℚ_[p] v.Completion := ι.toAlgebra
  have : Algebra.IsAlgebraic ℚ_[p] v.Completion := halg
  have : IsAlgClosure ℚ_[p] Av :=
    ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ_[p] v.Completion Av⟩
  let β : Qpbar p ≃ₐ[ℚ_[p]] Av := IsAlgClosure.equiv ℚ_[p] (Qpbar p) Av
  let ψ : Kbar E E ≃ₐ[E] AlgebraicClosure E := IsAlgClosure.equiv E _ _
  let j : Kbar E E →+* Qpbar p :=
    β.symm.toRingHom.comp ((v.lift E).top.toRingHom.comp ψ.toRingHom)
  let g' : GQp p := AlgEquiv.autCongr β.symm (g.restrictScalars ℚ_[p])
  have h1 : g' = 1 := by
    refine eq_one_of_fixes_padicEmbedding j g' fun x ↦ ?_
    change β.symm (g (β (β.symm ((v.lift E).top (ψ x))))) = β.symm ((v.lift E).top (ψ x))
    rw [β.apply_symm_apply, ← (v.lift E).res_spec, hg]
    rfl
  ext y
  have h2 := congrArg (fun σ : GQp p ↦ β (σ (β.symm y))) h1
  simpa [g'] using h2

open IsDedekindDomain in
open scoped _root_.NumberField in
/-- **The marks of `f` give residue maps of the descended curve** (draft Lemma 8.2, `lem:graph`,
cutjoint.tex l.163–167: "The marked points descend as well. … with the indicated section after
restriction"). Let `w` be a finite place of `E`. There is a residue
map `r`, with maximal domain, on a valuation subring `W` of `Ω_{FE}` containing the algebraic
constants `Ē`, such that:
* on the constants, `r` is the chosen embedding `Ē → Ē_w` through `φE`;
* `r` is equivariant over an open subgroup `U` of `G_{E_w}`, through elements of the
  decomposition group of `W` that represent `fE` modulo `closure ⁅Δ, Δ⁆`.
This holds at every finite place, also over `2`.

Proof sketch. Let `w'` be a place of `K` over `w`, and `Z` a mark of `f` at `w'` with maximal
domain (`HasMarkedPlaces.nonempty_markedPlace`, `MarkedPlace.exists_maximalDomain`). The
completion `K_{w'}` is finite over `E_w`, so `K̄_{w'}` is an algebraic closure of `E_w`. Choose an
isomorphism `κ : K̄_{w'} ≃ Ē_w` over `E_w`, and let `U` fix `κ(K_{w'})`. Pull `Z` back through
`e`: take `κ ∘ Z.r ∘ e` on `e⁻¹(Z.W)`. For `g ∈ U`, the decomposition element `σ` of `Z` at
`κ⁻¹ g κ ∈ G_{K_{w'}}` represents `f`, so `e⁻¹ σ e` represents `fE` modulo `closure ⁅Δ, Δ⁆`
(`compat`). On the constants this residue map is `top ∘ ρ⁻¹ ∘ φE⁻¹` for some `ρ ∈ Gal(Ē/E)`
(`SAV.embeddings_differ`). Precomposing it with an element of `Gal(Ω_{FE}/FE)` that represents
`fE` at `φE ρ φE⁻¹` removes `ρ`. This conjugates the decomposition elements, which still represent
`fE`, since `fE` is multiplicative modulo `closure ⁅Δ, Δ⁆`.

This needs further decomposition. -/
theorem SectionDescent.exists_openSubgroup_residue (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) {f : GK K F → Pi1 K F} (hres : ∀ g, pi1Res K F (f g) = g)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} (hmarks : HasMarkedPlaces φ f)
    {E : IntermediateField ℚ K} (S : SectionDescent φ f E)
    (φE : AlgebraicClosure E ≃ₐ[E] Kbar E S.FE) (w : HeightOneSpectrum (𝓞 E)) :
    ∃ (W : ValuationSubring (Ω S.FE)) (_ : Algebra E W) (_ : IsScalarTower E W (Ω S.FE))
      (r : W →ₐ[E] AlgebraicClosure (SAV.Place.finite w).Completion)
      (c : Kbar E S.FE →ₐ[E] W), (∀ x, (c x : Ω S.FE) = x) ∧
      (∀ x, r (c (φE x)) = ((SAV.Place.finite w).lift E).top x) ∧
      (∀ z : W, r z ≠ 0 → (z : Ω S.FE)⁻¹ ∈ W) ∧
      ∃ U : OpenSubgroup (SAV.GK (SAV.Place.finite w).Completion), ∀ g ∈ U,
        ∃ τ : ValuationSubring.decompositionSubgroup S.FE W,
          (τ.val : Pi1 E S.FE) * (S.fE (φE.autCongr (((SAV.Place.finite w).lift E).res g)))⁻¹ ∈
            (⁅(pi1Res E S.FE).ker, (pi1Res E S.FE).ker⁆ :
              Subgroup (Pi1 E S.FE)).topologicalClosure ∧
          ∀ z : W, r (τ • z) = g (r z) := by
  classical
  -- A place `v` of `K` over `w`, `Ē_w ≅ K̄_v`, and an open subgroup of `G_{E_w}` that lifts.
  obtain ⟨v, D, hD, U, hU⟩ := exists_completion_subgroup w
  -- A mark of `f` at `v` with maximal domain.
  obtain ⟨Z₀⟩ := hmarks.nonempty_markedPlace hF hg v
  obtain ⟨Z, hZ⟩ := Z₀.exists_maximalDomain
  -- Correct the constants by a representative `a` of `fE`.
  obtain ⟨a, ha, htop⟩ :=
    exists_mark_constants_twist (fE := S.fE) Z D hD S.e S.e_constants S.res_fE φE
  let i : Ω S.FE ≃+* Ω F := a.toRingEquiv.trans S.e
  have hi : ∀ x : E, i (algebraMap S.FE (Ω S.FE) (algebraMap E S.FE x)) =
      algebraMap K (Ω F) x := fun x ↦
    (congrArg S.e (a.commutes (algebraMap E S.FE x))).trans (S.e_constants x)
  -- Pull the mark back through `i`.
  obtain ⟨W, iA, iT, r, c, hc, hon, hmax, hequiv⟩ :=
    exists_mark_residue_pullback Z hZ D i hi φE htop
  refine ⟨W, iA, iT, r, c, hc, hon, hmax, U, fun g hgU ↦ ?_⟩
  obtain ⟨g', hg'⟩ := hU g hgU
  obtain ⟨u, hu, hur⟩ := Z.equivariant g'
  have hσ : (u.val : Pi1 K F) = f (res K F u.val) := by
    have h1 : res K F u.val = φ.autCongr (((SAV.Place.finite v).lift K).res g') :=
      (congrArg (pi1Res K F) hu).trans (hres _)
    rw [h1]
    exact hu
  obtain ⟨τ, hτe, hτf⟩ := exists_twisted_section_lift (f := f) (fE := S.fE) S.e S.e_field
    S.ab_fE S.compat a ha u.val hσ
  obtain ⟨hτW, hτr⟩ := hequiv g g' hg' u hur τ hτe
  -- `τ` restricts to the image of `g` on the constants.
  have hrc : ∀ y : Kbar E S.FE, r (c y) = ((SAV.Place.finite w).lift E).top (φE.symm y) := by
    intro y
    have h := hon (φE.symm y)
    rwa [φE.apply_symm_apply] at h
  have hcτ : ∀ y : Kbar E S.FE,
      c (res E S.FE τ y) = (⟨τ, hτW⟩ : ValuationSubring.decompositionSubgroup S.FE W) • c y := by
    intro y
    apply Subtype.ext
    change (c (res E S.FE τ y) : Ω S.FE) = τ (c y : Ω S.FE)
    rw [hc, hc]
    exact res_apply_coe _ _ τ y
  have htopinj : Function.Injective ((SAV.Place.finite w).lift E).top :=
    ((SAV.Place.finite w).lift E).top.injective
  have hresτ : res E S.FE τ = φE.autCongr (((SAV.Place.finite w).lift E).res g) := by
    refine AlgEquiv.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := φE.surjective y
    have h1 : ((SAV.Place.finite w).lift E).top (φE.symm (res E S.FE τ (φE x))) =
        ((SAV.Place.finite w).lift E).top (((SAV.Place.finite w).lift E).res g x) := by
      rw [← hrc, hcτ, hτr, hon, ((SAV.Place.finite w).lift E).res_spec]
    have h2 := htopinj h1
    change res E S.FE τ (φE x) = φE (((SAV.Place.finite w).lift E).res g (φE.symm (φE x)))
    rw [φE.symm_apply_apply]
    exact (φE.apply_symm_apply _).symm.trans (congrArg φE h2)
  refine ⟨⟨τ, hτW⟩, ?_, hτr⟩
  rw [hresτ] at hτf
  exact hτf

open IsDedekindDomain in
open scoped _root_.NumberField in
/-- **The marks descend** (draft Lemma 8.2, `lem:graph`, cutjoint.tex l.163–168: "The marked
points descend as well. … Equality of local sections descends by the same centralizer
argument"). Given a descent of the curve and of the section compatible with the marks, there are
marks at every finite place of `E`, for sections that agree with `fE` modulo the closure of the
commutator subgroup.

Proof sketch. The draft makes the marks over `L` equivariant "by construction of `H`", that is by
`conj_mem`. But `IsMarkGraph` only quantifies over odd primes, so this gives nothing at the places
over `2`. The argument below works at every finite place `w` of `E` and does not use the graphs.
* Let `w'` be a place of `K` over `w`, and `Z` a mark of `f` at `w'`
  (`HasMarkedPlaces.nonempty_markedPlace`). Through `e`, it gives a residue map of the descended
  curve with values in `Ē_w ≅ K̄_{w'}`, equivariant over the open subgroup `G_{K_{w'}}` of
  `G_{E_w}`. There its local section is `fE` modulo the closed commutator subgroup, by `compat`
  (`SectionDescent.exists_openSubgroup_residue`).
* Let `L/E_w` be finite Galois with `K_{w'} ⊆ L`. All `Gal(L/E_w)`-conjugates of the point have
  the same abelian point section over `L`, since `fE` is multiplicative modulo commutators. The
  Abel–Jacobi map and the local Kummer map over `L` are injective, so these conjugates are equal.
  So the point is defined over `E_w`, and the residue map is equivariant under all of `G_{E_w}`
  (`exists_decomposition_lift_of_openSubgroup`).
* By the centralizer argument, the local section of this point is `fE` modulo the closed
  commutator subgroup on all of `G_{E_w}` (`MarkedPlace.mul_inv_mem_of_openSubgroup`).
* Let `fw` be that local section on the image of `G_{E_w}`, which is a copy of `G_{E_w}`
  (`lift_res_injective`), and `fE` elsewhere.

Proof: from `SectionDescent.exists_openSubgroup_residue`,
`exists_decomposition_lift_of_openSubgroup` and `MarkedPlace.mul_inv_mem_of_openSubgroup`. -/
theorem exists_descendedMarks
    (ci : ClassicalInputs) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)
    {E : IntermediateField ℚ K} (S : SectionDescent φ f E) :
    ∃ φE : AlgebraicClosure E ≃ₐ[E] Kbar E S.FE, ∀ w : HeightOneSpectrum (𝓞 E),
      ∃ fw : GK E S.FE → Pi1 E S.FE,
        (∀ g, fw g * (S.fE g)⁻¹ ∈
          (⁅(pi1Res E S.FE).ker, (pi1Res E S.FE).ker⁆ :
            Subgroup (Pi1 E S.FE)).topologicalClosure) ∧
        Nonempty (MarkedPlace φE fw (SAV.Place.finite w)) := by
  classical
  have : Module.IsTorsionFree E (Kbar E S.FE) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (algebraMap E (Kbar E S.FE)).injective
  let φE : AlgebraicClosure E ≃ₐ[E] Kbar E S.FE := IsAlgClosure.equiv E _ _
  refine ⟨φE, fun w ↦ ?_⟩
  have hgE : 2 ≤ genus E S.FE := S.genus_eq ▸ hg
  obtain ⟨W, _, _, r, c, hc, hon, hmax, U, hU⟩ :=
    S.exists_openSubgroup_residue hF hg hres hmarks φE w
  -- The restriction of the local Galois group, through `φE`.
  let γ (g : SAV.GK (SAV.Place.finite w).Completion) : GK E S.FE :=
    φE.autCongr (((SAV.Place.finite w).lift E).res g)
  -- A decomposition element over each `g`, representing `fE` when `g ∈ U`.
  have hτ (g : SAV.GK (SAV.Place.finite w).Completion) :
      ∃ τ : ValuationSubring.decompositionSubgroup S.FE W,
        (g ∈ U → (τ.val : Pi1 E S.FE) * (S.fE (γ g))⁻¹ ∈
          (⁅(pi1Res E S.FE).ker, (pi1Res E S.FE).ker⁆ :
            Subgroup (Pi1 E S.FE)).topologicalClosure) ∧
        ∀ z : W, r (τ • z) = g (r z) := by
    by_cases hgU : g ∈ U
    · obtain ⟨τ, h1, h2⟩ := hU g hgU
      exact ⟨τ, fun _ ↦ h1, h2⟩
    · obtain ⟨τ, h2⟩ := exists_decomposition_lift_of_openSubgroup ci S.curve hgE S.res_fE
        S.ab_fE φE w W r c hc hon hmax U hU g
      exact ⟨τ, fun h ↦ absurd h hgU, h2⟩
  choose τ hτU hτr using hτ
  have hγ : Function.Injective γ :=
    (AlgEquiv.autCongr φE).injective.comp (lift_res_injective w)
  -- The local section on the image of `G_{E_w}`, and `fE` elsewhere.
  let s : GK E S.FE → Pi1 E S.FE := fun x ↦
    if h : ∃ g, γ g = x then ((τ h.choose).val : Pi1 E S.FE) else S.fE x
  have hs (g : SAV.GK (SAV.Place.finite w).Completion) :
      s (γ g) = ((τ g).val : Pi1 E S.FE) := by
    have h : ∃ g', γ g' = γ g := ⟨g, rfl⟩
    simp only [s, dite_eq_left h]
    rw [hγ h.choose_spec]
  let Z : MarkedPlace φE s (SAV.Place.finite w) :=
    { W := W
      r := r
      c := c
      coe_c := hc
      on_constants := hon
      equivariant := fun g ↦ ⟨τ g, (hs g).symm, hτr g⟩ }
  have hZ := Z.mul_inv_mem_of_openSubgroup ci S.curve hgE S.res_fE S.ab_fE hmax U
    fun g hgU ↦ by
      change s (γ g) * (S.fE (γ g))⁻¹ ∈ _
      rw [hs]
      exact hτU g hgU
  refine ⟨s, fun x ↦ ?_, ⟨Z⟩⟩
  by_cases h : ∃ g, γ g = x
  · obtain ⟨g, rfl⟩ := h
    exact hZ g
  · simp only [s, dite_eq_right h, mul_inv_cancel]
    exact one_mem _

/-- **The descent to the fixed constants** (draft Lemma 8.2, `lem:graph`, cutjoint.tex
l.125–163, from "Take $Z=X$" to the end of "Descending the tests"). Let `E` be the fixed
constants of the group `markGraphSubgroup φ f` preserving the marks. Then the curve, the
geometrically abelian section and the marks descend to `E`.

Proof, in the four steps of the draft:
* an automorphism preserving the marks is determined on the geometric function field by its
  restriction to the constants, since the marks are Zariski dense
  (`apply_eq_of_mem_markGraphSubgroup`);
* hence the curve descends to `E`, compatibly with the marks (`nonempty_curveDescent`);
* the class of the section is invariant under the descent data, and the section descends through
  its normalizer (`nonempty_sectionDescent`);
* the marks descend by equivariance, and the local sections by the centralizer argument
  (`exists_descendedMarks`). -/
theorem nonempty_markDescent
    (ci : ClassicalInputs) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)
    (hne : ∀ W : ValuationSubring (Ω F), (∀ c : Kbar K F, (c : Ω F) ∈ W) →
      (∃ a : F, algebraMap F (Ω F) a ∉ W) →
        ∃ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) ∧
          ¬ IsLocalMark f W V) :
    Nonempty (MarkDescent φ f (fixedConstantsField K (markGraphSubgroup φ f))) := by
  obtain ⟨D⟩ := nonempty_curveDescent hF φ f fun σ hσ hK x hx ↦
    apply_eq_of_mem_markGraphSubgroup ci hF hg f hcont hres hab φ hmarks hne hσ hK hx
  obtain ⟨S⟩ := nonempty_sectionDescent ci hF hg f hcont hres hab φ hmarks D
  obtain ⟨φE, hmk⟩ := exists_descendedMarks ci hF hg f hcont hres hab φ hmarks S
  exact ⟨{
    FE := S.FE
    curve := S.curve
    genus_eq := S.genus_eq
    e := S.e
    e_constants := S.e_constants
    e_field := S.e_field
    generates := S.generates
    fE := S.fE
    continuous_fE := S.continuous_fE
    res_fE := S.res_fE
    ab_fE := S.ab_fE
    compat := S.compat
    φE := φE
    marks := hmk }⟩

section TowerLevels

open IsDedekindDomain AlgebraicGeometry CategoryTheory SAV AV
open scoped _root_.NumberField

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

section LocalValues

variable {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F} {v : SAV.Place K}

/-- A point of `J` over `Ω` fixed by an arithmetic subgroup containing the section specializes
at a mark to a point over the completion (`PointKummer.exists_reduce_eq_toGeom`): the
decomposition elements that the mark provides represent values of the section. -/
theorem _root_.SectionConjecture.MarkedPlace.exists_reduce_eq_toGeom (Z : MarkedPlace φ f v)
    (J : SAV.AbVar K) {U : Subgroup (Pi1 K F)} (hU : ∀ g, f g ∈ U) {a : J.Point (Ω F)}
    (ha : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U → J.map (σ.toAlgHom.restrictScalars K) a = a) :
    ∃ y : J.Point v.Completion, PointKummer.reduce J Z.r a = J.toGeom v.Completion y :=
  PointKummer.exists_reduce_eq_toGeom J v Z.r a fun g ↦ by
    obtain ⟨τ, hτ, hτr⟩ := Z.equivariant g
    exact ⟨τ, ha τ.val (hτ ▸ hU _), hτr⟩

/-- The value at a mark `Z` of a point `a` of `J` over `Ω` fixed by an arithmetic subgroup
containing the section: the point of `J` over the completion whose geometric point is the
specialization of `a` at `Z`. It is unique, since `J(K_v) → J(K̄_v)` is injective. -/
noncomputable def _root_.SectionConjecture.MarkedPlace.localValue (Z : MarkedPlace φ f v)
    (J : SAV.AbVar K) {U : Subgroup (Pi1 K F)} (hU : ∀ g, f g ∈ U) {a : J.Point (Ω F)}
    (ha : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U → J.map (σ.toAlgHom.restrictScalars K) a = a) :
    J.Point v.Completion :=
  (Z.exists_reduce_eq_toGeom J hU ha).choose

theorem _root_.SectionConjecture.MarkedPlace.reduce_eq_toGeom_localValue (Z : MarkedPlace φ f v)
    (J : SAV.AbVar K) {U : Subgroup (Pi1 K F)} (hU : ∀ g, f g ∈ U) {a : J.Point (Ω F)}
    (ha : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U → J.map (σ.toAlgHom.restrictScalars K) a = a) :
    PointKummer.reduce J Z.r a = J.toGeom v.Completion (Z.localValue J hU ha) :=
  (Z.exists_reduce_eq_toGeom J hU ha).choose_spec

/-- Values at a mark are compatible with homomorphisms: if `h(a) = d • a'` over `Ω`, the same
holds for the values at `Z`. Specialization commutes with `h` (`PointKummer.reduce_pushPoint`),
and a point over the completion is determined by its geometric point. -/
theorem _root_.SectionConjecture.MarkedPlace.homPoint_localValue (Z : MarkedPlace φ f v)
    {J J' : SAV.AbVar K} (h : J.sch ⟶ J'.sch) [IsMonHom h] {U U' : Subgroup (Pi1 K F)}
    (hU : ∀ g, f g ∈ U) (hU' : ∀ g, f g ∈ U') {a : J.Point (Ω F)} {a' : J'.Point (Ω F)}
    (ha : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U → J.map (σ.toAlgHom.restrictScalars K) a = a)
    (ha' : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U' →
      J'.map (σ.toAlgHom.restrictScalars K) a' = a')
    {d : ℕ} (had : homPoint h (Ω F) a = d • a') :
    homPoint h v.Completion (Z.localValue J hU ha) = d • Z.localValue J' hU' ha' := by
  apply J'.map_injective (IsScalarTower.toAlgHom K v.Completion (AlgebraicClosure v.Completion))
  change J'.toGeom v.Completion _ = J'.toGeom v.Completion _
  have h1 : J'.toGeom v.Completion (homPoint h v.Completion (Z.localValue J hU ha)) =
      homPoint h _ (PointKummer.reduce J Z.r a) := by
    rw [Z.reduce_eq_toGeom_localValue J hU ha]
    exact (homPoint_map h _ _).symm
  have h2 : homPoint h _ (PointKummer.reduce J Z.r a) =
      PointKummer.reduce J' Z.r (homPoint h (Ω F) a) :=
    (PointKummer.reduce_pushPoint h Z.r a).symm
  rw [h1, h2, had, map_nsmul, map_nsmul, Z.reduce_eq_toGeom_localValue J' hU' ha']

end LocalValues

/-- The marked level of an open subgroup `U` containing the section and of a point `a` fixed by
(the preimage of) `U`, with its values at the chosen marks `Z w` (`MarkedPlace.localValue`). -/
noncomputable def MarkedLevel.ofFixed {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F}
    (Z : ∀ w : HeightOneSpectrum (𝓞 K), MarkedPlace φ f (SAV.Place.finite w))
    (U : OpenSubgroup (Pi1 K F)) (pointed : ∀ g, f g ∈ U)
    (normal : (U.toSubgroup ⊓ (pi1Res K F).ker).Normal)
    (abelian : (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤
      U.toSubgroup)
    (J : SAV.AbVar K) (a : J.Point (Ω F))
    (fixed : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U → J.map (σ.toAlgHom.restrictScalars K) a = a) :
    MarkedLevel φ f where
  U := U
  pointed := pointed
  normal := normal
  abelian := abelian
  J := J
  a := a
  fixed := fixed
  y w := (Z w).localValue J (U := U.toSubgroup) pointed fixed
  specializes w := ⟨Z w, (Z w).reduce_eq_toGeom_localValue J (U := U.toSubgroup) pointed fixed⟩

namespace MarkDescent

variable {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F} {E : IntermediateField ℚ K}
  (D : MarkDescent φ f E)

/-- The embedding of the function field of the descended cover `C_n` into `Ω`, through `e`. -/
noncomputable def coverEmb (p n : ℕ) : coverField D.fE p n →ₐ[E] Ω F where
  toRingHom := (D.e : Ω D.FE →+* Ω F).comp (algebraMap (coverField D.fE p n) (Ω D.FE))
  commutes' a := by
    change D.e (algebraMap E (Ω D.FE) a) = algebraMap K (Ω F) (a : K)
    rw [IsScalarTower.algebraMap_apply E D.FE (Ω D.FE), D.e_constants]

/-- The value of the Abel map of `C_n` based at the generic point (`JacobianData.genericAbel`) at a
constant point `q`, over `Ω` through `e` and `κ`. -/
noncomputable def towerAbelValue {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower D.fE p) (n : ℕ)
    (q : SAV.spec E (AlgebraicClosure E) ⟶ (𝒞.C n).toOver)
    (κ : AlgebraicClosure E →ₐ[E] Ω F) : (ofTC (𝒞.𝒥 n).J).Point (Ω F) :=
  abelValue (ofTC (𝒞.𝒥 n).J) ((𝒞.𝒥 n).genericAbel (𝒞.ηC n)) (D.coverEmb p n)
    (SAV.specMap κ ≫ q)

/-- `g` is a generic value of a normalized Abel map of `C_n` with denominators cleared: a nonzero
multiple of the Abel value at a constant point, up to a constant. The normalized Abel point
`b_n = (2g_n − 2)·η − K_{C_n}` (cuttest.tex, `eq:mv`) is one. -/
def IsTowerAbelValue {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower D.fE p) (n : ℕ)
    (g : (ofTC (𝒞.𝒥 n).J).Point (Ω F)) : Prop :=
  ∃ (m : ℤ) (_ : m ≠ 0) (q : SAV.spec E (AlgebraicClosure E) ⟶ (𝒞.C n).toOver)
    (κ : AlgebraicClosure E →ₐ[E] Ω F) (t : (ofTC (𝒞.𝒥 n).J).Point (AlgebraicClosure E)),
    g = m • D.towerAbelValue 𝒞 n q κ + (ofTC (𝒞.𝒥 n).J).map κ t

/-- An automorphism of `Ω_{FE}` over `FE`, as an automorphism of `Ω` over `E` through `e`:
`e ∘ τ ∘ e⁻¹`. -/
noncomputable def galConj (τ : Gal(Ω D.FE / D.FE)) : Ω F →ₐ[E] Ω F where
  toRingHom := (D.e.toRingHom.comp (τ : Ω D.FE →+* Ω D.FE)).comp D.e.symm.toRingHom
  commutes' a := by
    change D.e (τ (D.e.symm (algebraMap K (Ω F) (a : K)))) = algebraMap K (Ω F) (a : K)
    rw [← D.e_constants, RingEquiv.symm_apply_apply, AlgEquiv.commutes]

/-- The point `g` is defined over the cover `C_n` over `E`: it is fixed by `e ∘ τ ∘ e⁻¹` for every
`τ ∈ Gal(Ω_{FE}/FE)` whose class lies in `coverSubgroup D.fE p n`. A morphism `C_n → J_n` over `E`,
such as the normalized Abel map `b_n`, has such a generic value. -/
def IsDescendedValue {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower D.fE p) (n : ℕ)
    (g : (ofTC (𝒞.𝒥 n).J).Point (Ω F)) : Prop :=
  ∀ τ : Gal(Ω D.FE / D.FE), (τ : Pi1 E D.FE) ∈ coverSubgroup D.fE p n →
    (ofTC (𝒞.𝒥 n).J).map (D.galConj τ) g = g

end MarkDescent

/-- The generic value of a marked level whose abelian variety is the base change of `J`, as a
point of `J` over `Ω`. -/
noncomputable def MarkedLevel.valueE {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    (L : MarkedLevel φ f) {E : IntermediateField ℚ K}
    (J : TauCeti.AlgebraicGeometry.AbelianVariety E) (hJ : L.J = (ofTC J).baseChange K) :
    (ofTC J).Point (Ω F) :=
  baseChangePointEquiv (ofTC J) (Ω F) (hJ ▸ L.a)

/-- The generic value over `E` of a marked level is fixed by the preimage of its subgroup. -/
theorem MarkedLevel.map_valueE {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    (L : MarkedLevel φ f) {E : IntermediateField ℚ K}
    (J : TauCeti.AlgebraicGeometry.AbelianVariety E) (hJ : L.J = (ofTC J).baseChange K)
    (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ L.U) :
    (ofTC J).map (galAlgHomE σ) (L.valueE J hJ) = L.valueE J hJ := by
  cases L with
  | mk U pointed normal abelian J' a fixed y specializes =>
  dsimp only at hJ hσ
  subst hJ
  have h := fixed σ hσ
  unfold MarkedLevel.valueE
  have h2 := baseChangePointEquiv_map (ofTC J) (Ω F)
    (σ.toAlgHom.restrictScalars K : Ω F →ₐ[K] Ω F) a
  exact h2.symm.trans (congrArg _ h)

namespace MarkDescent

/-- The marked level `L` is level `n` of the tower `𝒞` of the descended section, pulled back to
`K` (cuttest.tex, `eq:mv`): its subgroup is `coverSubgroup f p n`, its abelian variety is
`(J_n)_K`, and its generic value is, through `(J_n)_K(Ω) = J_n(Ω)`, a generic value of a
normalized Abel map of `C_n` with denominators cleared (`IsTowerAbelValue`) that is defined over
`E` (`IsDescendedValue`). -/
def IsTowerLevel {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) {p : ℕ} [Fact p.Prime]
    (𝒞 : CoverTower D.fE p) (n : ℕ) (L : MarkedLevel φ f) : Prop :=
  (L.U : Subgroup (Pi1 K F)) = coverSubgroup f p n ∧
    ∃ hJ : L.J = (ofTC (𝒞.𝒥 n).J).baseChange K,
      D.IsTowerAbelValue 𝒞 n (L.valueE _ hJ) ∧ D.IsDescendedValue 𝒞 n (L.valueE _ hJ)

/-- **The base change of the cover `C_n` is the cover of `coverSubgroup f p n`**, on fields
(cuttest.tex, `eq:mv`; the descent of Lemma 8.2, `lem:graph`): every `σ ∈ Gal(Ω/F)` in the
preimage of `coverSubgroup f p n` fixes the function field `E(C_n)` of the descended cover,
embedded by `coverEmb`. By `compat`, conjugation by `e` carries the preimage of
`coverSubgroup f p n` into that of `coverSubgroup fE p n` (`apply_coverField`). -/
theorem galAlgHomE_coverEmb {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (p : ℕ) [Fact p.Prime] (n : ℕ) {σ : Gal(Ω F / F)}
    (hσ : (σ : Pi1 K F) ∈ coverSubgroup f p n) (x : coverField D.fE p n) :
    galAlgHomE (E := E) σ (D.coverEmb p n x) = D.coverEmb p n x :=
  apply_coverField D.compat D.curve D.continuous_fE D.res_fE D.ab_fE hres hab
    (fun _ hz ↦ isAlgebraic_apply_of_constants D.e (algebraMap E K) D.e_constants hz) D.e_field
    p n hσ x

/-- **The normalized Abel points of the descended tower and their norms** (cuttest.tex, `eq:mv`,
§5, and l.64–70). There are points `b_n` of the Jacobians `J_n` of the curves `C_n` of the tower,
over `Ω` through `coverEmb`, such that:
* `b_n` is a generic value of a normalized Abel map of `C_n` with denominators cleared
  (`IsTowerAbelValue`): `b_n = m·(η_n − q) + t` for an integer `m ≠ 0`, a constant point `q` of
  `C_n` and a constant point `t` of `J_n`;
* `b_n` is defined over the function field `E(C_n)`: it is fixed by every automorphism of `Ω` over
  `E` that fixes `coverEmb(E(C_n))` pointwise;
* for `m ≤ n`, a homomorphism `J_n → J_m` carries `b_n` to `d · b_m` for some `d ≠ 0`.

The manuscript takes `b_n = (2g_n − 2)·η_n − K_{C_n}`, with the canonical class `K_{C_n}`, and
gets the norm relation from Hurwitz and `π^* K_{C_m} = K_{C_n}` for the étale map
`π : C_n → C_m`. Here the canonical divisor is replaced by the pole divisor of one fixed
nonconstant function `x` on `X`, pulled back to every `C_n`.

Proof. This is `CoverTower.exists_normalizedAbel`, with `b_n` the normalized Abel point
`(deg (x)_∞)·η_n − (x)_∞` of `C_n` (`normalizedAbel`). It applies because each `E(C_n)` is finite
over `F` (`finiteDimensional_coverField`), and the embeddings `coverEmb` are compatible with the
inclusions `E(C_m) ⊆ E(C_n)` (`CoverTower.fieldInclusion`). The homomorphism `J_n → J_m` is the
pushforward along `π` (`AbelJacobiSystem.pushforward`), with `d = [E(C_n) : E(C_m)]`. The bound
`g ≥ 2` is not needed. -/
theorem exists_normalizedAbel {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E)
    (hg : 2 ≤ genus K F) (p : ℕ) [Fact p.Prime]
    (𝒞 : CoverTower D.fE p) :
    ∃ b : ∀ n, (ofTC (𝒞.𝒥 n).J).Point (Ω F),
      (∀ n, D.IsTowerAbelValue 𝒞 n (b n)) ∧
      (∀ n (σ : Ω F ≃ₐ[E] Ω F), (∀ x, σ (D.coverEmb p n x) = D.coverEmb p n x) →
        (ofTC (𝒞.𝒥 n).J).map σ.toAlgHom (b n) = b n) ∧
      ∀ m n, m ≤ n → ∃ (h : (ofTC (𝒞.𝒥 n).J).sch ⟶ (ofTC (𝒞.𝒥 m).J).sch) (_ : IsMonHom h)
        (d : ℕ), d ≠ 0 ∧ homPoint h (Ω F) (b n) = d • b m := by
  have hι : ∀ m n (h : m ≤ n),
      (D.coverEmb p n).comp (CoverTower.fieldInclusion D.fE p h) = D.coverEmb p m := by
    intro m n h
    ext x
    change D.e (algebraMap (coverField D.fE p n) (Ω D.FE) (CoverTower.fieldInclusion D.fE p h x)) =
      D.e (algebraMap (coverField D.fE p m) (Ω D.FE) x)
    rw [IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply]
    exact congrArg D.e (IntermediateField.coe_inclusion (coverField_monotone D.fE p h) x)
  obtain ⟨b, hshape, hfix, hnorm⟩ := 𝒞.exists_normalizedAbel (Ω F)
    (fun n ↦ finiteDimensional_coverField D.curve D.fE D.continuous_fE D.res_fE p n
      fun g h ↦ closure_commutator_le_abelianLevel p n (D.ab_fE g h))
    (D.coverEmb p) hι
  refine ⟨b, fun n ↦ hshape n, fun n σ hσ ↦ hfix n σ (AlgHom.ext hσ), hnorm⟩

/-- **The marked levels of the descended tower, and their norms** (cuttest.tex, `eq:mv`, §5, and
l.64–70). Level `n` of the tower `𝒞` of the descended section, pulled back to `K`, is a marked
level: the subgroup `coverSubgroup f p n`, the abelian variety `(J_n)_K`, the normalized Abel point
`b_n` at the generic point, and its values at the marks. For `b ≤ n` the pushforward
`π_* : J_n → J_b`, base changed to `K`, carries the value of level `n` at each mark to `d ≠ 0`
times the value of level `b` there.

Proof.
* The subgroup `coverSubgroup f p n` is open (`isOpen_coverSubgroup`), contains the section, and
  its geometric part `Δ_n` is normal and contains the closed commutator subgroup.
* The points `b_n` and the norm relations `π_* b_n = d · b_b` over `Ω` are
  `exists_normalizedAbel`. Through `(J_n)_K(Ω) = J_n(Ω)` (`baseChangePointEquiv`), `b_n` is fixed
  by the preimage of `coverSubgroup f p n`, since that fixes `E(C_n)` (`galAlgHomE_coverEmb`).
  It is defined over `E` (`IsDescendedValue`): for `τ ∈ Gal(Ω_{FE}/FE)` in the preimage of
  `coverSubgroup D.fE p n`, `e ∘ τ ∘ e⁻¹` fixes `coverEmb(E(C_n))`, since `τ` fixes `E(C_n)`.
* Take a mark `Z_w` at every finite place `w` (`HasMarkedPlaces.nonempty_markedPlace`), the same
  for all levels. The value of level `n` at `w` is the point of `(J_n)_K(K_w)` whose geometric point
  is the specialization of `b_n` at `Z_w` (`MarkedPlace.localValue`). Specialization commutes with
  `π_*`, so the norm relation passes to the values at the marks
  (`MarkedPlace.homPoint_localValue`). -/
theorem exists_towerLevels_homPoint (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) {f : GK K F → Pi1 K F} (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} (hmarks : HasMarkedPlaces φ f)
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) (p : ℕ) [Fact p.Prime]
    (𝒞 : CoverTower D.fE p) :
    ∃ C : ℕ → MarkedLevel φ f, (∀ n, D.IsTowerLevel 𝒞 n (C n)) ∧
      ∀ b n, b ≤ n → ∃ (h : (C n).J.sch ⟶ (C b).J.sch) (_ : IsMonHom h) (d : ℕ), d ≠ 0 ∧
        ∀ w, AV.homPoint h _ ((C n).y w) = d • (C b).y w := by
  obtain ⟨b, hbab, hbfix, hbnorm⟩ := D.exists_normalizedAbel hg p 𝒞
  have hab' (n : ℕ) (g h : GK K F) : f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n :=
    closure_commutator_le_abelianLevel p n (hab g h)
  let Z (w : HeightOneSpectrum (𝓞 K)) : MarkedPlace φ f (SAV.Place.finite w) :=
    (hmarks.nonempty_markedPlace hF hg w).some
  let e (n : ℕ) := baseChangePointEquiv (ofTC (𝒞.𝒥 n).J) (k := K) (Ω F)
  let a (n : ℕ) : ((ofTC (𝒞.𝒥 n).J).baseChange K).Point (Ω F) := (e n).symm (b n)
  have hfix (n : ℕ) (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ coverSubgroup f p n) :
      ((ofTC (𝒞.𝒥 n).J).baseChange K).map (σ.toAlgHom.restrictScalars K) (a n) = a n := by
    apply (e n).injective
    rw [baseChangePointEquiv_map, AddEquiv.apply_symm_apply]
    exact hbfix n (AlgEquiv.ofBijective (galAlgHomE (E := E) σ) σ.bijective)
      fun x ↦ D.galAlgHomE_coverEmb hres hab p n hσ x
  let C (n : ℕ) : MarkedLevel φ f :=
    MarkedLevel.ofFixed Z ⟨coverSubgroup f p n, isOpen_coverSubgroup hF f hcont hres p n (hab' n)⟩
      (mem_coverSubgroup f p n) (coverSubgroup_inf_ker_normal f hres p n (hab' n))
      ((closure_commutator_le_abelianLevel p n).trans (abelianLevel_le_coverSubgroup f p n))
      _ (a n) (hfix n)
  refine ⟨C, fun n ↦ ⟨rfl, rfl, ?_, ?_⟩, fun m n _ ↦ ?_⟩
  · change D.IsTowerAbelValue 𝒞 n ((e n) ((e n).symm (b n)))
    rw [AddEquiv.apply_symm_apply]
    exact hbab n
  · change D.IsDescendedValue 𝒞 n ((e n) ((e n).symm (b n)))
    rw [AddEquiv.apply_symm_apply]
    intro τ hτ
    refine hbfix n (AlgEquiv.ofBijective (D.galConj τ)
      ((D.e.bijective.comp τ.bijective).comp D.e.symm.bijective)) fun x ↦ ?_
    change D.e (τ (D.e.symm (D.e (algebraMap (coverField D.fE p n) (Ω D.FE) x)))) =
      D.e (algebraMap (coverField D.fE p n) (Ω D.FE) x)
    rw [RingEquiv.symm_apply_apply]
    exact congrArg D.e ((IntermediateField.mem_fixedField_iff _ _).mp x.2 τ hτ)
  · obtain ⟨h, _, d, hd, hh⟩ := hbnorm m n ‹_›
    refine ⟨baseChangeHom h, isMonHom_baseChangeHom h, d, hd, fun w ↦ ?_⟩
    refine (Z w).homPoint_localValue (baseChangeHom h) (mem_coverSubgroup f p n)
      (mem_coverSubgroup f p m) (hfix n) (hfix m) ?_
    apply (e m).injective
    rw [baseChangePointEquiv_homPoint, AddEquiv.apply_symm_apply, map_nsmul,
      AddEquiv.apply_symm_apply, hh]

/-- **The marked levels of the descended tower** (cuttest.tex l.25–29 and l.64–70; the
tower over `E` pulls back to the one over `K`, cutjoint.tex l.170–173). Let `C n` be level `n` of
the tower `𝒞` of the descended section, pulled back to `K`: the subgroup `coverSubgroup f p n`
(by `compat`, the base change of the cover `C_n` to `K` is the cover of `coverSubgroup f p n`),
the abelian variety
`(J_n)_K`, the normalized Abel point `b_n = (2g_n − 2)·η − K_{C_n}` at the generic point, and its
values at the marks (`hmarks`). The value at a mark depends only on the point of `C_n(K_w)` that
the mark gives, and that point is determined by the section (Kummer injectivity), so the values
at different levels are compatible. `b_n` is a morphism over `E`, so its generic value is defined
over `E`.

Proof. For `b ≤ n` the pushforward `π_* : J_n → J_b` carries the value of `C n` at each mark to
`d = p^{2g(n−b)}` times the value of `C b` (`exists_towerLevels_homPoint`). Applying `π_*` to the
logarithm relation at level `n` and dividing by `d` gives one at level `b`, with the points
`π_* P` for `P ∈ J_n(K)` (`JointLogTest.of_homPoint`). -/
theorem exists_towerLevels (ci : ClassicalInputs) (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) {f : GK K F → Pi1 K F} (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} (hmarks : HasMarkedPlaces φ f)
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) (p : ℕ) [Fact p.Prime]
    (𝒞 : CoverTower D.fE p) :
    ∃ C : ℕ → MarkedLevel φ f, (∀ n, D.IsTowerLevel 𝒞 n (C n)) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (b n : ℕ), b ≤ n → JointLogTest (C n).J (C n).y ℓ →
        JointLogTest (C b).J (C b).y ℓ := by
  obtain ⟨C, hC, hnorm⟩ := D.exists_towerLevels_homPoint hF hg hcont hres hab hmarks p 𝒞
  refine ⟨C, hC, fun ℓ _ b n hbn htest ↦ ?_⟩
  obtain ⟨h, _, d, hd, hy⟩ := hnorm b n hbn
  exact htest.of_homPoint h hd hy

/-- The embedding of the function field of the descended curve `X` into `Ω`, through `e`. -/
noncomputable def baseEmb {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) : D.FE →ₐ[E] Ω F where
  toRingHom := (D.e : Ω D.FE →+* Ω F).comp (algebraMap D.FE (Ω D.FE))
  commutes' a := by
    change D.e (algebraMap D.FE (Ω D.FE) (algebraMap E D.FE a)) = algebraMap K (Ω F) (a : K)
    rw [D.e_constants]

/-- The value of the Abel map of `X` based at the generic point (`JacobianData.genericAbel`) at a
constant point `q`, over `Ω` through `e` and `κ`. Up to sign and a constant this is the Abel point
of the generic point of `X`, whose `p^b`-th roots generate the cover `C_b` over `K̄ F`, since that
cover is the pullback of `[p^b]` by the Abel map (`Standard.AbelianCoverPullback`). -/
noncomputable def abelXValue {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) {p : ℕ} [Fact p.Prime]
    (𝒞 : CoverTower D.fE p)
    (q : SAV.spec E (AlgebraicClosure E) ⟶ 𝒞.X.toOver)
    (κ : AlgebraicClosure E →ₐ[E] Ω F) : (ofTC 𝒞.𝒥X.J).Point (Ω F) :=
  abelValue (ofTC 𝒞.𝒥X.J) (𝒞.𝒥X.genericAbel 𝒞.ηX) D.baseEmb (SAV.specMap κ ≫ q)

/-- **The joint monodromy over a locus separates the coordinates through `ℋ`** ((eq:lonesep),
layerfinite.tex l.39–64). For any two coordinates `ι ≠ ι'` some member `H ∈ ℋ` has the following
property at every level `b` and every point `y` of the cover space over `x`: for every `t ∈ H`
some family `g` of deck transformations fixes `y`, acts trivially on the cover in the coordinate
`ι'`, and acts on the cover in the coordinate `ι` as the deck transformation of `t mod p^b`. In
the draft: `H` lies in the projection to the coordinate `ι` of the elements of the monodromy
`H_∞` whose `ι'`-coordinate is zero.

The deck transformation of `t` is read off on the `p^b`-th roots of the Abel point of `X`, which
it translates by `t` (the cover is the pullback of `[p^b]` by the Abel map). This does not depend
on the coordinate: the conjugate covers are the same rings with the constants twisted
(`LevelRing`), and a deck transformation fixes the constants. -/
def Separates {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) {p : ℕ} [Fact p.Prime]
    (𝒞 : CoverTower D.fE p) (x : TowerSpace K F E)
    (ℋ : Set (Submodule ℤ_[p] 𝒞.T)) : Prop :=
  ∃ (κ : AlgebraicClosure E →ₐ[E] Ω F) (q : SAV.spec E (AlgebraicClosure E) ⟶ 𝒞.X.toOver),
    ∀ ι ι' : Coord K F E, ι ≠ ι' → ∃ H ∈ ℋ, ∀ (b : ℕ) (s : Coord K F E → Bool)
      (y : LevelSpace K F E (coverSubgroup f p b) s), levelProj _ s y = x → ∀ t ∈ H,
      ∃ g : Coord K F E → levelDeck K F (coverSubgroup f p b),
        PrimeSpectrum.comap (levelDeckMap s g) y = y ∧
        (∀ a ∈ levelGeom K F (coverSubgroup f p b), (g ι' : Gal(Ω F / F)) a = a) ∧
        ∀ Φ : (ofTC 𝒞.𝒥X.J).Point (Ω F), p ^ b • Φ = D.abelXValue 𝒞 q κ →
          (ofTC 𝒞.𝒥X.J).map (galAlgHomE (g ι : Gal(Ω F / F))) Φ =
            Φ + (ofTC 𝒞.𝒥X.J).map κ (TauCeti.TateModule.proj b t).1

/-- The function field `κ(η)` of a locus `η` of a chart. -/
def LocusField {E : IntermediateField ℚ K} {s : Coord K F E → Bool}
    (η : PrimeSpectrum (ChartRing K F E s)) : Type :=
  η.asIdeal.ResidueField

noncomputable instance {E : IntermediateField ℚ K} {s : Coord K F E → Bool}
    (η : PrimeSpectrum (ChartRing K F E s)) : Field (LocusField η) :=
  inferInstanceAs (Field η.asIdeal.ResidueField)

noncomputable instance {E : IntermediateField ℚ K} {s : Coord K F E → Bool}
    (η : PrimeSpectrum (ChartRing K F E s)) : Algebra (ChartRing K F E s) (LocusField η) :=
  inferInstanceAs (Algebra (ChartRing K F E s) η.asIdeal.ResidueField)

noncomputable instance {E : IntermediateField ℚ K} {s : Coord K F E → Bool}
    (η : PrimeSpectrum (ChartRing K F E s)) : Algebra (Kbar K F) (LocusField η) :=
  inferInstanceAs (Algebra (Kbar K F) η.asIdeal.ResidueField)

/-- The constants of the conjugate coordinate `ι`: the isomorphism `κ₀ : Ē → K̄` followed by
`ι.aut`, an `E`-algebra map when `E` acts on `K̄` through `ι`. -/
noncomputable def coordTransport {E : IntermediateField ℚ K} (ι : Coord K F E)
    (κ₀ : AlgebraicClosure E →ₐ[E] Kbar K F) :
    AlgebraicClosure E →ₐ[E] Twist (ι : E →+* Kbar K F).toRatAlgHom (Kbar K F) where
  toRingHom := ι.aut.toRingHom.comp κ₀.toRingHom
  commutes' e := by
    change ι.aut (κ₀ (algebraMap E _ e)) = algebraMap (Kbar K F) (Kbar K F) (ι e)
    rw [κ₀.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    exact Coord.aut_apply_embedding ι e

/-- `j` extends the coordinate `ι` of the locus `η` to the function field of `X`: on a fraction
`b₁ / b₂` of elements of the chart it is the quotient of their coordinates in the function field
of the locus. Fractions are needed: the chart is the integral closure of `K[u]` for some `u ∈ F`,
and `e(FE)` may meet it only in the constants. For a nondegenerate locus this determines `j`,
since the chart has fraction field `K̄ F` (`geomChart_isFractionRing`) and its coordinates are
nonzero in `κ(η)`. -/
def IsCoordEmb {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) {s : Coord K F E → Bool}
    (η : PrimeSpectrum (ChartRing K F E s)) (ι : Coord K F E)
    (j : D.FE →ₐ[E] Twist (ι : E →+* Kbar K F).toRatAlgHom (LocusField η)) : Prop :=
  ∀ (a : D.FE) (b₁ b₂ : ConjRing K F (s ι) ι), D.baseEmb a * b₂.val = b₁.val →
    (show LocusField η from j a) *
        algebraMap (ChartRing K F E s) (LocusField η) (chartCoord s ι b₂) =
      algebraMap (ChartRing K F E s) (LocusField η) (chartCoord s ι b₁)

/-- The Abel value of the coordinate `ι`: `AJ(j)` in `J_X^ι(L)`, based at the constant point `q`
moved to the coordinate `ι` by `coordTransport ι κ₀`. -/
noncomputable def coordAbel {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) {p : ℕ} [Fact p.Prime]
    (𝒞 : CoverTower D.fE p) {L : Type} [Field L] [Algebra (Kbar K F) L] (ι : Coord K F E)
    (κ₀ : AlgebraicClosure E →ₐ[E] Kbar K F)
    (q : SAV.spec E (AlgebraicClosure E) ⟶ 𝒞.X.toOver)
    (j : D.FE →ₐ[E] Twist (ι : E →+* Kbar K F).toRatAlgHom L) :
    ((ofTC 𝒞.𝒥X.J).conj (ι : E →+* Kbar K F).toRatAlgHom).Point L :=
  (conjTwistEquiv (ι : E →+* Kbar K F).toRatAlgHom L (ofTC 𝒞.𝒥X.J)).symm
    (abelValue (ofTC 𝒞.𝒥X.J) (𝒞.𝒥X.genericAbel 𝒞.ηX) j
      (specMap (AV.twistMap (ι : E →+* Kbar K F).toRatAlgHom (Algebra.ofId (Kbar K F) L)) ≫
        specMap (coordTransport ι κ₀) ≫ q))

/-- The submodule `p^c T_p C` of `T` for an abelian subvariety `C` of the conjugate `J_X^ι`,
moved to the identity coordinate through `coordTransport ι κ₀`. -/
noncomputable def transportTate {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} {E : IntermediateField ℚ K} (D : MarkDescent φ f E) {p : ℕ}
    [Fact p.Prime] (𝒞 : CoverTower D.fE p) (ι : Coord K F E)
    (κ₀ : AlgebraicClosure E →ₐ[E] Kbar K F)
    (C : Subvariety ((ofTC 𝒞.𝒥X.J).conj (ι : E →+* Kbar K F).toRatAlgHom)) (c : ℕ) :
    Submodule ℤ_[p] 𝒞.T :=
  ((C.tateSubmodule p).comap (TauCeti.TateModule.mapLinearMap
    (((conjTwistEquiv (ι : E →+* Kbar K F).toRatAlgHom (Kbar K F)
      (ofTC 𝒞.𝒥X.J)).symm.toAddMonoidHom).comp
      ((ofTC 𝒞.𝒥X.J).map (coordTransport ι κ₀))))).map ((p ^ c) • LinearMap.id)

/-- **The coordinates of a nondegenerate locus extend to the function field** (draft §7, before
Lemma 7.1: the locus projects dominantly to each coordinate curve). For a nondegenerate locus `η`
of a chart, the coordinate `ι` extends to an embedding `j` of the function field of `X` into the
function field of the locus, and `j` generates the coordinate field `coordField η ι` over `K̄`.

Proof: the coordinate map of the chart `ConjRing (s ι) ι → κ(η)` is injective
(nondegeneracy), so it extends to the fraction field `K̄ F` of the Dedekind chart
(`geomChart_isFractionRing`), which contains `e(FE)`; `j` is its restriction to `e(FE)`, and it
satisfies `IsCoordEmb` by construction. Both fields in the second claim are the image of `K̄ F`:
the coordinate field is generated by the chart, and `K̄ F` by `e(FE)` over `K̄`
(`D.generates`), on which the extension is `ι.aut`.
Proof: from `exists_geomField_hom`, `geomField_le_closure` and `fieldRange_le_of_le_closure`. -/
theorem exists_coordEmb {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (hF : IsCurveFunctionField K F) (D : MarkDescent φ f E)
    {s : Coord K F E → Bool} {η : PrimeSpectrum (ChartRing K F E s)} (hη : Nondegenerate η)
    (ι : Coord K F E) :
    ∃ j : D.FE →ₐ[E] Twist (ι : E →+* Kbar K F).toRatAlgHom (LocusField η),
      D.IsCoordEmb η ι j ∧
      (IntermediateField.adjoin (Kbar K F)
        (Set.range fun a ↦ (j a : (LocusField η)))).toSubfield = coordField η ι := by
  -- the coordinate `ι` on `K̄ F`, the fraction field of the chart
  obtain ⟨g, hg, hc, hrange⟩ := exists_geomField_hom hF η ι (hη.1 ι)
  have hk : (Kbar K F).toSubfield ≤ geomField K F := le_sup_left
  have hmem (a : D.FE) : D.baseEmb a ∈ geomField K F := by
    obtain ⟨y, hy⟩ := D.e_field a
    change D.e (algebraMap D.FE (Ω D.FE) a) ∈ geomField K F
    rw [hy]
    exact (le_sup_right : (algebraMap F (Ω F)).fieldRange ≤ geomField K F) ⟨y, rfl⟩
  -- `j` is its restriction to `e(FE)`; on `E` it is `ι.aut`, that is, `ι`
  let j₀ : D.FE →+* LocusField η :=
    g.comp (D.baseEmb.toRingHom.codRestrict (geomField K F) hmem)
  let j : D.FE →ₐ[E] Twist (ι : E →+* Kbar K F).toRatAlgHom (LocusField η) :=
    { toRingHom := j₀
      commutes' := fun e ↦ by
        have h1 : D.baseEmb (algebraMap E D.FE e) =
            ((algebraMap K (Kbar K F) (e : K) : Kbar K F) : Ω F) :=
          (D.baseEmb.commutes e).trans
            (IsScalarTower.algebraMap_apply K (Kbar K F) (Ω F) (e : K))
        change g ⟨D.baseEmb (algebraMap E D.FE e), hmem _⟩ =
          algebraMap (Kbar K F) η.asIdeal.ResidueField (ι e)
        have h2 := hc (algebraMap K (Kbar K F) (e : K)) (h1 ▸ hmem _)
        rw [Coord.aut_apply_embedding] at h2
        exact (congrArg g (Subtype.ext h1)).trans h2 }
  refine ⟨j, fun a b₁ b₂ hab ↦ ?_, ?_⟩
  · change g ⟨D.baseEmb a, hmem a⟩ *
        algebraMap (ChartRing K F E s) η.asIdeal.ResidueField (chartCoord s ι b₂) =
      algebraMap (ChartRing K F E s) η.asIdeal.ResidueField (chartCoord s ι b₁)
    rw [← hg b₂ b₂.val_mem_geomField, ← hg b₁ b₁.val_mem_geomField, ← map_mul]
    exact congrArg g (Subtype.ext hab)
  -- both fields are the image of `g`
  · rw [IntermediateField.adjoin_toSubfield]
    change _ = coordField η ι
    rw [← hrange]
    apply le_antisymm
    · refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
      · rintro _ ⟨c, rfl⟩
        refine ⟨⟨((ι.aut.symm c : Kbar K F) : Ω F), hk (ι.aut.symm c).property⟩, ?_⟩
        rw [hc, RingEquiv.apply_symm_apply]
        rfl
      · rintro _ ⟨a, rfl⟩
        exact ⟨_, rfl⟩
    · refine fieldRange_le_of_le_closure g
        (T := (Kbar K F : Set (Ω F)) ∪ Set.range D.baseEmb) ?_ ?_ ?_
      · rintro x (hx | ⟨a, rfl⟩)
        · exact hk hx
        · exact hmem a
      · exact geomField_le_closure D.generates
      · rintro x (hx | ⟨a, rfl⟩)
        · refine Subfield.subset_closure (Or.inl ⟨ι.aut ⟨x, hx⟩, ?_⟩)
          exact (hc ⟨x, hx⟩ _).symm
        · exact Subfield.subset_closure (Or.inr ⟨a, rfl⟩)

/-- **A coordinate of a nondegenerate locus is generic over `K̄`** (draft §7, layerfinite.tex
l.15: the locus "projects dominantly to each listed curve"). The embedding `j` of
`exists_coordEmb` does not take values in `K̄`: the field it generates over `K̄` is not `K̄`.

Proof: by `exists_geomField_hom`, the coordinate `ι` extends to an injective map from `K̄ F` onto
`coordField η ι`, acting by `ι.aut` on `K̄`. If that field were `K̄`, a transcendental element of
`F` would have the same image as a constant, contradicting injectivity. -/
theorem adjoin_coordEmb_ne_bot {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (hF : IsCurveFunctionField K F) (D : MarkDescent φ f E)
    {s : Coord K F E → Bool} {η : PrimeSpectrum (ChartRing K F E s)} (hη : Nondegenerate η)
    {ι : Coord K F E} {j : D.FE →ₐ[E] Twist (ι : E →+* Kbar K F).toRatAlgHom (LocusField η)}
    (hjf : (IntermediateField.adjoin (Kbar K F)
      (Set.range fun a ↦ (j a : (LocusField η)))).toSubfield = coordField η ι) :
    IntermediateField.adjoin (Kbar K F) (Set.range fun a ↦ (j a : (LocusField η))) ≠ ⊥ := by
  intro hbot
  -- the coordinate `ι` on `K̄ F`, the fraction field of the chart
  obtain ⟨g, -, hc, hrange⟩ := exists_geomField_hom hF η ι (hη.1 ι)
  have hk : (Kbar K F).toSubfield ≤ geomField K F := le_sup_left
  -- the coordinate field consists of constants
  have hsub : coordField η ι = (algebraMap (Kbar K F) η.asIdeal.ResidueField).fieldRange := by
    have h := hjf.symm.trans (congrArg IntermediateField.toSubfield hbot)
    exact h
  -- the coordinate of a transcendental element `t` of `F` is a constant `c`
  have : WeilCurves.FunctionField.IsFunctionField K F := hF.isFunctionField
  obtain ⟨t, ht⟩ := WeilCurves.FunctionField.exists_transcendental K F
  have htG : algebraMap F (Ω F) t ∈ geomField K F :=
    (le_sup_right : (algebraMap F (Ω F)).fieldRange ≤ geomField K F) ⟨t, rfl⟩
  obtain ⟨c, hcg⟩ : g ⟨algebraMap F (Ω F) t, htG⟩ ∈
      (algebraMap (Kbar K F) η.asIdeal.ResidueField).fieldRange := by
    rw [← hsub, ← hrange]
    exact ⟨_, rfl⟩
  -- it is also the coordinate of the constant `ι.aut⁻¹ c`, so `t` is a constant
  have hc' := hc (ι.aut.symm c) (hk (ι.aut.symm c).property)
  rw [RingEquiv.apply_symm_apply] at hc'
  have hval : ((ι.aut.symm c : Kbar K F) : Ω F) = algebraMap F (Ω F) t := by
    have h := congrArg Subtype.val (g.injective (hc'.trans hcg))
    exact h
  have halg : IsAlgebraic K (algebraMap F (Ω F) t) := by
    rw [← hval]
    exact mem_algebraicClosure_iff.mp (ι.aut.symm c).property
  exact ht ((isAlgebraic_algebraMap_iff (algebraMap F (Ω F)).injective).mp halg)

open Standard in
/-- **The conjugates of the separating submodules** (layerfinite.tex l.59–63). Let `C` be a
nonzero abelian subvariety of the conjugate `J_X^ι` over `K̄`. The `G_E`-conjugates of the
submodule `p^c T_p C`, moved to `T` through `coordTransport ι κ₀`, are finitely many, and each is
nonzero and closed. In the draft: "These submodules are nonzero by Lemma 7.1. Adjoin their Galois
conjugates … This gives a finite list because all the abelian varieties and homomorphisms are
defined over number fields."

Proof: `coordTransport ι κ₀` is an isomorphism `Ē ≅ K̄` (`K̄` is algebraic over `E`), so it
identifies `T` with `T_p J_X^ι(K̄)` and the action of `G_E` with that of `Aut(K̄/E)`, for `E`
acting through `ι`.
* Finiteness: the `Aut(K̄/E)`-conjugates of the abelian subvariety `C` are finitely many. By
  Poincaré reducibility (`Phase2.exists_subvariety_idempotent`) there are an endomorphism `f`
  and `N > 0` with `f(J(K̄)) ⊆ C(K̄)` and `f = N` on `C(K̄)`; as `C(K̄)` is divisible,
  `C(K̄) = f(J(K̄))`, so `σ(C(K̄)) = (σ f σ⁻¹)(J(K̄))`. An endomorphism has finitely many
  conjugates, since it is defined over a finite extension of `E`:
  `Standard.EndomorphismOrbit.finite_orbit`. It is
  stated for OAI's `AGp`, which `AGp.covered` relates to `AbVar`, as in
  `LogBound.Projection.exists_cartesian`.
* `T_p C` has rank `2 dim C > 0` (`SAV.AbVar.finrank_tateModule` for `C.variety`), and `T` is
  torsion free, so `p^c T_p C ≠ 0`.
* `T_p C` is the set of compatible systems in `C`, which is closed, and the images under `p^c`
  and `integralTateRep τ` of a compact set are compact.

Proof: from `TransportTate.tateSubmodule_transport` and `TransportTate.bijective_of_isAlgebraic`. -/
theorem transportTate_conj {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) {p : ℕ} [Fact p.Prime]
    (𝒞 : CoverTower D.fE p) (ι : Coord K F E) (κ₀ : AlgebraicClosure E →ₐ[E] Kbar K F)
    (C : Subvariety ((ofTC 𝒞.𝒥X.J).conj (ι : E →+* Kbar K F).toRatAlgHom)) (c : ℕ)
    (hC : 0 < C.dim) :
    (Set.range fun τ ↦ (D.transportTate 𝒞 ι κ₀ C c).map
      (integralTateRep (ofTC 𝒞.𝒥X.J) p τ)).Finite ∧
    ∀ τ, (D.transportTate 𝒞 ι κ₀ C c).map (integralTateRep (ofTC 𝒞.𝒥X.J) p τ) ≠ ⊥ ∧
      IsClosed (((D.transportTate 𝒞 ι κ₀ C c).map
        (integralTateRep (ofTC 𝒞.𝒥X.J) p τ) : Submodule ℤ_[p] 𝒞.T) : Set 𝒞.T) := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have : CharZero (Kbar K F) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : Algebra.IsAlgebraic ℚ (Kbar K F) := Algebra.IsAlgebraic.trans ℚ K (Kbar K F)
  have : Algebra.IsAlgebraic E (Kbar K F) := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  exact TransportTate.tateSubmodule_transport _ _ _
    (ι.aut.bijective.comp (TransportTate.bijective_of_isAlgebraic κ₀)) C hC p c _ rfl

/-- **Conjugation by `e` transports the fundamental groups** (implicit in cutjoint.tex l.160–162,
"recovering our section up to conjugacy over $K$"). Conjugation `σ ↦ e⁻¹ σ e` (`conjGal`) carries
`Gal(Ω_F/F)` onto the subgroup of `Gal(Ω_{FE}/FE)` fixing `e⁻¹(K)`, homeomorphically, as
`F = K · e(FE)`. It matches the inertia kernels,
`conjGal⁻¹(inertiaKernel E FE) = inertiaKernel K F`: inertia groups act trivially on the residue
fields, hence fix `Ē ⊇ e⁻¹(K)`, and so lie in the image of `conjGal`, and `e` matches the places
of `Ω_F` over places of `F/K` with those of `Ω_{FE}` over places of `FE/E`. So it induces an
injective continuous homomorphism `ι : π₁(X_K) → π₁(X_E)` that carries `Δ_K` onto `Δ_E` and
identifies `π₁(X_K)` with the preimage of `Gal(Ē/e⁻¹(K))` in `π₁(X_E)`. Here `γ : G_K → G_E` is
conjugation by `e` on the algebraic closures of the constants, which `e` carries onto each other
because `K/E` is finite. These are the hypotheses of `exists_abelian_section_lift`, together with
`ι [σ] = [e⁻¹ σ e]` and the compatibility of `γ` with restriction to the constants.

Proof: from `exists_pi1Hom_of_descent`. -/
theorem exists_conjGal_pi1Hom {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) :
    ∃ (γ : GK K F →* GK E D.FE) (ι : Pi1 K F →ₜ* Pi1 E D.FE),
      Function.Injective γ ∧ Continuous γ ∧ Function.Injective ι ∧
      (∀ x, pi1Res E D.FE (ι x) = γ (pi1Res K F x)) ∧
      (pi1Res K F).ker.map ι.toMonoidHom = (pi1Res E D.FE).ker ∧
      ι.toMonoidHom.range = γ.range.comap (pi1Res E D.FE) ∧
      (∀ σ : Gal(Ω F / F), ι (σ : Pi1 K F) = (conjGal D.e D.e_field σ : Pi1 E D.FE)) ∧
      ∀ σ : Gal(Ω F / F), res E D.FE (conjGal D.e D.e_field σ) = γ (res K F σ) :=
  exists_pi1Hom_of_descent D.e_constants D.e_field D.generates D.curve

/-- **The base change of the descended section** (implicit in cutjoint.tex l.160–162: the
manuscript descends the section, "the normalizer itself is the image of a section over $F$,
recovering our section up to conjugacy over $K$", where the manuscript's `F` is `E` here, and
leaves this converse transport implicit; the conjugacy is absorbed into `e`). Transported along `e`
and restricted to `G_K`, the section `fE` gives a continuous geometrically abelian section `f'`
over `K`, and `f'` agrees with `f` modulo `closure ⁅Δ, Δ⁆`.

For `g ∈ G_K`, `f' g` is the class of `e τ e⁻¹`, for `τ` representing `fE (e⁻¹ g e)`. Then `f'` is
continuous, a section and geometrically abelian since `fE` is, and `D.compat` for `σ = e τ e⁻¹`
gives `f' g · (f g)⁻¹ ∈ closure ⁅Δ, Δ⁆`, as `τ · (fE (res τ))⁻¹ = 1`.

Proof: from `exists_conjGal_pi1Hom`, `exists_abelian_section_lift` and `D.compat`. -/
theorem exists_section_congr {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) :
    ∃ f' : GK K F → Pi1 K F, Continuous f' ∧ (∀ g, pi1Res K F (f' g) = g) ∧
      (∀ g h, f' (g * h) * (f' g * f' h)⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) ∧
      ∀ g, f' g * (f g)⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  obtain ⟨γ, ι, hγi, hγc, hιi, hcomm, hgeom, hrange, hι, hres⟩ := D.exists_conjGal_pi1Hom
  obtain ⟨f', hcont, hsec, hab, hf'⟩ := exists_abelian_section_lift γ hγi hγc ι hιi hcomm hgeom
    hrange D.fE D.continuous_fE D.res_fE D.ab_fE
  refine ⟨f', hcont, hsec, hab, fun g ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (f' g)
  have hσg : res K F σ = g := (congrArg (pi1Res K F) hσ).trans (hsec g)
  have h := (D.compat σ (conjGal D.e D.e_field σ) (apply_conjGal D.e D.e_field σ)).mpr (by
    rw [← hι, hσ, hf', hres, hσg, mul_inv_cancel]
    exact one_mem _)
  rwa [hσ, hσg] at h

/-- **Decomposition groups of the cover space** (layerfinite.tex l.41–44). Let `y` be a point of
the cover space at level `b` over the locus `η`, and `L = κ(η)`. There is a map `e` from the
coordinate ring of the cover to `L̄` with kernel `y` that extends `κ(η) ⊆ L̄` on the chart, and
every `σ ∈ Gal(L̄/L)` is induced on `e` by a family `g` of deck transformations:
`e ∘ g = σ ∘ e`. This is the standard surjectivity of a decomposition group onto the
automorphisms of the residue field extension, for the Galois cover of the chart.

Proof: from `exists_levelResidue_of_res_ker_le` for `U = coverSubgroup f p b`. By
`exists_section_congr`, `f` agrees modulo `closure ⁅Δ, Δ⁆ ⊆ Δ_b` with the base change `f'` of
`fE`, a continuous geometrically abelian section. So `U = coverSubgroup f' p b`
(`coverSubgroup_congr`), which is open (`isOpen_coverSubgroup`) and whose deck transformations
include `Δ` (`res_ker_le_levelDeck_coverSubgroup`). -/
theorem exists_levelResidue {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (hF : IsCurveFunctionField K F) (D : MarkDescent φ f E)
    (p : ℕ) [Fact p.Prime] (b : ℕ) {s : Coord K F E → Bool}
    {η : PrimeSpectrum (ChartRing K F E s)}
    (y : LevelSpace K F E (coverSubgroup f p b) s)
    (hy : PrimeSpectrum.comap (levelChartMap (coverSubgroup f p b) s) y = η) :
    ∃ e : LevelChartRing K F E (coverSubgroup f p b) s →+* AlgebraicClosure (LocusField η),
      RingHom.ker e = y.asIdeal ∧
      e.comp (levelChartMap _ s).toRingHom =
        (algebraMap (LocusField η) (AlgebraicClosure (LocusField η))).comp
          (algebraMap (ChartRing K F E s) (LocusField η)) ∧
      ∀ σ : AlgebraicClosure (LocusField η) ≃ₐ[LocusField η] AlgebraicClosure (LocusField η),
        ∃ g : Coord K F E → levelDeck K F (coverSubgroup f p b),
          e.comp (levelDeckMap s g).toRingHom = (σ : _ →+* _).comp e := by
  obtain ⟨f', hcont, hres, hab, hf'⟩ := D.exists_section_congr
  have hab' (g h : GK K F) := closure_commutator_le_abelianLevel p b (hab g h)
  have hU : coverSubgroup f p b = coverSubgroup f' p b :=
    coverSubgroup_congr fun g ↦ closure_commutator_le_abelianLevel p b (hf' g)
  refine exists_levelResidue_of_res_ker_le hF ?_ ?_ y hy
    (Ideal.ker_algebraMap_residueField η.asIdeal)
  · rw [hU]
    exact isOpen_coverSubgroup hF f' hcont hres p b hab'
  · rw [hU]
    exact res_ker_le_levelDeck_coverSubgroup hF f' hcont hres p b hab'

/-- **The geometric cover is the base change of the descended one** (draft §5, splitglobal.tex
l.9–14, with Lemma 8.2: `F = K · e(FE)`). The isomorphism `e : Ω_{FE} ≃ Ω_F` carries the function
field `M_E` of the cover of `X_Ē` at level `b` for `fE` (`Standard.geometricAbelianField`) onto the
field `levelGeom` of the geometric cover at level `b` for `f`.

Proof:
* `⊆`: `M_E = Ē · coverField fE` (`Standard.adjoin_coverField_eq`), `e(Ē) ⊆ K̄`, and
  `e(coverField fE) ⊆ coverField f` by `apply_coverField`. That needs `f` to be a geometrically
  abelian section, which follows from `D.compat` (`section_of_compat`): for `g ∈ G_K` pick `σ` over
  `g` such that `e⁻¹ σ e` represents a value of `fE`; then `compat` puts `σ` in
  `f(g) · closure ⁅Δ, Δ⁆`.
* `⊇`: `K̄ = e(Ē)`, since `Ē` is algebraically closed, and `coverField f ⊆ e(Fix(Δ_b(X_E)))`:
  for geometric `δ` with image in `Δ_b(X_E)`, the automorphism `e δ e⁻¹` fixes `F = K · e(FE)`
  and has image in `Δ_b(X) ⊆ coverSubgroup f p b` (`conjBack_mem_abelianLevel`). This direction
  avoids the continuity of `f`, which is not given. -/
theorem image_geometricAbelianField {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} {E : IntermediateField ℚ K} (hF : IsCurveFunctionField K F)
    (D : MarkDescent φ f E) (p : ℕ) [Fact p.Prime] (b : ℕ)
    [Algebra (AlgebraicClosure E) (Ω D.FE)] [IsScalarTower E (AlgebraicClosure E) (Ω D.FE)] :
    D.e '' (Standard.geometricAbelianField E D.FE (AlgebraicClosure E) p b : Set (Ω D.FE)) =
      (levelGeom K F (coverSubgroup f p b) : Set (Ω F)) := by
  have he_alg : ∀ z : Ω D.FE, IsAlgebraic E z → IsAlgebraic K (D.e z) :=
    fun _ hz ↦ isAlgebraic_apply_of_constants D.e (algebraMap E K) D.e_constants hz
  have : CharZero (Ω F) := charZero_of_injective_algebraMap (algebraMap K (Ω F)).injective
  have : CharZero (Ω D.FE) :=
    charZero_of_injective_algebraMap (algebraMap E (Ω D.FE)).injective
  have he_alg' : ∀ z : Ω F, IsAlgebraic K z → IsAlgebraic E (D.e.symm z) := fun z hz ↦
    ((hz.restrictScalars ℚ).algHom (D.e.symm : Ω F →+* Ω D.FE).toRatAlgHom).tower_top E
  obtain ⟨hres, hab⟩ :=
    section_of_compat D.compat hF he_alg he_alg' D.generates D.e_field D.res_fE D.ab_fE
  have hEqE := Standard.adjoin_coverField_eq D.curve D.fE D.continuous_fE D.res_fE p b
    (fun g h ↦ closure_commutator_le_abelianLevel p b (D.ab_fE g h)) (AlgebraicClosure E)
  apply Set.Subset.antisymm
  · -- `e(Ē · coverField fE) ⊆ K̄ · coverField f`, by `apply_coverField`
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, ← hEqE] at hx
    let W : Subfield (Ω D.FE) :=
      ((levelGeom K F (coverSubgroup f p b)).toIntermediateField
        fun _ h ↦ levelGeom_inv_mem _ h).toSubfield.comap (D.e : Ω D.FE →+* Ω F)
    have hle : (IntermediateField.adjoin (AlgebraicClosure E)
        (coverField D.fE p b : Set (Ω D.FE))).toSubfield ≤ W := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨a, rfl⟩ | hy)
      · have hz : D.e (algebraMap (AlgebraicClosure E) (Ω D.FE) a) ∈ Kbar K F :=
          mem_algebraicClosure_iff.mpr
            (he_alg _ (Algebra.IsAlgebraic.isAlgebraic (R := E) a).algebraMap)
        exact (levelGeom K F (coverSubgroup f p b)).algebraMap_mem (⟨_, hz⟩ : Kbar K F)
      · show D.e _ ∈ levelGeom K F (coverSubgroup f p b)
        refine Algebra.subset_adjoin ((IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ ↦ ?_)
        exact apply_coverField D.compat D.curve D.continuous_fE D.res_fE D.ab_fE hres hab he_alg
          D.e_field p b hσ ⟨_, hy⟩
    exact hle hx
  · -- `K̄ · coverField f ⊆ e(Ē · Fix(Δ_b))`, by `conjBack_mem_abelianLevel`
    intro y hy
    refine ⟨D.e.symm y, ?_, D.e.apply_symm_apply y⟩
    let M := Standard.geometricAbelianField E D.FE (AlgebraicClosure E) p b
    have hle : (levelGeom K F (coverSubgroup f p b)).toSubring ≤
        M.toSubfield.toSubring.comap (D.e.symm : Ω F →+* Ω D.FE) := by
      rw [levelGeom, Algebra.adjoin_eq_ring_closure, Subring.closure_le]
      rintro _ (⟨c, rfl⟩ | hz)
      · have hc : IsAlgebraic E (D.e.symm (c : Ω F)) :=
          he_alg' _ (mem_algebraicClosure_iff.mp c.2)
        have hci : IsIntegral (AlgebraicClosure E) (D.e.symm (c : Ω F)) :=
          (hc.tower_top (AlgebraicClosure E)).isIntegral
        have hrange :
            D.e.symm (c : Ω F) ∈ Set.range (algebraMap (AlgebraicClosure E) (Ω D.FE)) :=
          (IsAlgClosed.splits
            (minpoly (AlgebraicClosure E) (D.e.symm (c : Ω F)))).mem_range_of_isRoot
            (minpoly.ne_zero hci)
            (by rw [Polynomial.IsRoot, Polynomial.eval_map]; exact minpoly.aeval _ _)
        obtain ⟨a, ha⟩ := hrange
        change D.e.symm (c : Ω F) ∈ M
        rw [← ha]
        exact M.algebraMap_mem a
      · change D.e.symm _ ∈ M
        refine IntermediateField.subset_adjoin _ _
          ((IntermediateField.mem_fixedField_iff _ _).mpr fun δ hδ ↦ ?_)
        have hδ1 : res E D.FE δ = 1 := abelianLevel_le_ker p b hδ
        have h := conjBack_mem_abelianLevel D.compat he_alg' D.generates D.ab_fE p b ⟨δ, hδ1⟩ hδ
        have hfix := (IntermediateField.mem_fixedField_iff _ _).mp hz
          (conjBack D.e he_alg' D.generates ⟨δ, hδ1⟩) (abelianLevel_le_coverSubgroup f p b h)
        rw [conjBack_apply] at hfix
        exact D.e.injective (by rw [hfix, D.e.apply_symm_apply])
    exact hle hy

/-- `e⁻¹ : Ω_F ≃ Ω_{FE}` as an isomorphism of `E`-algebras (`e_constants`). -/
noncomputable def eSymm {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) : Ω F ≃ₐ[E] Ω D.FE :=
  { D.e.symm with
    commutes' := fun a ↦ D.e.symm_apply_eq.mpr (D.e_constants a).symm }

/-- **The cover charts are finite over the charts of the curve** (draft Theorem 7.5,
layerfinite.tex l.3–5: "`𝒴_n = ∏_i C_n^{(i)}` with its finite map to `𝒳`"), at the levels of a
descended section. `f` is not assumed continuous, so `coverSubgroup f p b` need not be open, and
`finite_inclusion_levelChart` does not apply directly.

Proof: `e` carries `M_E = Ē · coverField fE` onto `levelGeom` (`image_geometricAbelianField`,
`Standard.adjoin_coverField_eq`), and `coverField fE` is finite over `FE`
(`finiteDimensional_coverField`, as `fE` is a continuous geometrically abelian section). Since
`e(Ē) ⊆ K̄`, `levelGeom` lies in the compositum `L` of `K̄ · F` with `e(coverField fE)`, which is
finite over `K̄ · F`, and `finite_inclusion_levelChart_of_le` applies. -/
theorem finite_inclusion_levelChart_coverSubgroup {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} {E : IntermediateField ℚ K} (hF : IsCurveFunctionField K F)
    (D : MarkDescent φ f E) (p : ℕ) [Fact p.Prime] (b : ℕ) (c : Bool) :
    (Subalgebra.inclusion
      (geomChart_le_levelChart (coverSubgroup f p b) c)).toRingHom.Finite := by
  have he_alg : ∀ z : Ω D.FE, IsAlgebraic E z → IsAlgebraic K (D.e z) :=
    fun _ hz ↦ isAlgebraic_apply_of_constants D.e (algebraMap E K) D.e_constants hz
  have : CharZero (Ω D.FE) :=
    charZero_of_injective_algebraMap (algebraMap E (Ω D.FE)).injective
  -- an embedding of `Ē` into `Ω_{FE}`
  have : Module.IsTorsionFree E (Ω D.FE) := DivisionSemiring.to_moduleIsTorsionFree
  let κ : AlgebraicClosure E →ₐ[E] Ω D.FE := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure E) (Ω D.FE) := κ.toAlgebra
  have : IsScalarTower E (AlgebraicClosure E) (Ω D.FE) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (κ.commutes a).symm
  have hab (g h : GK E D.FE) : D.fE (g * h) * (D.fE g * D.fE h)⁻¹ ∈ abelianLevel E D.FE p b :=
    closure_commutator_le_abelianLevel p b (D.ab_fE g h)
  have hEqE := Standard.adjoin_coverField_eq D.curve D.fE D.continuous_fE D.res_fE p b hab
    (AlgebraicClosure E)
  have : FiniteDimensional D.FE (coverField D.fE p b) :=
    finiteDimensional_coverField D.curve D.fE D.continuous_fE D.res_fE p b hab
  -- `FE` acts on `Ω_F` and on `K̄ · F` through `e`
  let G := geomField K F
  let : Algebra D.FE (Ω F) := ((D.e : Ω D.FE →+* Ω F).comp (algebraMap D.FE (Ω D.FE))).toAlgebra
  let iG : D.FE →+* G := (algebraMap D.FE (Ω F)).codRestrict G fun x ↦ by
    obtain ⟨y, hy⟩ := D.e_field x
    exact (le_sup_right : (algebraMap F (Ω F)).fieldRange ≤ G) ⟨y, hy.symm⟩
  let : Algebra D.FE G := iG.toAlgebra
  have : IsScalarTower D.FE G (Ω F) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eFE : Ω D.FE →ₐ[D.FE] Ω F := { (D.e : Ω D.FE →+* Ω F) with commutes' := fun _ ↦ rfl }
  let N : IntermediateField D.FE (Ω F) := (coverField D.fE p b).map eFE
  have : FiniteDimensional D.FE N :=
    LinearEquiv.finiteDimensional
      (IntermediateField.equivMap (coverField D.fE p b) eFE).toLinearEquiv
  let L : IntermediateField G (Ω F) := IntermediateField.adjoin G (N : Set (Ω F))
  have : FiniteDimensional G L := Module.rank_lt_aleph0_iff.mp
    ((IntermediateField.adjoin_rank_le_of_isAlgebraic_right G N).trans_lt
      (Module.rank_lt_aleph0 D.FE N))
  refine finite_inclusion_levelChart_of_le hF L (fun x hx ↦ ?_) c
  rw [← SetLike.mem_coe, ← D.image_geometricAbelianField hF p b] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  rw [SetLike.mem_coe, ← hEqE] at hz
  let W : Subfield (Ω D.FE) := L.toSubfield.comap (D.e : Ω D.FE →+* Ω F)
  have hle : (IntermediateField.adjoin (AlgebraicClosure E)
      (coverField D.fE p b : Set (Ω D.FE))).toSubfield ≤ W := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨a, rfl⟩ | hy)
    · have hz : D.e (algebraMap (AlgebraicClosure E) (Ω D.FE) a) ∈ Kbar K F :=
        mem_algebraicClosure_iff.mpr
          (he_alg _ (Algebra.IsAlgebraic.isAlgebraic (R := E) a).algebraMap)
      exact L.algebraMap_mem
        (⟨_, (le_sup_left : (Kbar K F).toSubfield ≤ G) hz⟩ : G)
    · exact IntermediateField.subset_adjoin G _ ⟨_, hy, rfl⟩
  exact hle hz

/-- **The Abel value of `X` read over `Ω_{FE}`**: `e⁻¹` carries `abelXValue = AJ_η(q)` to
`-AJ_q(η)`, the value of the Abel map based at `q` at the generic point of `X`
(`abelValue_abelJacobi_swap`). -/
theorem map_eSymm_abelXValue {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) {p : ℕ} [Fact p.Prime]
    (𝒞 : CoverTower D.fE p) (q : SAV.spec E (AlgebraicClosure E) ⟶ 𝒞.X.toOver)
    (κ : AlgebraicClosure E →ₐ[E] Ω F) :
    (ofTC 𝒞.𝒥X.J).map (D.eSymm : Ω F →ₐ[E] Ω D.FE) (D.abelXValue 𝒞 q κ) =
      -abelValue (ofTC 𝒞.𝒥X.J)
        (𝒞.𝒥X.abelJacobi (AlgebraicClosure E) (𝒞.X.rationalPointOfSpec q))
        ((D.eSymm : Ω F →ₐ[E] Ω D.FE).comp κ)
        (specMap (IsScalarTower.toAlgHom E D.FE (Ω D.FE)) ≫ 𝒞.ηX) := by
  have hbase : (D.eSymm : Ω F →ₐ[E] Ω D.FE).comp D.baseEmb =
      IsScalarTower.toAlgHom E D.FE (Ω D.FE) := by
    ext x
    exact D.e.symm_apply_apply _
  rw [abelXValue, map_abelValue _ _ D.baseEmb _ _ hbase, ← Category.assoc, ← specMap_comp,
    JacobianData.genericAbel,
    abelValue_abelJacobi_baseChange_field 𝒞.𝒥X (IsScalarTower.toAlgHom E D.FE (Ω D.FE)) 𝒞.ηX,
    abelValue_abelJacobi_swap,
    abelValue_abelJacobi_baseChange_field 𝒞.𝒥X ((D.eSymm : Ω F →ₐ[E] Ω D.FE).comp κ) q]

/-- **A deck transformation, read over `Ω_{FE}`**: for `g` in `levelDeck`, `e⁻¹ g e` fixes `FE`
(`e_field`) and the algebraic closure of `E` in `Ω_{FE}`, which `e` carries into `K̄`. -/
theorem exists_conj_of_mem_levelDeck {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} {E : IntermediateField ℚ K} (D : MarkDescent φ f E)
    {U : Subgroup (Pi1 K F)} {g : Gal(Ω F / F)} (hg : g ∈ levelDeck K F U) :
    ∃ τ : Gal(Ω D.FE / D.FE), τ ∈ (res E D.FE).ker ∧ ∀ y, D.e (τ y) = g (D.e y) := by
  have hFE (x : D.FE) : D.e.symm (g (D.e (algebraMap D.FE (Ω D.FE) x))) =
      algebraMap D.FE (Ω D.FE) x := by
    obtain ⟨y, hy⟩ := D.e_field x
    rw [hy, AlgEquiv.commutes, ← hy, RingEquiv.symm_apply_apply]
  let τ : Gal(Ω D.FE / D.FE) :=
    AlgEquiv.ofRingEquiv (f := D.e.trans (g.toRingEquiv.trans D.e.symm)) hFE
  have hτ (y : Ω D.FE) : D.e (τ y) = g (D.e y) := D.e.apply_symm_apply _
  refine ⟨τ, ?_, hτ⟩
  rw [MonoidHom.mem_ker]
  refine AlgEquiv.ext fun c ↦ Subtype.ext ?_
  rw [res_apply_coe]
  apply D.e.injective
  rw [hτ]
  have h1 : IsAlgebraic E (c : Ω D.FE) := mem_algebraicClosure_iff.mp c.2
  have h3 : IsAlgebraic E ((D.eSymm.symm : Ω D.FE →ₐ[E] Ω F) c) :=
    h1.algHom (D.eSymm.symm : Ω D.FE →ₐ[E] Ω F)
  exact hg.1 _ (mem_algebraicClosure_iff.mpr (h3.tower_top K))

/-- **Points over the descended cover field move to the geometric cover field**: by
`image_geometricAbelianField`, `e` maps the function field `M_E` of the cover of `X_Ē` onto
`levelGeom`, so a point over `M_E` gives one over `levelGeom` with the same image under `e`. -/
theorem exists_point_levelGeom {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (hF : IsCurveFunctionField K F) (D : MarkDescent φ f E)
    (p : ℕ) [Fact p.Prime] (b : ℕ) [Algebra (AlgebraicClosure E) (Ω D.FE)]
    [IsScalarTower E (AlgebraicClosure E) (Ω D.FE)] (A : SAV.AbVar E)
    (x : A.Point (Standard.geometricAbelianField E D.FE (AlgebraicClosure E) p b)) :
    ∃ y : A.Point (levelGeom K F (coverSubgroup f p b)),
      A.map (IsScalarTower.toAlgHom E (levelGeom K F (coverSubgroup f p b)) (Ω F)) y =
        A.map (D.eSymm.symm : Ω D.FE →ₐ[E] Ω F)
          (A.map ((Standard.geometricAbelianField E D.FE (AlgebraicClosure E) p b).val.restrictScalars
            E) x) := by
  let M := Standard.geometricAbelianField E D.FE (AlgebraicClosure E) p b
  have h2 := D.image_geometricAbelianField hF p b
  have hmem (m : M) : D.e (m : Ω D.FE) ∈ levelGeom K F (coverSubgroup f p b) := by
    have : D.e (m : Ω D.FE) ∈ (levelGeom K F (coverSubgroup f p b) : Set (Ω F)) :=
      h2 ▸ ⟨m, m.2, rfl⟩
    exact this
  let ψ : M →ₐ[E] levelGeom K F (coverSubgroup f p b) :=
    { toFun := fun m ↦ ⟨D.e (m : Ω D.FE), hmem m⟩
      map_one' := Subtype.ext (map_one D.e)
      map_mul' := fun x y ↦ Subtype.ext (map_mul D.e (x : Ω D.FE) y)
      map_zero' := Subtype.ext (map_zero D.e)
      map_add' := fun x y ↦ Subtype.ext (map_add D.e (x : Ω D.FE) y)
      commutes' := fun a ↦ Subtype.ext
        (((D.eSymm.symm : Ω D.FE →ₐ[E] Ω F).comp (M.val.restrictScalars E)).commutes a) }
  refine ⟨A.map ψ x, ?_⟩
  rw [← SAV.AbVar.map_comp, ← SAV.AbVar.map_comp]
  rfl

/-- **The cover is generated by a root of the Abel value** (layerfinite.tex l.41–44: "the
geometric covers are pullbacks of multiplication by `p^n` by the Abel maps"; splitglobal.tex
l.9–12). Let `Φ` be a `p^b`-th root of `abelXValue` in `J_X(Ω)`. Then `Φ` is defined over the
function field `levelGeom` of the geometric cover at level `b`, and a deck transformation that
fixes `Φ` fixes `levelGeom` pointwise. Together: `levelGeom = K̄ F(Φ)`.

Proof: pass to `FE` through `e`. There the cover is the pullback of `[p^b]` by the Abel map of `X`
over `Ē` at `q` (`Standard.exists_iso_cover_of_coverField`, for the continuous geometrically
abelian section `fE`). Let `M_E` be its function field, and `Ψ ∈ J_X(M_E)` a `p^b`-th root of
`AJ_q(η)` such that an automorphism over `Ē · FE` fixing `Ψ` fixes `M_E`
(`Standard.exists_root_abelValue_geometricAbelianField`, the Kummer theory of the cover).
* `e⁻¹` carries `abelXValue = AJ_η(q)` to `-AJ_q(η)` (`map_eSymm_abelXValue`), so `e⁻¹ Φ = -Ψ + t`
  for a `p^b`-torsion point `t` over `Ē` (`PowAPI.desc`).
* `e` carries `M_E` onto `levelGeom` (`image_geometricAbelianField`), so `Φ` is defined over
  `levelGeom` (`exists_point_levelGeom`).
* A deck transformation `g` fixing `Φ` gives `τ = e⁻¹ g e`, which fixes `FE` and `Ē`
  (`exists_conj_of_mem_levelDeck`), hence `t` and `Ψ`, hence `M_E`; so `g` fixes `levelGeom`. -/
theorem levelGeom_roots {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (hF : IsCurveFunctionField K F) (D : MarkDescent φ f E)
    {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower D.fE p) (b : ℕ)
    (q : SAV.spec E (AlgebraicClosure E) ⟶ 𝒞.X.toOver) (κ : AlgebraicClosure E →ₐ[E] Ω F)
    (Φ : (ofTC 𝒞.𝒥X.J).Point (Ω F)) (hΦ : p ^ b • Φ = D.abelXValue 𝒞 q κ) :
    (∃ Φ₀ : (ofTC 𝒞.𝒥X.J).Point (levelGeom K F (coverSubgroup f p b)),
      (ofTC 𝒞.𝒥X.J).map (IsScalarTower.toAlgHom E (levelGeom K F (coverSubgroup f p b)) (Ω F))
        Φ₀ = Φ) ∧
    ∀ g ∈ levelDeck K F (coverSubgroup f p b), (ofTC 𝒞.𝒥X.J).map (galAlgHomE g) Φ = Φ →
      ∀ a ∈ levelGeom K F (coverSubgroup f p b), g a = a := by
  classical
  let e'' : Ω F →ₐ[E] Ω D.FE := D.eSymm
  let eInv : Ω D.FE →ₐ[E] Ω F := D.eSymm.symm
  let κ' : AlgebraicClosure E →ₐ[E] Ω D.FE := e''.comp κ
  let : Algebra (AlgebraicClosure E) (Ω D.FE) := κ'.toAlgebra
  have : IsScalarTower E (AlgebraicClosure E) (Ω D.FE) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (κ'.commutes a).symm
  have hab (g h : GK E D.FE) : D.fE (g * h) * (D.fE g * D.fE h)⁻¹ ∈ abelianLevel E D.FE p b :=
    closure_commutator_le_abelianLevel p b (D.ab_fE g h)
  -- the Kummer theory of the cover over `Ē`
  obtain ⟨eC, -⟩ := Standard.exists_iso_cover_of_coverField D.curve D.fE D.continuous_fE
    D.res_fE p b hab 𝒞.X 𝒞.ηX ⟨𝒞.flat_ηX, 𝒞.mono_ηX⟩ 𝒞.𝒥X (𝒞.C b) (𝒞.ηC b)
    ⟨𝒞.flat_ηC b, 𝒞.mono_ηC b⟩ (𝒞.π b) (𝒞.ηC_π b) (𝒞.X.rationalPointOfSpec q)
  obtain ⟨Ψ, hΨ, hfix⟩ := Standard.exists_root_abelValue_geometricAbelianField D.curve 𝒞.X 𝒞.ηX
    ⟨𝒞.flat_ηX, 𝒞.mono_ηX⟩ 𝒞.𝒥X (AlgebraicClosure E) q p b ((𝒞.C b).baseChangeCurve _) eC
  let M := Standard.geometricAbelianField E D.FE (AlgebraicClosure E) p b
  obtain ⟨Ψ', hΨ'⟩ : ∃ Ψ', (ofTC 𝒞.𝒥X.J).map (M.val.restrictScalars E) Ψ = Ψ' := ⟨_, rfl⟩
  rw [hΨ'] at hΨ hfix
  obtain ⟨Φ', hΦ'⟩ : ∃ Φ', (ofTC 𝒞.𝒥X.J).map e'' Φ = Φ' := ⟨_, rfl⟩
  -- `e⁻¹ Φ = -Ψ + t` with `t` torsion over `Ē`
  have hpow : p ^ b • Φ' = -(p ^ b • Ψ') := by
    rw [hΨ, ← hΦ', ← map_nsmul, hΦ]
    exact D.map_eSymm_abelXValue 𝒞 q κ
  have htor : p ^ b • (Φ' + Ψ') = 0 := by rw [smul_add, hpow, neg_add_cancel]
  obtain ⟨t₀, -, ht₀⟩ := PowAPI.desc (ofTC 𝒞.𝒥X.J) (pow_pos (Fact.out : p.Prime).pos b) κ'
    (Φ' + Ψ') htor
  have hjM : (M.val.restrictScalars E).comp (IsScalarTower.toAlgHom E (AlgebraicClosure E) M) =
      κ' := by
    ext
    rfl
  -- the base change along `e`
  obtain ⟨Φ₀, hΦ₀⟩ := D.exists_point_levelGeom hF p b (ofTC 𝒞.𝒥X.J)
    (-Ψ + (ofTC 𝒞.𝒥X.J).map (IsScalarTower.toAlgHom E (AlgebraicClosure E) M) t₀)
  refine ⟨⟨Φ₀, ?_⟩, ?_⟩
  · have hinv : eInv.comp e'' = AlgHom.id E (Ω F) := AlgEquiv.symm_comp D.eSymm
    have h3 : (ofTC 𝒞.𝒥X.J).map (M.val.restrictScalars E)
        ((ofTC 𝒞.𝒥X.J).map (IsScalarTower.toAlgHom E (AlgebraicClosure E) M) t₀) = Φ' + Ψ' := by
      rw [← SAV.AbVar.map_comp, hjM, ht₀]
    rw [hΦ₀, map_add, map_neg, h3, hΨ', show -Ψ' + (Φ' + Ψ') = Φ' by abel, ← hΦ',
      ← SAV.AbVar.map_comp, hinv, SAV.AbVar.map_id]
  · intro g hg hgΦ a ha
    obtain ⟨τ, hτres, hτ⟩ := D.exists_conj_of_mem_levelDeck hg
    let τE : Ω D.FE →ₐ[E] Ω D.FE := τ.toAlgHom.restrictScalars E
    have hfixK (y : Ω D.FE) (hy : y ∈ Kbar E D.FE) : τ y = y := by
      have h := congrArg (fun σ : GK E D.FE ↦ ((σ ⟨y, hy⟩ : Kbar E D.FE) : Ω D.FE))
        (MonoidHom.mem_ker.mp hτres)
      simpa only [res_apply_coe, AlgEquiv.one_apply] using h
    have hτe : τE.comp e'' = e''.comp (galAlgHomE g) := by
      ext y
      change τ (D.e.symm y) = D.e.symm (g y)
      rw [RingEquiv.eq_symm_apply, hτ, RingEquiv.apply_symm_apply]
    have hτκ : τE.comp κ' = κ' := by
      ext c
      exact hfixK _ (mem_algebraicClosure_iff.mpr
        ((Algebra.IsAlgebraic.isAlgebraic c).algHom κ'))
    have hΦfix : (ofTC 𝒞.𝒥X.J).map τE Φ' = Φ' := by
      rw [← hΦ', ← SAV.AbVar.map_comp, hτe, SAV.AbVar.map_comp, hgΦ]
    have hΨfix : (ofTC 𝒞.𝒥X.J).map τE Ψ' = Ψ' := by
      have : Ψ' = (ofTC 𝒞.𝒥X.J).map κ' t₀ - Φ' := by rw [ht₀]; abel
      rw [this, map_sub, hΦfix, ← SAV.AbVar.map_comp, hτκ]
    have hMfix := hfix τ hτres hΨfix
    have ha' : a ∈ D.e '' (M : Set (Ω D.FE)) := by
      rw [D.image_geometricAbelianField hF p b]
      exact ha
    obtain ⟨m, hm, rfl⟩ := ha'
    rw [← hτ, hMfix m hm]

open Classical in
/-- **The coordinate of a point over a nondegenerate locus is injective on the cover's chart.**
Let `e` map the coordinate ring of the cover into a field `R`, extending the function field of `η`
on the chart. Its factor `ι` is injective: the coordinate `ι` of `η` is injective on
`ConjRing (s ι) ι` (`Nondegenerate`), `levelChart (s ι)` is integral over it, and a prime of a
ring integral over a domain that lies over `0` is `0`. -/
theorem injective_levelCoord {E : IntermediateField ℚ K} {U : Subgroup (Pi1 K F)}
    {s : Coord K F E → Bool} {η : PrimeSpectrum (ChartRing K F E s)} (hη : Nondegenerate η)
    {R : Type} [Field R] [Algebra (MarkDescent.LocusField η) R]
    (e : LevelChartRing K F E U s →+* R)
    (he : e.comp (levelChartMap U s).toRingHom =
      (algebraMap (MarkDescent.LocusField η) R).comp
        (algebraMap (ChartRing K F E s) (MarkDescent.LocusField η)))
    (ι : Coord K F E) :
    Function.Injective (e.comp (PiTensorProduct.singleAlgHom (R := Kbar K F)
      (A := fun ι ↦ LevelRing K F E U (s ι) ι) ι).toRingHom) := by
  set f := e.comp (PiTensorProduct.singleAlgHom (R := Kbar K F)
      (A := fun ι ↦ LevelRing K F E U (s ι) ι) ι).toRingHom with hf
  let : Algebra (ConjRing K F (s ι) ι) (LevelRing K F E U (s ι) ι) :=
    (conjRingToLevelRing U (s ι) ι).toRingHom.toAlgebra
  have : IsDomain (LevelRing K F E U (s ι) ι) :=
    inferInstanceAs (IsDomain (levelChart K F U (s ι)))
  have : Nontrivial (ConjRing K F (s ι) ι) := inferInstanceAs (Nontrivial (geomChart K F (s ι)))
  have hint : Algebra.IsIntegral (ConjRing K F (s ι) ι) (LevelRing K F E U (s ι) ι) := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨p, hp, hpx⟩ := (x : levelChart K F U (s ι)).2.1
    refine ⟨p, hp, Subtype.val_injective ?_⟩
    exact (Polynomial.hom_eval₂ p _ (levelChart K F U (s ι)).val.toRingHom x).trans hpx
  have hcomp : f.comp (algebraMap (ConjRing K F (s ι) ι) (LevelRing K F E U (s ι) ι)) =
      ((algebraMap (MarkDescent.LocusField η) R).comp
        (algebraMap (ChartRing K F E s) (MarkDescent.LocusField η))).comp
          (chartCoord s ι).toRingHom := by
    rw [← he]
    ext a
    change e _ = e (levelChartMap U s (chartCoord s ι a))
    rw [levelChartMap_chartCoord]
    rfl
  refine (RingHom.injective_iff_ker_eq_bot f).mpr
    (Ideal.eq_bot_of_under_eq_bot (R := ConjRing K F (s ι) ι) ?_)
  change Ideal.comap (algebraMap (ConjRing K F (s ι) ι) (LevelRing K F E U (s ι) ι))
    (RingHom.ker f) = ⊥
  rw [RingHom.comap_ker, hcomp, ← RingHom.comap_ker, RingHom.ker_comp_of_injective _
    (algebraMap (MarkDescent.LocusField η) R).injective]
  exact (congrArg (Ideal.comap (chartCoord s ι).toRingHom)
    (Ideal.ker_algebraMap_residueField (I := η.asIdeal))).trans (hη.1 ι)

/-- `e(FE)` lies in the function field of the cover. -/
theorem baseEmb_mem_levelGeom {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) (U : Subgroup (Pi1 K F)) (a : D.FE) :
    D.baseEmb a ∈ levelGeom K F U := by
  obtain ⟨y, hy⟩ := D.e_field a
  change D.e (algebraMap D.FE (Ω D.FE) a) ∈ _
  rw [hy]
  exact Algebra.subset_adjoin ((levelFixedField K F U).algebraMap_mem y)

/-- The embedding of the function field of `X` into the function field of the cover. -/
noncomputable def baseEmbGeom {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) (U : Subgroup (Pi1 K F)) :
    D.FE →ₐ[E] levelGeom K F U where
  toFun a := ⟨D.baseEmb a, D.baseEmb_mem_levelGeom U a⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' c := Subtype.ext (D.baseEmb.commutes c)

/-- **The coordinate `ι` of a point of the cover, on the function field of the cover.** Let `e`
and `g` be as in `exists_levelResidue`. The factor `ι` of `e` extends to an `E`-embedding `ε` of
`levelGeom` into `L̄`, with `E` acting through `ι`. It is `ι.aut` on `K̄`, it is `j` on the
function field of `X` (`IsCoordEmb`, through fractions of chart elements), and it carries the deck
transformation `g ι` to `σ` (`levelDeckMap_single`, and uniqueness in `exists_levelGeom_lift`). -/
theorem exists_levelCoordEmb {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (hF : IsCurveFunctionField K F) (D : MarkDescent φ f E)
    {U : Subgroup (Pi1 K F)} {s : Coord K F E → Bool}
    {η : PrimeSpectrum (ChartRing K F E s)} (hη : Nondegenerate η) (ι : Coord K F E)
    (j : D.FE →ₐ[E] Twist (ι : E →+* Kbar K F).toRatAlgHom (LocusField η))
    (hj : D.IsCoordEmb η ι j)
    (e : LevelChartRing K F E U s →+* AlgebraicClosure (LocusField η))
    (he : e.comp (levelChartMap _ s).toRingHom =
        (algebraMap (LocusField η) (AlgebraicClosure (LocusField η))).comp
          (algebraMap (ChartRing K F E s) (LocusField η)))
    (σ : AlgebraicClosure (LocusField η) ≃ₐ[LocusField η] AlgebraicClosure (LocusField η))
    (g : Coord K F E → levelDeck K F U)
    (hg : e.comp (levelDeckMap s g).toRingHom = (σ : _ →+* _).comp e) :
    ∃ ε : levelGeom K F U →ₐ[E]
        Twist (ι : E →+* Kbar K F).toRatAlgHom (AlgebraicClosure (LocusField η)),
      (∀ z : Kbar K F, ε (algebraMap (Kbar K F) _ z) =
        algebraMap (Kbar K F) (AlgebraicClosure (LocusField η)) (ι.aut z)) ∧
      ε.comp (D.baseEmbGeom U) = (AV.twistMap (ι : E →+* Kbar K F).toRatAlgHom
        (IsScalarTower.toAlgHom (Kbar K F) (LocusField η)
          (AlgebraicClosure (LocusField η)))).comp j ∧
      ε.comp (levelGeomAut (g ι)) = (AV.twistMap (ι : E →+* Kbar K F).toRatAlgHom
        (σ.toAlgHom.restrictScalars (Kbar K F))).comp ε := by
  classical
  set f₀ := e.comp (PiTensorProduct.singleAlgHom (R := Kbar K F)
      (A := fun ι ↦ LevelRing K F E U (s ι) ι) ι).toRingHom with hf₀def
  have hf₀ : Function.Injective f₀ := injective_levelCoord hη e he ι
  obtain ⟨ε, -, hεf, -⟩ := exists_levelGeom_lift hF U (s ι) f₀ hf₀
  -- on the chart of `X`, `ε` is the coordinate of `η`
  have hmemG : ∀ c : ConjRing K F (s ι) ι, c.val ∈ levelGeom K F U := fun c ↦
    (inf_le_right : levelChart K F U (s ι) ≤ levelGeom K F U) (geomChart_le_levelChart U (s ι) c.2)
  have hεb : ∀ c : ConjRing K F (s ι) ι, ε ⟨c.val, hmemG c⟩ =
      algebraMap (LocusField η) (AlgebraicClosure (LocusField η))
        (algebraMap (ChartRing K F E s) (LocusField η) (chartCoord s ι c)) := by
    intro c
    refine (hεf ⟨c.val, geomChart_le_levelChart U (s ι) c.2⟩).trans ?_
    change e (PiTensorProduct.singleAlgHom ι (conjRingToLevelRing U (s ι) ι c)) = _
    rw [← levelChartMap_chartCoord]
    exact congr($he (chartCoord s ι c))
  have hεK : ∀ z : Kbar K F, ε (algebraMap (Kbar K F) _ z) =
      algebraMap (Kbar K F) (AlgebraicClosure (LocusField η)) (ι.aut z) := by
    intro z
    have h1 : algebraMap (Kbar K F) (levelGeom K F U) z =
        ⟨(algebraMap (Kbar K F) (ConjRing K F (s ι) ι) (ι.aut z)).val, hmemG _⟩ :=
      Subtype.ext (by
        change algebraMap (Kbar K F) (Ω F) z =
          algebraMap (Kbar K F) (Ω F) (ι.aut.symm (ι.aut z))
        rw [RingEquiv.symm_apply_apply])
    rw [h1, hεb, AlgHom.commutes]
    rfl
  have hεj : ∀ a, ε (D.baseEmbGeom U a) =
      algebraMap (LocusField η) (AlgebraicClosure (LocusField η)) (j a) := by
    intro a
    let : Algebra (geomChart K F (s ι)) (geomField K F) := geomChartAlgebra K F (s ι)
    have : IsFractionRing (geomChart K F (s ι)) (geomField K F) :=
      geomChart_isFractionRing hF (s ι)
    have hmem : D.baseEmb a ∈ geomField K F := by
      obtain ⟨y, hy⟩ := D.e_field a
      change D.e (algebraMap D.FE (Ω D.FE) a) ∈ _
      rw [hy]
      exact (le_sup_right : (algebraMap F (Ω F)).fieldRange ≤ geomField K F) ⟨y, rfl⟩
    obtain ⟨⟨b₁, b₂⟩, hb⟩ := IsLocalization.surj (nonZeroDivisors (geomChart K F (s ι)))
      (⟨D.baseEmb a, hmem⟩ : geomField K F)
    let c₂ : ConjRing K F (s ι) ι := (b₂ : geomChart K F (s ι))
    let c₁ : ConjRing K F (s ι) ι := b₁
    have hx : D.baseEmb a * c₂.val = c₁.val := congrArg Subtype.val hb
    have hjb := hj a c₁ c₂ hx
    have hne : algebraMap (LocusField η) (AlgebraicClosure (LocusField η))
        (algebraMap (ChartRing K F E s) (LocusField η) (chartCoord s ι c₂)) ≠ 0 := by
      refine (map_ne_zero_iff _
        (algebraMap (LocusField η) (AlgebraicClosure (LocusField η))).injective).mpr fun h0 ↦ ?_
      have h0' : chartCoord s ι c₂ ∈ η.asIdeal :=
        Ideal.algebraMap_residueField_eq_zero (I := η.asIdeal) |>.mp h0
      have hmem2 : c₂ ∈ η.asIdeal.comap (chartCoord s ι) := h0'
      rw [hη.1 ι, Ideal.mem_bot] at hmem2
      exact nonZeroDivisors.coe_ne_zero b₂ hmem2
    have hε2 : ε (D.baseEmbGeom U a) * ε ⟨c₂.val, hmemG c₂⟩ = ε ⟨c₁.val, hmemG c₁⟩ := by
      rw [← map_mul]
      exact congrArg ε (Subtype.ext hx)
    rw [hεb, hεb] at hε2
    apply mul_right_cancel₀ hne
    rw [hε2]
    exact (congrArg (algebraMap (LocusField η) (AlgebraicClosure (LocusField η))) hjb).symm.trans
      (map_mul _ _ _)
  have hεg : ε.comp (levelGeomAut (E := E) (g ι)).toRingHom =
      (σ : AlgebraicClosure (LocusField η) →+* AlgebraicClosure (LocusField η)).comp ε := by
    obtain ⟨ε₁, -, -, huniq⟩ := exists_levelGeom_lift hF U (s ι)
      ((σ : AlgebraicClosure (LocusField η) →+* AlgebraicClosure (LocusField η)).comp f₀)
      (fun x y h ↦ hf₀ (σ.injective h))
    refine (huniq _ fun a ↦ ?_).trans (huniq _ fun a ↦ ?_).symm
    · show ε (levelGeomAut (E := E) (g ι) (Subalgebra.inclusion inf_le_right a)) = σ (f₀ a)
      refine (hεf (levelDeckRing (g ι) (s ι) ι a)).trans ?_
      change e (PiTensorProduct.singleAlgHom ι (levelDeckRing (g ι) (s ι) ι a)) =
        σ (e (PiTensorProduct.singleAlgHom ι a))
      refine (congrArg e (levelDeckMap_single s g ι a).symm).trans ?_
      exact congr($hg (PiTensorProduct.singleAlgHom ι a))
    · exact congrArg σ (hεf a)
  refine ⟨{ ε with
      commutes' := fun c ↦ by
        change ε (algebraMap (Kbar K F) _ (algebraMap K (Kbar K F) (c : K))) = _
        rw [hεK, Coord.aut_apply_embedding]
        rfl }, hεK, AlgHom.ext hεj, AlgHom.ext fun x ↦ congr($hεg x)⟩

/-- The image under a coordinate embedding `ε : G → L̄` of a root over a field `G` is a root of the
Abel value of `j`, provided `ε` is `j` on the function field of `X` and `coordTransport` on
constants (`map_abelValue`, `conjTwistEquiv_symm_map`). -/
theorem smul_conjTwist_map_eq_coordAbel {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} {E : IntermediateField ℚ K} (D : MarkDescent φ f E) {p : ℕ}
    [Fact p.Prime] (𝒞 : CoverTower D.fE p) (n : ℕ) {L : Type} [Field L] [Algebra (Kbar K F) L]
    (κ₀ : AlgebraicClosure E →ₐ[E] Kbar K F)
    (q : SAV.spec E (AlgebraicClosure E) ⟶ 𝒞.X.toOver) (ι : Coord K F E)
    (j : D.FE →ₐ[E] Twist (ι : E →+* Kbar K F).toRatAlgHom L)
    {G : Type} [Field G] [Algebra E G]
    (ε : G →ₐ[E] Twist (ι : E →+* Kbar K F).toRatAlgHom (AlgebraicClosure L))
    (jG : D.FE →ₐ[E] G) (κG : AlgebraicClosure E →ₐ[E] G)
    (hεj : ε.comp jG = (AV.twistMap (ι : E →+* Kbar K F).toRatAlgHom
      (IsScalarTower.toAlgHom (Kbar K F) L (AlgebraicClosure L))).comp j)
    (hεκ : ε.comp κG = ((AV.twistMap (ι : E →+* Kbar K F).toRatAlgHom
      (IsScalarTower.toAlgHom (Kbar K F) L (AlgebraicClosure L))).comp
        (AV.twistMap (ι : E →+* Kbar K F).toRatAlgHom
          (Algebra.ofId (Kbar K F) L))).comp (coordTransport ι κ₀))
    (Φ₀ : (ofTC 𝒞.𝒥X.J).Point G)
    (hroot : n • Φ₀ = abelValue (ofTC 𝒞.𝒥X.J) (𝒞.𝒥X.genericAbel 𝒞.ηX) jG (SAV.specMap κG ≫ q)) :
    n • (conjTwistEquiv (ι : E →+* Kbar K F).toRatAlgHom (AlgebraicClosure L)
      (ofTC 𝒞.𝒥X.J)).symm ((ofTC 𝒞.𝒥X.J).map ε Φ₀) =
      ((ofTC 𝒞.𝒥X.J).conj _).map (IsScalarTower.toAlgHom (Kbar K F) L (AlgebraicClosure L))
        (D.coordAbel 𝒞 ι κ₀ q j) := by
  simp only [coordAbel]
  rw [← map_nsmul, ← map_nsmul, hroot, ← conjTwistEquiv_symm_map,
    map_abelValue _ _ _ _ ε rfl, map_abelValue _ _ _ _ _ rfl, hεj, ← Category.assoc,
    ← SAV.specMap_comp, ← Category.assoc, ← Category.assoc, ← SAV.specMap_comp,
    ← SAV.specMap_comp, hεκ]

/-- If `σ` translates the image of `Φ₀` under the coordinate embedding `ε` by the moved `u`, then an
automorphism of `G` that lifts `σ` through `ε` translates `Φ₀` by `κ_G(u)`: `ε` is injective on
points (`SAV.AbVar.map_injective`). -/
theorem map_eq_add_of_conjTwist {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} {E : IntermediateField ℚ K} (D : MarkDescent φ f E) {p : ℕ}
    [Fact p.Prime] (𝒞 : CoverTower D.fE p) {L : Type} [Field L] [Algebra (Kbar K F) L]
    (κ₀ : AlgebraicClosure E →ₐ[E] Kbar K F) (ι : Coord K F E)
    {G : Type} [Field G] [Algebra E G]
    (ε : G →ₐ[E] Twist (ι : E →+* Kbar K F).toRatAlgHom (AlgebraicClosure L))
    (κG : AlgebraicClosure E →ₐ[E] G) (gG : G →ₐ[E] G)
    (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L)
    (hεg : ε.comp gG = (AV.twistMap (ι : E →+* Kbar K F).toRatAlgHom
        (σ.toAlgHom.restrictScalars (Kbar K F))).comp ε)
    (hεκ : ε.comp κG = (AV.twistMap (ι : E →+* Kbar K F).toRatAlgHom
      (Algebra.ofId (Kbar K F) (AlgebraicClosure L))).comp (coordTransport ι κ₀))
    (u : (ofTC 𝒞.𝒥X.J).Point (AlgebraicClosure E)) (Φ₀ : (ofTC 𝒞.𝒥X.J).Point G)
    (hσ : ((ofTC 𝒞.𝒥X.J).conj (ι : E →+* Kbar K F).toRatAlgHom).map
        (σ.toAlgHom.restrictScalars (Kbar K F))
        ((conjTwistEquiv (ι : E →+* Kbar K F).toRatAlgHom (AlgebraicClosure L)
          (ofTC 𝒞.𝒥X.J)).symm ((ofTC 𝒞.𝒥X.J).map ε Φ₀)) =
      (conjTwistEquiv (ι : E →+* Kbar K F).toRatAlgHom (AlgebraicClosure L)
          (ofTC 𝒞.𝒥X.J)).symm ((ofTC 𝒞.𝒥X.J).map ε Φ₀) +
        ((ofTC 𝒞.𝒥X.J).conj _).map (Algebra.ofId (Kbar K F) _)
          ((conjTwistEquiv (ι : E →+* Kbar K F).toRatAlgHom (Kbar K F) (ofTC 𝒞.𝒥X.J)).symm
            ((ofTC 𝒞.𝒥X.J).map (coordTransport ι κ₀) u))) :
    (ofTC 𝒞.𝒥X.J).map gG Φ₀ = Φ₀ + (ofTC 𝒞.𝒥X.J).map κG u := by
  apply SAV.AbVar.map_injective (ofTC 𝒞.𝒥X.J) ε
  apply (conjTwistEquiv (ι : E →+* Kbar K F).toRatAlgHom (AlgebraicClosure L)
    (ofTC 𝒞.𝒥X.J)).symm.injective
  rw [← SAV.AbVar.map_comp, hεg, SAV.AbVar.map_comp, conjTwistEquiv_symm_map, hσ, map_add,
    map_add, ← SAV.AbVar.map_comp, hεκ, SAV.AbVar.map_comp, conjTwistEquiv_symm_map]

/-- **The deck action read through a coordinate** (layerfinite.tex l.41–44: "the geometric covers
are pullbacks of multiplication by `p^n` by the Abel maps"). Let `e` and `g` be as in
`exists_levelResidue`, so that `e ∘ g = σ ∘ e` for some `σ ∈ Gal(L̄/L)`. Suppose `σ` translates
every `p^b`-th root of the Abel value `AJ(j)` of the coordinate `ι` by the point `u` moved to the
conjugate `J_X^ι` along `coordTransport ι κ₀`. Then `g ι` translates every `p^b`-th root `Φ` of
`abelXValue` by `κ(u)`.

Proof: by `exists_levelCoordEmb`, the factor `ι` of `e` extends to an embedding `ε` of the
function field `levelGeom` of the cover into `L̄`. It is injective because `η` is nondegenerate
(`injective_levelCoord`). It is `ι.aut` on `K̄`, `j` on the function field of `X`, and it carries
`g ι` to `σ`. The root `Φ` is defined over `levelGeom` (`levelGeom_roots`), say `Φ = Φ₀`. Its image
`Q` under `ε` is a root of `AJ(j)` (`smul_conjTwist_map_eq_coordAbel`), so `σ Q = Q + u'`, where
`u'` is the moved `u`. Since `ε` is injective on points, `g ι` translates `Φ₀` by `κ(u)`
(`map_eq_add_of_conjTwist`). -/
theorem map_root_of_levelDeck {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (hF : IsCurveFunctionField K F) (D : MarkDescent φ f E)
    {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower D.fE p) (b : ℕ) {s : Coord K F E → Bool}
    {η : PrimeSpectrum (ChartRing K F E s)} (hη : Nondegenerate η)
    (κ₀ : AlgebraicClosure E →ₐ[E] Kbar K F)
    (q : SAV.spec E (AlgebraicClosure E) ⟶ 𝒞.X.toOver) (ι : Coord K F E)
    (j : D.FE →ₐ[E] Twist (ι : E →+* Kbar K F).toRatAlgHom (LocusField η))
    (hj : D.IsCoordEmb η ι j)
    (e : LevelChartRing K F E (coverSubgroup f p b) s →+* AlgebraicClosure (LocusField η))
    (he : e.comp (levelChartMap _ s).toRingHom =
        (algebraMap (LocusField η) (AlgebraicClosure (LocusField η))).comp
          (algebraMap (ChartRing K F E s) (LocusField η)))
    (σ : AlgebraicClosure (LocusField η) ≃ₐ[LocusField η] AlgebraicClosure (LocusField η))
    (g : Coord K F E → levelDeck K F (coverSubgroup f p b))
    (hg : e.comp (levelDeckMap s g).toRingHom = (σ : _ →+* _).comp e)
    (u : (ofTC 𝒞.𝒥X.J).Point (AlgebraicClosure E))
    (hσ : ∀ Q : ((ofTC 𝒞.𝒥X.J).conj (ι : E →+* Kbar K F).toRatAlgHom).Point
        (AlgebraicClosure (LocusField η)),
      p ^ b • Q = ((ofTC 𝒞.𝒥X.J).conj _).map (IsScalarTower.toAlgHom (Kbar K F)
        (LocusField η) (AlgebraicClosure (LocusField η))) (D.coordAbel 𝒞 ι κ₀ q j) →
      ((ofTC 𝒞.𝒥X.J).conj _).map (σ.toAlgHom.restrictScalars (Kbar K F)) Q =
        Q + ((ofTC 𝒞.𝒥X.J).conj _).map (Algebra.ofId (Kbar K F) _)
          ((conjTwistEquiv (ι : E →+* Kbar K F).toRatAlgHom (Kbar K F) (ofTC 𝒞.𝒥X.J)).symm
            ((ofTC 𝒞.𝒥X.J).map (coordTransport ι κ₀) u)))
    (Φ : (ofTC 𝒞.𝒥X.J).Point (Ω F))
    (hΦ : p ^ b • Φ = D.abelXValue 𝒞 q ((IsScalarTower.toAlgHom E (Kbar K F) (Ω F)).comp κ₀)) :
    (ofTC 𝒞.𝒥X.J).map (galAlgHomE (g ι : Gal(Ω F / F))) Φ =
      Φ + (ofTC 𝒞.𝒥X.J).map ((IsScalarTower.toAlgHom E (Kbar K F) (Ω F)).comp κ₀) u := by
  classical
  let : Field (levelGeom K F (coverSubgroup f p b)) := (isField_levelGeom _).toField
  obtain ⟨⟨Φ₀, hΦ₀⟩, -⟩ := D.levelGeom_roots hF 𝒞 b q _ Φ hΦ
  let ιG := IsScalarTower.toAlgHom E (levelGeom K F (coverSubgroup f p b)) (Ω F)
  let baseEmbG := D.baseEmbGeom (coverSubgroup f p b)
  let gG : levelGeom K F (coverSubgroup f p b) →ₐ[E] levelGeom K F (coverSubgroup f p b) :=
    levelGeomAut (g ι)
  let κG : AlgebraicClosure E →ₐ[E] levelGeom K F (coverSubgroup f p b) :=
    (IsScalarTower.toAlgHom E (Kbar K F) _).comp κ₀
  have hbase : ιG.comp baseEmbG = D.baseEmb := AlgHom.ext fun _ ↦ rfl
  have hκ : ιG.comp κG = (IsScalarTower.toAlgHom E (Kbar K F) (Ω F)).comp κ₀ :=
    AlgHom.ext fun _ ↦ rfl
  have hroot : p ^ b • Φ₀ =
      abelValue (ofTC 𝒞.𝒥X.J) (𝒞.𝒥X.genericAbel 𝒞.ηX) baseEmbG (SAV.specMap κG ≫ q) := by
    apply SAV.AbVar.map_injective (ofTC 𝒞.𝒥X.J) ιG
    rw [map_nsmul, hΦ₀, hΦ, map_abelValue _ _ _ _ ιG hbase, ← Category.assoc,
      ← SAV.specMap_comp, hκ]
    rfl
  obtain ⟨ε', hεK, hεj', hεg⟩ := D.exists_levelCoordEmb hF hη ι j hj e he σ g hg
  have hgG : (galAlgHomE (g ι : Gal(Ω F / F))).comp ιG = ιG.comp gG := AlgHom.ext fun _ ↦ rfl
  have hεκ : ε'.comp κG = ((AV.twistMap (ι : E →+* Kbar K F).toRatAlgHom
      (IsScalarTower.toAlgHom (Kbar K F) (LocusField η) (AlgebraicClosure (LocusField η)))).comp
        (AV.twistMap (ι : E →+* Kbar K F).toRatAlgHom
          (Algebra.ofId (Kbar K F) (LocusField η)))).comp (coordTransport ι κ₀) :=
    AlgHom.ext fun x ↦ hεK (κ₀ x)
  have hεκ' : ε'.comp κG = (AV.twistMap (ι : E →+* Kbar K F).toRatAlgHom
      (Algebra.ofId (Kbar K F) (AlgebraicClosure (LocusField η)))).comp (coordTransport ι κ₀) :=
    AlgHom.ext fun x ↦ hεK (κ₀ x)
  have hkey : (ofTC 𝒞.𝒥X.J).map gG Φ₀ = Φ₀ + (ofTC 𝒞.𝒥X.J).map κG u :=
    D.map_eq_add_of_conjTwist 𝒞 κ₀ ι ε' κG gG σ hεg hεκ' u Φ₀
      (hσ _ (D.smul_conjTwist_map_eq_coordAbel 𝒞 (p ^ b) κ₀ q ι j ε' baseEmbG κG hεj' hεκ Φ₀
        hroot))
  have c1 : (ofTC 𝒞.𝒥X.J).map (galAlgHomE (g ι : Gal(Ω F / F))) Φ =
      (ofTC 𝒞.𝒥X.J).map ιG ((ofTC 𝒞.𝒥X.J).map gG Φ₀) := by
    rw [← SAV.AbVar.map_comp _ ιG gG, ← hgG, SAV.AbVar.map_comp, hΦ₀]
  have c2 : (ofTC 𝒞.𝒥X.J).map ιG (Φ₀ + (ofTC 𝒞.𝒥X.J).map κG u) =
      Φ + (ofTC 𝒞.𝒥X.J).map ((IsScalarTower.toAlgHom E (Kbar K F) (Ω F)).comp κ₀) u := by
    rw [map_add, hΦ₀, ← SAV.AbVar.map_comp, hκ]
  rw [c1, hkey]
  exact c2

/-- If `σ ∈ Gal(L̄/L)` moves one `n`-th root of `P` by a point defined over the algebraically closed
`k ⊆ L`, it moves every `n`-th root of `P` by that point: two roots differ by an `n`-torsion
point, which is defined over `k` (`PowAPI.desc`) and so fixed by `σ`. -/
theorem _root_.SAV.AbVar.map_root_eq_of_map_root_eq {k L : Type} [Field k] [CharZero k]
    [IsAlgClosed k] [Field L] [Algebra k L] {B : AbVar k} {n : ℕ} (hn : 0 < n)
    (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) {P Q : B.Point (AlgebraicClosure L)}
    (hQ : n • Q = P) {T : B.Point k}
    (hσ : B.map (σ.toAlgHom.restrictScalars k) Q = Q + B.map (Algebra.ofId k _) T)
    (Q₂ : B.Point (AlgebraicClosure L)) (hQ₂ : n • Q₂ = P) :
    B.map (σ.toAlgHom.restrictScalars k) Q₂ = Q₂ + B.map (Algebra.ofId k _) T := by
  obtain ⟨w, -, hw⟩ := PowAPI.desc B hn (Algebra.ofId k (AlgebraicClosure L)) (Q₂ - Q)
    (by rw [smul_sub, hQ₂, hQ, sub_self])
  have hfix : B.map (σ.toAlgHom.restrictScalars k) (B.map (Algebra.ofId k _) w) =
      B.map (Algebra.ofId k _) w := by
    rw [← AbVar.map_comp]
    exact congrArg (fun φ ↦ B.map φ w) (Subsingleton.elim _ _)
  have h2 : Q₂ = Q + B.map (Algebra.ofId k _) w := by rw [hw, add_sub_cancel]
  rw [h2, map_add, hσ, hfix, add_right_comm]

set_option maxHeartbeats 400000 in
/-- **The monodromy of the cover space over a locus is the Kummer monodromy of its coordinates**
(layerfinite.tex l.41–44: "the geometric covers are pullbacks of multiplication by `p^n` by the
Abel maps"). Let `η` be a nondegenerate locus, `L = κ(η)` its function field, and `j`, `j'` the
coordinates `ι`, `ι'` extended to the function field of `X` (`IsCoordEmb`). Suppose that for
every `t ∈ T_p C` every pair of `p^n`-th roots `(Q, Q')` of the Abel values `(AJ(j), AJ(j'))` is
carried to `(Q + p^c t mod p^n, Q')` by some `σ ∈ Gal(L̄/L)`. Then the coordinates `ι`, `ι'` are
separated in the sense of `Separates` through the submodule `p^c T_p C` moved to `T`.

Proof: a point `y` of the cover space at level `b` over `chartPoint s η` lies over `η`
(`chartPoint_specialization`, `isClosedEmbedding_chartPoint`). `exists_levelResidue` gives a map
`e` of the coordinate ring of the cover into `L̄` with kernel `y`, and realises every
`σ ∈ Gal(L̄/L)` by deck transformations `g`; these fix `y`. Write the given vector as `p^c t₀` with
`t₀` moved from `T_p C`. Choose `p^b`-th roots `Q`, `Q'` of `AJ(j)`, `AJ(j')` (`PowAPI.surj`) and
take `σ` from the hypothesis. It translates every root at `ι` by `p^c t₀ mod p^b` and fixes every
root at `ι'` (`AbVar.map_root_eq_of_map_root_eq`). `map_root_of_levelDeck` turns this into the
statement on `g ι`. For `ι'` it says that `g ι'` fixes a root of `abelXValue`, so `g ι'` is
trivial on the cover (`levelGeom_roots`). -/
theorem separates_pair_of_kummer {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} {E : IntermediateField ℚ K} (hF : IsCurveFunctionField K F)
    (D : MarkDescent φ f E) {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower D.fE p)
    {s : Coord K F E → Bool} {η : PrimeSpectrum (ChartRing K F E s)} (hη : Nondegenerate η)
    (κ₀ : AlgebraicClosure E →ₐ[E] Kbar K F)
    (q : SAV.spec E (AlgebraicClosure E) ⟶ 𝒞.X.toOver) (ι ι' : Coord K F E)
    (j : D.FE →ₐ[E] Twist (ι : E →+* Kbar K F).toRatAlgHom (LocusField η))
    (j' : D.FE →ₐ[E] Twist (ι' : E →+* Kbar K F).toRatAlgHom (LocusField η))
    (hj : D.IsCoordEmb η ι j) (hj' : D.IsCoordEmb η ι' j')
    (C : Subvariety ((ofTC 𝒞.𝒥X.J).conj (ι : E →+* Kbar K F).toRatAlgHom)) (c : ℕ)
    (hK : ∀ t ∈ C.tateSubmodule p, ∀ (n : ℕ)
      (Q : ((ofTC 𝒞.𝒥X.J).conj (ι : E →+* Kbar K F).toRatAlgHom).Point
        (AlgebraicClosure (LocusField η)))
      (Q' : ((ofTC 𝒞.𝒥X.J).conj (ι' : E →+* Kbar K F).toRatAlgHom).Point
        (AlgebraicClosure (LocusField η))),
      p ^ n • Q = ((ofTC 𝒞.𝒥X.J).conj _).map (IsScalarTower.toAlgHom (Kbar K F)
        (LocusField η) (AlgebraicClosure (LocusField η)))
        (D.coordAbel 𝒞 ι κ₀ q j) →
      p ^ n • Q' = ((ofTC 𝒞.𝒥X.J).conj _).map (IsScalarTower.toAlgHom (Kbar K F)
        (LocusField η) (AlgebraicClosure (LocusField η)))
        (D.coordAbel 𝒞 ι' κ₀ q j') →
      ∃ σ : AlgebraicClosure (LocusField η) ≃ₐ[(LocusField η)]
          AlgebraicClosure (LocusField η),
        ((ofTC 𝒞.𝒥X.J).conj _).map (σ.toAlgHom.restrictScalars (Kbar K F)) Q =
          Q + ((ofTC 𝒞.𝒥X.J).conj _).map (Algebra.ofId (Kbar K F) _)
            (p ^ c • (TauCeti.TateModule.proj n t).1) ∧
        ((ofTC 𝒞.𝒥X.J).conj _).map (σ.toAlgHom.restrictScalars (Kbar K F)) Q' = Q') :
    ∀ (b : ℕ) (s' : Coord K F E → Bool) (y : LevelSpace K F E (coverSubgroup f p b) s'),
      levelProj _ s' y = chartPoint s η → ∀ t ∈ D.transportTate 𝒞 ι κ₀ C c,
      ∃ g : Coord K F E → levelDeck K F (coverSubgroup f p b),
        PrimeSpectrum.comap (levelDeckMap s' g) y = y ∧
        (∀ a ∈ levelGeom K F (coverSubgroup f p b), (g ι' : Gal(Ω F / F)) a = a) ∧
        ∀ Φ : (ofTC 𝒞.𝒥X.J).Point (Ω F),
          p ^ b • Φ = D.abelXValue 𝒞 q ((IsScalarTower.toAlgHom E (Kbar K F) (Ω F)).comp κ₀) →
          (ofTC 𝒞.𝒥X.J).map (galAlgHomE (g ι : Gal(Ω F / F))) Φ =
            Φ + (ofTC 𝒞.𝒥X.J).map ((IsScalarTower.toAlgHom E (Kbar K F) (Ω F)).comp κ₀)
              (TauCeti.TateModule.proj b t).1 := by
  classical
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  intro b s' y hy t ht
  obtain rfl : s' = s := (chartPoint_specialization η _
    (show levelProj _ s' y ∈ closure {chartPoint s η} from hy ▸ subset_closure rfl)).symm
  have hyη : PrimeSpectrum.comap (levelChartMap (coverSubgroup f p b) s') y = η :=
    (isClosedEmbedding_chartPoint s').injective hy
  obtain ⟨e, hker, he, hgal⟩ := D.exists_levelResidue hF p b y hyη
  obtain ⟨t₀, ht₀, rfl⟩ := Submodule.mem_map.mp ht
  have hp : 0 < p ^ b := pow_pos (Fact.out : p.Prime).pos b
  obtain ⟨Q, hQ⟩ := PowAPI.surj ((ofTC 𝒞.𝒥X.J).conj (ι : E →+* Kbar K F).toRatAlgHom)
    (AlgebraicClosure (LocusField η)) hp
    (((ofTC 𝒞.𝒥X.J).conj (ι : E →+* Kbar K F).toRatAlgHom).map
      (IsScalarTower.toAlgHom (Kbar K F) (LocusField η) (AlgebraicClosure (LocusField η)))
      (D.coordAbel 𝒞 ι κ₀ q j))
  obtain ⟨Q', hQ'⟩ := PowAPI.surj ((ofTC 𝒞.𝒥X.J).conj (ι' : E →+* Kbar K F).toRatAlgHom)
    (AlgebraicClosure (LocusField η)) hp
    (((ofTC 𝒞.𝒥X.J).conj (ι' : E →+* Kbar K F).toRatAlgHom).map
      (IsScalarTower.toAlgHom (Kbar K F) (LocusField η) (AlgebraicClosure (LocusField η)))
      (D.coordAbel 𝒞 ι' κ₀ q j'))
  obtain ⟨σ, hσ, hσ'⟩ := hK _ ht₀ b Q Q' hQ hQ'
  obtain ⟨g, hg⟩ := hgal σ
  have htr : (TauCeti.TateModule.proj b ((p ^ c • LinearMap.id :
        𝒞.T →ₗ[ℤ_[p]] 𝒞.T) t₀)).1 = p ^ c • (TauCeti.TateModule.proj b t₀).1 := by
    rw [LinearMap.smul_apply, LinearMap.id_apply, map_nsmul, AddSubgroup.coe_nsmul]
  have hinner : p ^ c • (TauCeti.TateModule.proj b (TauCeti.TateModule.mapLinearMap
      (((conjTwistEquiv (ι : E →+* Kbar K F).toRatAlgHom (Kbar K F)
        (ofTC 𝒞.𝒥X.J)).symm.toAddMonoidHom).comp
          ((ofTC 𝒞.𝒥X.J).map (coordTransport ι κ₀))) t₀)).1 =
      (conjTwistEquiv (ι : E →+* Kbar K F).toRatAlgHom (Kbar K F) (ofTC 𝒞.𝒥X.J)).symm
        ((ofTC 𝒞.𝒥X.J).map (coordTransport ι κ₀) (TauCeti.TateModule.proj b
          ((p ^ c • LinearMap.id : 𝒞.T →ₗ[ℤ_[p]] 𝒞.T) t₀)).1) := by
    rw [htr, map_nsmul, map_nsmul]
    rfl
  have hσι : ((ofTC 𝒞.𝒥X.J).conj (ι : E →+* Kbar K F).toRatAlgHom).map
      (σ.toAlgHom.restrictScalars (Kbar K F)) Q =
      Q + ((ofTC 𝒞.𝒥X.J).conj (ι : E →+* Kbar K F).toRatAlgHom).map
        (Algebra.ofId (Kbar K F) _)
        ((conjTwistEquiv (ι : E →+* Kbar K F).toRatAlgHom (Kbar K F) (ofTC 𝒞.𝒥X.J)).symm
          ((ofTC 𝒞.𝒥X.J).map (coordTransport ι κ₀) (TauCeti.TateModule.proj b
          ((p ^ c • LinearMap.id : 𝒞.T →ₗ[ℤ_[p]] 𝒞.T) t₀)).1)) := by
    rw [← hinner]
    exact hσ
  have hσι' : ((ofTC 𝒞.𝒥X.J).conj (ι' : E →+* Kbar K F).toRatAlgHom).map
      (σ.toAlgHom.restrictScalars (Kbar K F)) Q' =
      Q' + ((ofTC 𝒞.𝒥X.J).conj (ι' : E →+* Kbar K F).toRatAlgHom).map
        (Algebra.ofId (Kbar K F) _)
        ((conjTwistEquiv (ι' : E →+* Kbar K F).toRatAlgHom (Kbar K F) (ofTC 𝒞.𝒥X.J)).symm
          ((ofTC 𝒞.𝒥X.J).map (coordTransport ι' κ₀) 0)) := by
    rw [map_zero, map_zero, map_zero, add_zero]
    exact hσ'
  refine ⟨g, ?_, ?_, ?_⟩
  · apply PrimeSpectrum.ext
    change Ideal.comap (levelDeckMap s' g).toRingHom y.asIdeal = y.asIdeal
    rw [← hker, RingHom.comap_ker, hg, RingHom.ker_comp_of_injective _ σ.injective]
  · obtain ⟨Φ₁, hΦ₁⟩ := PowAPI.surj (ofTC 𝒞.𝒥X.J) (Ω F) hp
      (D.abelXValue 𝒞 q ((IsScalarTower.toAlgHom E (Kbar K F) (Ω F)).comp κ₀))
    have h0 := D.map_root_of_levelDeck hF 𝒞 b hη κ₀ q ι' j' hj' e he σ g hg 0
      (SAV.AbVar.map_root_eq_of_map_root_eq hp σ hQ' hσι') Φ₁ hΦ₁
    rw [map_zero, add_zero] at h0
    exact (D.levelGeom_roots hF 𝒞 b q _ Φ₁ hΦ₁).2 _ (g ι').2 h0
  · intro Φ hΦ
    have hall :=
      SAV.AbVar.map_root_eq_of_map_root_eq (k := Kbar K F) (L := LocusField η) hp σ hQ hσι
    exact D.map_root_of_levelDeck hF 𝒞 b hη κ₀ q ι j hj e he σ g hg
      (TauCeti.TateModule.proj b ((p ^ c • LinearMap.id : 𝒞.T →ₗ[ℤ_[p]] 𝒞.T) t₀)).1
      hall Φ hΦ

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety in
/-- **The separating submodules: Lemma 7.1, the monodromy and (eq:lonesep)** (`lem:separate`,
layerfinite.tex l.10–64). Let `x` be a nondegenerate locus, of function field `L`. There is a
finite set `ℋ` of nonzero closed `G_E`-stable submodules of `T` through which the monodromy over
`x` separates the coordinates (`Separates`).

Proof: fix `κ₀ : Ē → K̄` and a constant point `q` of `X`. For coordinates `ι ≠ ι'`, extend them to
embeddings `j`, `j'` of the function field of `X` into `L` (`exists_coordEmb`). Their Abel values in
`J^ι(L)`, `J^ι'(L)` satisfy no relation `N · AJ(j) = h(AJ(j')) + c`, by Lemma 7.1
(`eq_of_abelRelation`, as `j` is generic by `adjoin_coordEmb_ne_bot`) and nondegeneracy. So
(eq:lonesep) for the pair (`exists_kummer_separation`, which uses Lang–Serre) gives a nonzero
abelian subvariety `C` of `J^ι` and `c` such that the Kummer monodromy over `L` moves the roots at
`ι` by `p^c T_p C` and fixes those at `ι'`. The monodromy of the cover space is the Kummer monodromy
(`separates_pair_of_kummer`), so `p^c T_p C`, moved to `T`, separates `ι` from `ι'`. `ℋ` consists of
these submodules and their `G_E`-conjugates, which are finitely many, nonzero and closed
(`transportTate_conj`). -/
theorem exists_separates (ci : ClassicalInputs) (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) (p : ℕ) [Fact p.Prime]
    (𝒞 : CoverTower D.fE p) (x : TowerSpace K F E) (hx : NondegenerateAt x) :
    ∃ ℋ : Set (Submodule ℤ_[p] 𝒞.T), ℋ.Finite ∧ (∀ H ∈ ℋ, H ≠ ⊥) ∧
      (∀ H ∈ ℋ, IsClosed (H : Set 𝒞.T)) ∧
      (∀ τ, ∀ H ∈ ℋ, H.map (Standard.integralTateRep (ofTC 𝒞.𝒥X.J) p τ) ∈ ℋ) ∧
      D.Separates 𝒞 x ℋ := by
  classical
  obtain ⟨s, η, hη, rfl⟩ := hx
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have : Module.IsTorsionFree E (Kbar K F) := DivisionSemiring.to_moduleIsTorsionFree
  let κ₀ : AlgebraicClosure E →ₐ[E] Kbar K F := IsAlgClosed.lift
  obtain ⟨q₀⟩ := 𝒞.X.exists_kbar_point (F := D.FE) 𝒞.ηX
  have : Module.IsTorsionFree E (Kbar E D.FE) := DivisionSemiring.to_moduleIsTorsionFree
  let q : SAV.spec E (AlgebraicClosure E) ⟶ 𝒞.X.toOver :=
    specMap (IsAlgClosed.lift : Kbar E D.FE →ₐ[E] AlgebraicClosure E) ≫ q₀
  have hL : (⊤ : IntermediateField (Kbar K F) (LocusField η)).FG := by
    have : ∀ ι : Coord K F E, Algebra.FiniteType (Kbar K F) (ConjRing K F (s ι) ι) :=
      fun ι ↦ finiteType_conjRing hF (s ι) ι
    have : Algebra.FiniteType (Kbar K F) (ChartRing K F E s) :=
      finiteType_piTensorProduct (Kbar K F) _
    have : Algebra.EssFiniteType (ChartRing K F E s) (LocusField η) :=
      inferInstanceAs (Algebra.EssFiniteType _ η.asIdeal.ResidueField)
    have : IsScalarTower (Kbar K F) (ChartRing K F E s) (LocusField η) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.EssFiniteType (Kbar K F) (LocusField η) :=
      Algebra.EssFiniteType.comp (Kbar K F) (ChartRing K F E s) (LocusField η)
    exact IntermediateField.fg_top (Kbar K F) (LocusField η)
  have hg' : 2 ≤ genus E D.FE := by rw [D.genus_eq]; exact hg
  have hpair : ∀ ι ι' : Coord K F E, ι ≠ ι' →
      ∃ (C : Subvariety ((ofTC 𝒞.𝒥X.J).conj (ι : E →+* Kbar K F).toRatAlgHom)) (c : ℕ),
        0 < C.dim ∧ ∀ (b : ℕ) (s' : Coord K F E → Bool)
          (y : LevelSpace K F E (coverSubgroup f p b) s'),
          levelProj _ s' y = chartPoint s η → ∀ t ∈ D.transportTate 𝒞 ι κ₀ C c,
          ∃ g : Coord K F E → levelDeck K F (coverSubgroup f p b),
            PrimeSpectrum.comap (levelDeckMap s' g) y = y ∧
            (∀ a ∈ levelGeom K F (coverSubgroup f p b), (g ι' : Gal(Ω F / F)) a = a) ∧
            ∀ Φ : (ofTC 𝒞.𝒥X.J).Point (Ω F),
              p ^ b • Φ =
                D.abelXValue 𝒞 q ((IsScalarTower.toAlgHom E (Kbar K F) (Ω F)).comp κ₀) →
              (ofTC 𝒞.𝒥X.J).map (galAlgHomE (g ι : Gal(Ω F / F))) Φ =
                Φ + (ofTC 𝒞.𝒥X.J).map ((IsScalarTower.toAlgHom E (Kbar K F) (Ω F)).comp κ₀)
                  (TauCeti.TateModule.proj b t).1 := by
    intro ι ι' hne
    obtain ⟨j, hj, hjf⟩ := D.exists_coordEmb hF hη ι
    obtain ⟨j', hj', hjf'⟩ := D.exists_coordEmb hF hη ι'
    have : CharZero (LocusField η) :=
      charZero_of_injective_algebraMap (algebraMap (Kbar K F) (LocusField η)).injective
    have hrel : ∀ (N : ℕ)
        (h : ((ofTC 𝒞.𝒥X.J).conj (ι' : E →+* Kbar K F).toRatAlgHom).sch ⟶
          ((ofTC 𝒞.𝒥X.J).conj (ι : E →+* Kbar K F).toRatAlgHom).sch) [IsMonHom h]
        (c : ((ofTC 𝒞.𝒥X.J).conj (ι : E →+* Kbar K F).toRatAlgHom).Point (Kbar K F)),
        0 < N → N • D.coordAbel 𝒞 ι κ₀ q j ≠
          homPoint h (LocusField η) (D.coordAbel 𝒞 ι' κ₀ q j') +
            ((ofTC 𝒞.𝒥X.J).conj _).map (Algebra.ofId (Kbar K F) (LocusField η)) c := by
      intro N h _ c hN he
      apply hη.2 ι ι' hne
      have h7 := eq_of_abelRelation D.curve hg' 𝒞.ηX 𝒞.flat_ηX 𝒞.mono_ηX 𝒞.𝒥X _ _ _ _ j j'
        (D.adjoin_coordEmb_ne_bot hF hη hjf) hN h c he
      exact (hjf.symm.trans (congrArg IntermediateField.toSubfield h7)).trans hjf'
    obtain ⟨C, c, hC, hK⟩ := exists_kummer_separation hL _ _ hrel p
    exact ⟨C, c, hC, D.separates_pair_of_kummer hF 𝒞 hη κ₀ q ι ι' j j' hj hj' C c hK⟩
  choose C c hC hsep using hpair
  have hT := fun ι ι' (h : ι ≠ ι') ↦ D.transportTate_conj 𝒞 ι κ₀ (C ι ι' h) (c ι ι' h) (hC ι ι' h)
  refine ⟨⋃ (ι : Coord K F E) (ι' : Coord K F E) (h : ι ≠ ι'), Set.range fun τ ↦
    (D.transportTate 𝒞 ι κ₀ (C ι ι' h) (c ι ι' h)).map
      (Standard.integralTateRep (ofTC 𝒞.𝒥X.J) p τ), ?_, ?_, ?_, ?_, ?_⟩
  · exact Set.finite_iUnion fun ι ↦ Set.finite_iUnion fun ι' ↦ Set.finite_iUnion fun h ↦
      (hT ι ι' h).1
  · simp only [Set.mem_iUnion, Set.mem_range]
    rintro H ⟨ι, ι', h, τ, rfl⟩
    exact ((hT ι ι' h).2 τ).1
  · simp only [Set.mem_iUnion, Set.mem_range]
    rintro H ⟨ι, ι', h, τ, rfl⟩
    exact ((hT ι ι' h).2 τ).2
  · simp only [Set.mem_iUnion, Set.mem_range]
    rintro τ' H ⟨ι, ι', h, τ, rfl⟩
    refine ⟨ι, ι', h, τ' * τ, ?_⟩
    rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp]
  · refine ⟨(IsScalarTower.toAlgHom E (Kbar K F) (Ω F)).comp κ₀, q, fun ι ι' h ↦
      ⟨D.transportTate 𝒞 ι κ₀ (C ι ι' h) (c ι ι' h), ?_, hsep ι ι' h⟩⟩
    simp only [Set.mem_iUnion, Set.mem_range]
    refine ⟨ι, ι', h, 1, ?_⟩
    rw [map_one, Module.End.one_eq_id, Submodule.map_id]

section GeomCoverField

open scoped TensorProduct

/-- **The function field `K̄ · e(E(C_n))` of `C_{n,K̄}`** in `Ω`, for the cover `C_n` of the
descended section: the compositum of the constants `K̄` with the function field of `C_n` over `E`,
embedded by `coverEmb`. It is the fraction field of `K̄ ⊗_E E(C_n)`
(`isFractionRing_geomCoverField`). -/
noncomputable abbrev geomCoverField {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) (p n : ℕ) :
    IntermediateField (Kbar K F) (Ω F) :=
  Standard.constantCompositum (Kbar K F) (D.coverEmb p n)

/-- `K̄ ⊗_E E(C_n) → K̄ · e(E(C_n))`. -/
noncomputable instance {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) (p n : ℕ) :
    Algebra (Kbar K F ⊗[E] coverField D.fE p n) (D.geomCoverField p n) :=
  (Standard.compositumTensorMap (Kbar K F) (D.coverEmb p n)).toAlgebra

instance {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) (p n : ℕ) :
    IsScalarTower (Kbar K F) (Kbar K F ⊗[E] coverField D.fE p n) (D.geomCoverField p n) :=
  IsScalarTower.of_algebraMap_eq fun a ↦
    ((Standard.compositumTensorMap (Kbar K F) (D.coverEmb p n)).commutes a).symm

/-- `K̄ · e(E(C_n))` is the fraction field of `K̄ ⊗_E E(C_n)`. -/
theorem isFractionRing_geomCoverField {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} {E : IntermediateField ℚ K} (D : MarkDescent φ f E) (p : ℕ)
    [Fact p.Prime] (n : ℕ) :
    IsFractionRing (Kbar K F ⊗[E] coverField D.fE p n) (D.geomCoverField p n) := by
  have hab (g h : GK E D.FE) : D.fE (g * h) * (D.fE g * D.fE h)⁻¹ ∈ abelianLevel E D.FE p n :=
    closure_commutator_le_abelianLevel p n (D.ab_fE g h)
  have hE := isCurveFunctionField_coverField D.curve D.fE D.continuous_fE D.res_fE p n hab
  have : Algebra.IsAlgebraic E K := inferInstance
  have : Algebra.IsAlgebraic E (Kbar K F) := Algebra.IsAlgebraic.trans E K (Kbar K F)
  exact ConstantExtension.isFractionRing_tensor_of_adjoin hE (D.coverEmb p n) _ rfl
    (Standard.compositumTensorMap (Kbar K F) (D.coverEmb p n))
    fun x ↦ (Standard.compositumTensorMap_tmul (Kbar K F) (D.coverEmb p n) 1 x).trans
      (by rw [map_one, one_mul])

/-- `K̄ · e(E(C_n))` is a function field of one variable over `K̄`
(`SmoothProjCurve.isFunctionField_tensor` for the model `C_n` of the tower). -/
theorem isFunctionField_geomCoverField {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} {E : IntermediateField ℚ K} (D : MarkDescent φ f E) {p : ℕ}
    [Fact p.Prime] (𝒞 : CoverTower D.fE p) (n : ℕ) :
    TauCeti.IsFunctionField (Kbar K F) (D.geomCoverField p n) :=
  haveI := D.isFractionRing_geomCoverField p n
  SmoothProjCurve.isFunctionField_tensor (𝒞.C n) (𝒞.ηC n) (𝒞.flat_ηC n) (𝒞.mono_ηC n)
    (Kbar K F) (D.geomCoverField p n)

/-- **The function field of the cover of `coverSubgroup f p n` lies in `K̄ · e(E(C_n))`**: `e`
carries `M_E = Ē · E(C_n)` onto `levelGeom` (`image_geometricAbelianField`,
`Standard.adjoin_coverField_eq`), and `e(Ē) ⊆ K̄`. -/
theorem levelGeom_le_geomCoverField (hF : IsCurveFunctionField K F)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F} {E : IntermediateField ℚ K}
    (D : MarkDescent φ f E) (p : ℕ) [Fact p.Prime] (n : ℕ) :
    levelGeom K F (coverSubgroup f p n) ≤ (D.geomCoverField p n).toSubalgebra := by
  intro x hx
  have he_alg : ∀ z : Ω D.FE, IsAlgebraic E z → IsAlgebraic K (D.e z) :=
    fun _ hz ↦ isAlgebraic_apply_of_constants D.e (algebraMap E K) D.e_constants hz
  have : CharZero (Ω D.FE) :=
    charZero_of_injective_algebraMap (algebraMap E (Ω D.FE)).injective
  have : Module.IsTorsionFree E (Ω D.FE) := DivisionSemiring.to_moduleIsTorsionFree
  let κ : AlgebraicClosure E →ₐ[E] Ω D.FE := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure E) (Ω D.FE) := κ.toAlgebra
  have : IsScalarTower E (AlgebraicClosure E) (Ω D.FE) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (κ.commutes a).symm
  have hab (g h : GK E D.FE) : D.fE (g * h) * (D.fE g * D.fE h)⁻¹ ∈ abelianLevel E D.FE p n :=
    closure_commutator_le_abelianLevel p n (D.ab_fE g h)
  have hEqE := Standard.adjoin_coverField_eq D.curve D.fE D.continuous_fE D.res_fE p n hab
    (AlgebraicClosure E)
  rw [← SetLike.mem_coe, ← D.image_geometricAbelianField hF p n] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  rw [SetLike.mem_coe, ← hEqE] at hz
  let W : Subfield (Ω D.FE) := (D.geomCoverField p n).toSubfield.comap (D.e : Ω D.FE →+* Ω F)
  have hle : (IntermediateField.adjoin (AlgebraicClosure E)
      (coverField D.fE p n : Set (Ω D.FE))).toSubfield ≤ W := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨a, rfl⟩ | hy)
    · have hz : D.e (algebraMap (AlgebraicClosure E) (Ω D.FE) a) ∈ Kbar K F :=
        mem_algebraicClosure_iff.mpr
          (he_alg _ (Algebra.IsAlgebraic.isAlgebraic (R := E) a).algebraMap)
      exact (D.geomCoverField p n).algebraMap_mem (⟨_, hz⟩ : Kbar K F)
    · exact IntermediateField.subset_adjoin (Kbar K F) _ ⟨⟨_, hy⟩, rfl⟩
  exact hle hz

/-- **The Abel–Jacobi values of the places of `K̄ · e(E(C_n))`**: the value of the Abel–Jacobi
map of `𝒥 n` based at `y₀ ∈ C_n(K̄)` at the centre on `C_n(K̄)` of a place
(`ConstantExtension.tensorCentre`). By `JacobianData.abel_jacobi`, their sums over degree-zero
divisors identify `Pic⁰(K̄ · e(E(C_n)))` with `J_n(K̄)`. -/
noncomputable def towerPlaceAbel {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) {p : ℕ} [Fact p.Prime]
    (𝒞 : CoverTower D.fE p) (n : ℕ) (y₀ : (𝒞.C n).Point (Kbar K F))
    (R : TauCeti.Place (Kbar K F) (D.geomCoverField p n)) :
    (ofTC (𝒞.𝒥 n).J).Point (Kbar K F) :=
  haveI := D.isFractionRing_geomCoverField p n
  haveI : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  abelValue (ofTC (𝒞.𝒥 n).J) ((𝒞.𝒥 n).abelJacobi (Kbar K F) y₀) (AlgHom.id E _)
    (ConstantExtension.tensorCentre (𝒞.ηC n) (D.isFunctionField_geomCoverField 𝒞 n) R)

/-- **The chart of the cover contains the valuation rings of almost all places** of the function
field `K̄ · e(E(C_n))` of `C_{n,K̄}` (Proposition 7.2, layerfinite.tex l.94–99: the `K̄`-points of
the chart are the points of `C_{n,K̄}` off a finite set). For nonzero `t` in the chart, outside a
finite set of places `R` the chart lies in the valuation ring `𝒪_R` and `t` is a unit there.

Proof: the chart is a finitely generated `K̄`-algebra (`finiteType_geomChart`,
`finite_inclusion_levelChart_coverSubgroup`) inside `K̄ · e(E(C_n))`
(`levelGeom_le_geomCoverField`). Off the supports of the divisors of `t` and of the generators,
all of them have order `0`. -/
theorem exists_levelChart_le_integers (hF : IsCurveFunctionField K F)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F} {E : IntermediateField ℚ K}
    (D : MarkDescent φ f E) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : Bool)
    (hL : TauCeti.IsFunctionField (Kbar K F) (D.geomCoverField p n))
    (t : levelChart K F (coverSubgroup f p n) c) (ht : t ≠ 0) :
    ∃ S : Finset (TauCeti.Place (Kbar K F) (D.geomCoverField p n)), ∀ R ∉ S,
      ∃ ι : levelChart K F (coverSubgroup f p n) c →ₐ[Kbar K F] R.integers,
        (∀ x, ((ι x : D.geomCoverField p n) : Ω F) = x) ∧ IsUnit (ι t) := by
  classical
  have hle (x : levelChart K F (coverSubgroup f p n) c) : (x : Ω F) ∈ (D.geomCoverField p n) :=
    D.levelGeom_le_geomCoverField hF p n x.2.2
  let toL : levelChart K F (coverSubgroup f p n) c → (D.geomCoverField p n) := fun x ↦ ⟨x, hle x⟩
  have hfin : Algebra.FiniteType (Kbar K F) (levelChart K F (coverSubgroup f p n) c) := by
    have h1 : (algebraMap (Kbar K F) (geomChart K F c)).FiniteType :=
      RingHom.finiteType_algebraMap.mpr (finiteType_geomChart hF c)
    have h2 : (Subalgebra.inclusion
        (geomChart_le_levelChart (coverSubgroup f p n) c)).toRingHom.FiniteType :=
      (D.finite_inclusion_levelChart_coverSubgroup hF p n c).finiteType
    exact RingHom.finiteType_algebraMap.mp (h2.comp h1)
  obtain ⟨s, hs⟩ := hfin.out
  let pole : levelChart K F (coverSubgroup f p n) c →
      Finset (TauCeti.Place (Kbar K F) (D.geomCoverField p n)) := fun x ↦
    if h : toL x = 0 then ∅ else (TauCeti.Divisor.principal hL (Units.mk0 (toL x) h)).support
  refine ⟨(insert t s).biUnion pole, fun R hR ↦ ?_⟩
  have hord : ∀ x ∈ insert t s, ∀ h0 : toL x ≠ 0, R.ord (toL x) = 0 := fun x hx h0 ↦ by
    by_contra hne
    refine hR (Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩)
    simp only [pole, h0, ↓reduceDIte]
    exact (TauCeti.Divisor.mem_support_principal_iff hL).mpr hne
  have hgen : ∀ x ∈ insert t s, toL x ∈ R.integers := fun x hx ↦ by
    by_cases h0 : toL x = 0
    · rw [h0]
      exact R.integers.zero_mem
    · exact R.mem_integers_iff_ord_nonneg.mpr (hord x hx h0).ge
  let B : Subalgebra (Kbar K F) (D.geomCoverField p n) :=
    { R.integers.toSubring with algebraMap_mem' := R.algebraMap_mem_integers }
  let φL : levelChart K F (coverSubgroup f p n) c →ₐ[Kbar K F] (D.geomCoverField p n) :=
    { toFun := toL, map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
      map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have hall : ∀ x, toL x ∈ R.integers := by
    have h : (⊤ : Subalgebra (Kbar K F) (levelChart K F (coverSubgroup f p n) c)).map φL ≤ B := by
      rw [← hs, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
      rintro _ ⟨x, hx, rfl⟩
      exact hgen x (Finset.mem_insert_of_mem hx)
    exact fun x ↦ h ⟨x, trivial, rfl⟩
  let ι : levelChart K F (coverSubgroup f p n) c →ₐ[Kbar K F] R.integers :=
    { toFun := fun x ↦ ⟨toL x, hall x⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  refine ⟨ι, fun _ ↦ rfl, ?_⟩
  have ht0 : toL t ≠ 0 := fun h ↦ ht (Subtype.ext (congrArg Subtype.val h :))
  exact (R.isUnit_iff_ord_eq_zero (x := ⟨toL t, hall t⟩) ht0).mpr
    (hord t (Finset.mem_insert_self _ _) ht0)

/-- An `E`-embedding of `Ē` into `Ω` lands in the algebraic closure `K̄` of `K` in `Ω`, as `Ē` is
algebraic over `E ⊆ K` (Proposition 7.2, layerfinite.tex l.94–99: the constants of a tower Abel
value are `K̄`-points). -/
theorem exists_kbar_comp_eq {E : IntermediateField ℚ K} (κ : AlgebraicClosure E →ₐ[E] Ω F) :
    ∃ κ' : AlgebraicClosure E →ₐ[E] Kbar K F,
      (IsScalarTower.toAlgHom E (Kbar K F) (Ω F)).comp κ' = κ := by
  have hκ (x : AlgebraicClosure E) : κ x ∈ Kbar K F :=
    mem_algebraicClosure_iff.mpr
      (((Algebra.IsAlgebraic.isAlgebraic (R := E) x).algHom κ).tower_top K)
  exact ⟨{ toFun := fun x ↦ ⟨κ x, hκ x⟩
           map_one' := Subtype.ext (map_one κ)
           map_mul' := fun x y ↦ Subtype.ext (map_mul κ x y)
           map_zero' := Subtype.ext (map_zero κ)
           map_add' := fun x y ↦ Subtype.ext (map_add κ x y)
           commutes' := fun e ↦ Subtype.ext (κ.commutes e) }, AlgHom.ext fun _ ↦ rfl⟩

open AV ConstantExtension TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety in
/-- **The generic value of `AJ_q` read in `Ω` is `-AJ_η(q)`** (Proposition 7.2, layerfinite.tex
l.94–99). Let `q` be a constant point of `C_b`, defined over `K̄`. The generic value over
`K̄ · e(E(C_b))` of the Abel–Jacobi map `C_{b,K̄} → J_{b,K̄}` based at `q`, read in `Ω`, is minus
the tower Abel value at `q`: base change (`abelValue_abelJacobi_baseChange_field`) and exchange of
base point and argument (`abelValue_abelJacobi_swap`). -/
theorem map_basePoint_tensorGenericPoint {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} {E : IntermediateField ℚ K} (D : MarkDescent φ f E) (p : ℕ)
    [Fact p.Prime] (𝒞 : CoverTower D.fE p) (b : ℕ)
    (q : SAV.spec E (AlgebraicClosure E) ⟶ (𝒞.C b).toOver) (κ : AlgebraicClosure E →ₐ[E] Ω F)
    (qk : SAV.spec E (Kbar K F) ⟶ (𝒞.C b).toOver)
    (hq : SAV.specMap (IsScalarTower.toAlgHom E (Kbar K F) (Ω F)) ≫ qk = SAV.specMap κ ≫ q) :
    (ofTC (𝒞.𝒥 b).J).map ((D.geomCoverField p b).val.restrictScalars E)
      (basePoint (𝒞.𝒥 b).J (tensorGenericPoint (k := Kbar K F) (L := D.geomCoverField p b)
        (𝒞.ηC b) ≫ (𝒞.𝒥 b).abelJacobi (Kbar K F) ((𝒞.C b).rationalPointOfSpec qk))) =
      -D.towerAbelValue 𝒞 b q κ := by
  have he : ∀ x, (D.geomCoverField p b).val (inc (K := E) (E := coverField D.fE p b) (Kbar K F)
      (D.geomCoverField p b) x) = D.coverEmb p b x := fun x ↦
    (Standard.compositumTensorMap_tmul (Kbar K F) (D.coverEmb p b) 1 x).trans
      (by rw [map_one, one_mul])
  rw [map_basePoint, ← Category.assoc, basePoint_specMap_tensorGenericPoint (𝒞.ηC b) _ _ _
    (D.coverEmb p b) he, abelValue_abelJacobi_baseChange_field, abelValue_abelJacobi_swap, hq]
  exact congrArg Neg.neg (abelValue_abelJacobi_baseChange_field (𝒞.𝒥 b) (D.coverEmb p b)
    (𝒞.ηC b) (SAV.specMap κ ≫ q)).symm

open AV ConstantExtension TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety in
/-- A point `P` of `F_b` over the chart, carried into the valuation ring `𝒪_R ⊆ Ω` of a place `R`
of `K̄ · E(C_b)`, is determined by its value in `Ω`: if `P` takes the value `a(m • AJ_η(q) + t₀)`
in `Ω` and `y` over `𝒪_R` takes the value `-AJ_η(q)`, then `P` over `𝒪_R` is `a(-m • y + t₀)`
(Proposition 7.2, layerfinite.tex l.94–99). Both sides agree in `Ω`, and points with values in
the domain `𝒪_R` are determined there, as `F_b` is separated (`eq_of_specMap_comp_eq`). -/
theorem map_levelCoord_integers {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} {E : IntermediateField ℚ K} (D : MarkDescent φ f E) (p : ℕ)
    [Fact p.Prime] (𝒞 : CoverTower D.fE p) (b : ℕ) (Fb : AbelianVariety E)
    (a : (𝒞.𝒥 b).J ⟶ Fb) (c : Bool)
    (P : (ofTC Fb).Point (LevelCoord K F E (coverSubgroup f p b) c))
    (m : ℤ) (q : SAV.spec E (AlgebraicClosure E) ⟶ (𝒞.C b).toOver)
    (κ : AlgebraicClosure E →ₐ[E] Ω F) (t₀ : (ofTC (𝒞.𝒥 b).J).Point (AlgebraicClosure E))
    (hP : (ofTC Fb).map (levelCoordVal _ c) P =
      AV.homPoint (ofTCHom a) _ (m • D.towerAbelValue 𝒞 b q κ + (ofTC (𝒞.𝒥 b).J).map κ t₀))
    (R : TauCeti.Place (Kbar K F) (D.geomCoverField p b)) [Algebra E R.integers]
    [IsScalarTower E (Kbar K F) R.integers]
    (ιE : LevelCoord K F E (coverSubgroup f p b) c →ₐ[E] R.integers)
    (hιE : ∀ x, ((ιE x : D.geomCoverField p b) : Ω F) = levelCoordVal _ c x)
    (κO : AlgebraicClosure E →ₐ[E] R.integers)
    (hκO : ∀ x, ((κO x : D.geomCoverField p b) : Ω F) = κ x)
    (y : (ofTC (𝒞.𝒥 b).J).Point R.integers)
    (hy : (ofTC (𝒞.𝒥 b).J).map (((D.geomCoverField p b).val.comp
      (IsScalarTower.toAlgHom (Kbar K F) R.integers (D.geomCoverField p b))).restrictScalars E) y =
      -D.towerAbelValue 𝒞 b q κ) :
    (ofTC Fb).map ιE P = AV.homPoint (ofTCHom a) _ (-m • y + (ofTC (𝒞.𝒥 b).J).map κO t₀) := by
  refine map_injective_of_injective (ofTC Fb) (((D.geomCoverField p b).val.comp
    (IsScalarTower.toAlgHom (Kbar K F) R.integers (D.geomCoverField p b))).restrictScalars E)
    (fun u w h ↦ Subtype.ext (Subtype.ext h)) ?_
  rw [← SAV.AbVar.map_comp, show (((D.geomCoverField p b).val.comp
      (IsScalarTower.toAlgHom (Kbar K F) R.integers (D.geomCoverField p b))).restrictScalars E).comp
      ιE = levelCoordVal _ c from AlgHom.ext hιE, hP, ← homPoint_map,
    map_add ((ofTC (𝒞.𝒥 b).J).map _), map_zsmul ((ofTC (𝒞.𝒥 b).J).map _), hy,
    ← SAV.AbVar.map_comp, show (((D.geomCoverField p b).val.comp
      (IsScalarTower.toAlgHom (Kbar K F) R.integers (D.geomCoverField p b))).restrictScalars E).comp
      κO = κ from AlgHom.ext hκO, neg_zsmul, zsmul_neg, neg_neg]

set_option maxHeartbeats 400000 in
open AV ConstantExtension TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety in
/-- **The values of `P` at the points of the chart are Abel values** (Proposition 7.2,
layerfinite.tex l.94–99). Let `P` be the point of `F_b` over the chart `c` of the cover at level
`b` with value `a(g)` in `Ω`, where `g` is a tower Abel value. There are `n ≠ 0`, `y₀ ∈ C_b(K̄)` and
`c₀ ∈ F_b(K̄)` such that for every place `R` of `K̄ · e(E(C_b))` whose valuation ring contains the
chart (by `ι`), the value of `P` at the point `r ∘ ι` of the chart is `n • a(AJ_{y₀}(R)) + c₀`,
where `AJ_{y₀}(R)` is the Abel–Jacobi value at the centre of `R` (`towerPlaceAbel`).

Proof: write `g = m • AJ_η(q) + κ(t)` (`IsTowerAbelValue`); `κ` and `q` are defined over `K̄`
(`exists_kbar_comp_eq`). Take `n = -m`, `y₀ = q` and `c₀ = a(t)`. The Abel–Jacobi map
`C_{b,K̄} → J_{b,K̄}` based at `q` is defined over `𝒪_R`, with reductions its values at the centre
of `R` (`ConstantExtension.exists_basePoint_integers`); call `y` its point over `𝒪_R`. Read in
`Ω`, `y` is `-AJ_η(q)` (`map_basePoint_tensorGenericPoint`). So `P` and `a(-m • y + t)` agree in
`Ω`, hence over `𝒪_R` (`map_levelCoord_integers`), and reducing along `r` gives the claim. -/
theorem levelEval_eq_towerPlaceAbel (hF : IsCurveFunctionField K F)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) (p : ℕ) [Fact p.Prime]
    (𝒞 : CoverTower D.fE p) (b : ℕ) (Fb : AbelianVariety E) (a : (𝒞.𝒥 b).J ⟶ Fb)
    (g : (ofTC (𝒞.𝒥 b).J).Point (Ω F)) (hgv : D.IsTowerAbelValue 𝒞 b g) (c : Bool)
    (P : (ofTC Fb).Point (LevelCoord K F E (coverSubgroup f p b) c))
    (hP : (ofTC Fb).map (levelCoordVal _ c) P = AV.homPoint (ofTCHom a) _ g) :
    ∃ (n : ℤ) (_ : n ≠ 0) (y₀ : (𝒞.C b).Point (Kbar K F)) (c₀ : (ofTC Fb).Point (Kbar K F)),
      ∀ (R : TauCeti.Place (Kbar K F) (D.geomCoverField p b))
        (ι : levelChart K F (coverSubgroup f p b) c →ₐ[Kbar K F] R.integers),
        (∀ x, ((ι x : D.geomCoverField p b) : Ω F) = x) →
        ∀ r : R.integers →ₐ[Kbar K F] Kbar K F,
          (ofTC Fb).map (levelEval (r.comp ι)) P =
            n • AV.homPoint (ofTCHom a) _ (D.towerPlaceAbel 𝒞 b y₀ R) + c₀ := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have := D.isFractionRing_geomCoverField p b
  obtain ⟨m, hm, q, κ, t₀, rfl⟩ := hgv
  obtain ⟨κ', hκκ'⟩ := exists_kbar_comp_eq κ
  let qk : SAV.spec E (Kbar K F) ⟶ (𝒞.C b).toOver := SAV.specMap κ' ≫ q
  have hq : SAV.specMap (IsScalarTower.toAlgHom E (Kbar K F) (Ω F)) ≫ qk =
      SAV.specMap κ ≫ q := by
    rw [← Category.assoc, ← SAV.specMap_comp, hκκ']
  refine ⟨-m, neg_ne_zero.mpr hm, (𝒞.C b).rationalPointOfSpec qk,
    AV.homPoint (ofTCHom a) _ ((ofTC (𝒞.𝒥 b).J).map κ' t₀), fun R ι hι r ↦ ?_⟩
  -- `𝒪_R` as an `E`-algebra
  let : Algebra E R.integers :=
    ((algebraMap (Kbar K F) R.integers).comp (algebraMap E (Kbar K F))).toAlgebra
  have : IsScalarTower E (Kbar K F) R.integers := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨y, hyL, hyr⟩ := exists_basePoint_integers (𝒞.ηC b)
    (D.isFunctionField_geomCoverField 𝒞 b) (𝒞.𝒥 b).J
    ((𝒞.𝒥 b).abelJacobi (Kbar K F) ((𝒞.C b).rationalPointOfSpec qk)) R
  let ιE : LevelCoord K F E (coverSubgroup f p b) c →ₐ[E] R.integers :=
    { toRingHom := ι.toRingHom
      commutes' := fun e ↦ ι.commutes (algebraMap K (Kbar K F) (e : K)) }
  let incl : R.integers →ₐ[Kbar K F] D.geomCoverField p b :=
    IsScalarTower.toAlgHom (Kbar K F) R.integers (D.geomCoverField p b)
  let vL : D.geomCoverField p b →ₐ[Kbar K F] Ω F := (D.geomCoverField p b).val
  let κO : AlgebraicClosure E →ₐ[E] R.integers :=
    ((Algebra.ofId (Kbar K F) R.integers).restrictScalars E).comp κ'
  -- `y` read in `Ω` is `-AJ_η(q)`
  have hyΩ : (ofTC (𝒞.𝒥 b).J).map ((vL.comp incl).restrictScalars E) y =
      -D.towerAbelValue 𝒞 b q κ :=
    ((ofTC (𝒞.𝒥 b).J).map_comp (vL.restrictScalars E) (incl.restrictScalars E) y).trans
      ((congrArg _ hyL).trans (D.map_basePoint_tensorGenericPoint p 𝒞 b q κ qk hq))
  -- `P` read in `𝒪_R` is `-m • y + t₀`, pushed to `F_b`, as both agree in `Ω`
  have hx := D.map_levelCoord_integers p 𝒞 b Fb a c P m q κ t₀ hP R ιE (fun x ↦ hι x) κO
    (fun x ↦ ((congrArg vL (incl.commutes (κ' x))).trans (vL.commutes (κ' x))).trans
      (DFunLike.congr_fun hκκ' x)) y hyΩ
  -- specialize along `r`
  have hlev : levelEval (r.comp ι) = (r.restrictScalars E).comp ιE := AlgHom.ext fun _ ↦ rfl
  have hrκ : (r.restrictScalars E).comp κO = κ' := AlgHom.ext fun x ↦ r.commutes (κ' x)
  rw [hlev, SAV.AbVar.map_comp, hx, ← homPoint_map, map_add, map_zsmul, hyr r,
    ← SAV.AbVar.map_comp, hrκ, map_add, map_zsmul]
  rfl

end GeomCoverField

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety in
/-- **The values of `f_b` on a dense open part of a curve of the cover generate `F_b`**
(Proposition 7.2, layerfinite.tex l.94–99: "the invariant differentials of `F_n^{(i)}` inject into
those of `C_n^{(i)}` via the Abel map", that is, the Abel image of `C_n` generates the factor
`F_n`). Let `P` be the point of `F_b` over the chart `c` of the cover at level `b` with value
`a(g)` in `Ω`, where `g` is a tower Abel value (`IsTowerAbelValue`). For every nonzero `t` in the
chart, the differences of the values of `P` at the `K̄`-points of the chart where `t` does not
vanish generate `F_b(K̄)`.

Proof, with `L = K̄ · e(E(C_b))` the function field of `C_{b,K̄}` (`geomCoverField`):
* Outside a finite set `S` of places `R` of `L`, the chart lies in `𝒪_R` and `t` is a unit there
  (`exists_levelChart_le_integers`), so the residue map of `R` is a `K̄`-point of the chart with
  `χ(t) ≠ 0`.
* At that point the value of `P` is `n • a(AJ_{y₀}(R)) + c₀` for some `n ≠ 0`
  (`levelEval_eq_towerPlaceAbel`).
* The differences `AJ_{y₀}(R) - AJ_{y₀}(R')` for `R, R' ∉ S` generate `J_b(K̄)`
  (`JacobianData.closure_abelValue_sub_eq_top`, from `JacobianData.abel_jacobi` and
  `WeilPairing.exists_cls_eq`).
* `n • a` is onto on `K̄`-points: `a` by `ha` and `AV.lift_in_image`, and `n •` by
  `zsmul_surjective_of_isAlgClosed`. -/
theorem levelValues_generate (hF : IsCurveFunctionField K F)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) (p : ℕ) [Fact p.Prime]
    (𝒞 : CoverTower D.fE p) (b : ℕ) (Fb : AbelianVariety E) (a : (𝒞.𝒥 b).J ⟶ Fb)
    (ha : AlgebraicGeometry.Surjective (Hom.toOverHom a).left)
    (g : (ofTC (𝒞.𝒥 b).J).Point (Ω F)) (hgv : D.IsTowerAbelValue 𝒞 b g) (c : Bool)
    (P : (ofTC Fb).Point (LevelCoord K F E (coverSubgroup f p b) c))
    (hP : (ofTC Fb).map (levelCoordVal _ c) P = AV.homPoint (ofTCHom a) _ g)
    (t : levelChart K F (coverSubgroup f p b) c) (ht : t ≠ 0) :
    AddSubgroup.closure {v | ∃ χ χ' : levelChart K F (coverSubgroup f p b) c →ₐ[Kbar K F] Kbar K F,
      χ t ≠ 0 ∧ χ' t ≠ 0 ∧ v = (ofTC Fb).map (levelEval χ) P - (ofTC Fb).map (levelEval χ') P} =
      ⊤ := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have := D.isFractionRing_geomCoverField p b
  have hL := D.isFunctionField_geomCoverField 𝒞 b
  obtain ⟨n, hn, y₀, c₀, hval⟩ := D.levelEval_eq_towerPlaceAbel hF p 𝒞 b Fb a g hgv c P hP
  obtain ⟨S, hS⟩ := D.exists_levelChart_le_integers hF p b c hL t ht
  have hgen := (𝒞.𝒥 b).toJacobianData.closure_abelValue_sub_eq_top (𝒞.ηC b) (𝒞.flat_ηC b)
    (𝒞.mono_ηC b) hL y₀ S
  -- `n • a` is onto on `K̄`-points
  let h : (ofTC (𝒞.𝒥 b).J).Point (Kbar K F) →+ (ofTC Fb).Point (Kbar K F) :=
    n • AV.homPoint (ofTCHom a) (Kbar K F)
  have hsurj : Function.Surjective h := by
    intro x
    obtain ⟨y, hy⟩ := AV.lift_in_image (ofTCHom a) x (ha.surj (AV.image x))
    obtain ⟨z, hz⟩ := zsmul_surjective_of_isAlgClosed (𝒞.𝒥 b).J hn y
    refine ⟨z, ?_⟩
    change n • AV.homPoint (ofTCHom a) _ z = x
    rw [← map_zsmul, show n • z = y from hz]
    exact congrArg Additive.ofMul hy
  refine eq_top_iff.mpr ?_
  rw [← AddMonoidHom.range_eq_top.mpr hsurj, AddMonoidHom.range_eq_map, ← hgen,
    AddMonoidHom.map_closure]
  refine AddSubgroup.closure_mono ?_
  rintro _ ⟨v, ⟨R, R', hR, hR', rfl⟩, rfl⟩
  obtain ⟨ι, hι, hu⟩ := hS R hR
  obtain ⟨ι', hι', hu'⟩ := hS R' hR'
  obtain ⟨r, -⟩ := ConstantExtension.exists_isLocalHom_residue hL R
  obtain ⟨r', -⟩ := ConstantExtension.exists_isLocalHom_residue hL R'
  refine ⟨r.comp ι, r'.comp ι', (hu.map r).ne_zero, (hu'.map r').ne_zero, ?_⟩
  rw [hval R ι hι r, hval R' ι' hι' r', add_sub_add_right_eq_sub]
  change n • AV.homPoint (ofTCHom a) _ (_ - _) = _
  rw [map_sub, zsmul_sub]
  rfl

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety in
/-- **Each coordinate of the image of the cover space generates** (Proposition 7.2,
layerfinite.tex l.94–99: "its maps to the individual curves at level `n` are dominant", and the
invariant differentials of `F_n^{(i)}` inject into those of `C_n^{(i)}` via the Abel map). Let `C`
be an abelian subvariety of `B = (Res_{E/ℚ} F_b)_{ℚ̄}` containing `Z(ℚ̄) − u`, where `Z` is the
closure of the image of a point `y` of the cover space over the nondegenerate locus `x`. Then
every coordinate `σ` maps the `ℚ̄`-points of `C` onto `F_b(ℚ̄)` (with `E` acting through `σ`).

Proof (`exists_resCoord_eq_of_generates`, PartI/LevelDominance.lean): the coordinate `ι` of `y` is
the generic point of the chart of `C_b^ι`, since `x` is nondegenerate and the cover is finite
(`comap_single_eq_bot`). By Chevalley's theorem and the Nullstellensatz, every `K̄`-point `χ` of a
dense open `D(t)` of that chart is the coordinate `ι` of a `K̄`-point of the closure of `y`
(`exists_algHom_lift_of_comap_eq_bot`). The image of that point is a `ℚ̄`-point of `Z` whose
coordinate `σ` is the value of `P (s ι)` at `χ`, so the coordinates `σ` of `C(ℚ̄)` contain the
differences of these values. These generate `F_b(K̄)` (`levelValues_generate`: the Abel image of a
dense open part of `C_b` generates `J_b`, and `a` and multiplication by `m` are onto). -/
theorem exists_resCoord_eq_of_levelMap (hF : IsCurveFunctionField K F)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) (p : ℕ) [Fact p.Prime]
    (𝒞 : CoverTower D.fE p) (x : TowerSpace K F E) (hx : NondegenerateAt x) (b : ℕ)
    (Fb : AbelianVariety E) (a : (𝒞.𝒥 b).J ⟶ Fb)
    (ha : AlgebraicGeometry.Surjective (Hom.toOverHom a).left)
    (W : Weil.Restriction ℚ E (ofTC Fb)) (j : AlgebraicClosure ℚ →+* Kbar K F)
    (g : (ofTC (𝒞.𝒥 b).J).Point (Ω F)) (hgv : D.IsTowerAbelValue 𝒞 b g)
    (P : ∀ c : Bool, (ofTC Fb).Point (LevelCoord K F E (coverSubgroup f p b) c))
    (hP : ∀ c, (ofTC Fb).map (levelCoordVal _ c) (P c) = AV.homPoint (ofTCHom a) _ g)
    (s : Coord K F E → Bool) (y : LevelSpace K F E (coverSubgroup f p b) s)
    (hy : levelProj _ s y = x) (C : Subvariety (W.abVar.baseChange (AlgebraicClosure ℚ)))
    (u : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ))
    (hC : ∀ z : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ),
      image z ∈ closure {levelMap j _ s W P y} → z - u ∈ C.points)
    (σ : E →ₐ[ℚ] AlgebraicClosure ℚ) (w : (ofTC Fb).Point (Twist σ (AlgebraicClosure ℚ))) :
    ∃ c ∈ C.points, resCoord W σ c = w :=
  exists_resCoord_eq_of_generates j hF (D.finite_inclusion_levelChart_coverSubgroup hF p b) s W P y
    (hy ▸ hx) C u hC σ
    (fun t ht ↦ D.levelValues_generate hF p 𝒞 b Fb a ha g hgv _ (P _) (hP _) t ht) w

/-- `resPointEquiv` is natural in the `ℚ̄`-algebra (`levelSplit_map`, with `resPointEquiv`
unfolded). -/
theorem resPointEquiv_map {E : IntermediateField ℚ K} {Fb : SAV.AbVar E}
    (W : Weil.Restriction ℚ E Fb) {R L : Type}
    [CommRing R] [Algebra ℚ R] [Algebra (AlgebraicClosure ℚ) R]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) R] [CommRing L] [Algebra ℚ L]
    [Algebra (AlgebraicClosure ℚ) L] [IsScalarTower ℚ (AlgebraicClosure ℚ) L]
    (ψ : R →ₐ[AlgebraicClosure ℚ] L) (x : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point R)
    (σ : E →ₐ[ℚ] AlgebraicClosure ℚ) :
    resPointEquiv W L ((W.abVar.baseChange (AlgebraicClosure ℚ)).map ψ x) σ =
      Fb.map (AV.twistMap σ ψ) (resPointEquiv W R x σ) :=
  levelSplit_map W ψ x σ

/-- A point `X` of `B = (Res_{E/ℚ} F)_{ℚ̄}` over `R` whose coordinates are those of `α ∘ Q` plus
those of a `ℚ̄`-point `c` is `α ∘ Q + c`. -/
theorem toMul_sub_eq_of_resPointEquiv {E : IntermediateField ℚ K} {Fb : SAV.AbVar E}
    (W : Weil.Restriction ℚ E Fb)
    {R : Type} [CommRing R] [Algebra ℚ R] [Algebra (AlgebraicClosure ℚ) R]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) R]
    (X Q : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point R)
    (c : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ))
    (α : (W.abVar.baseChange (AlgebraicClosure ℚ)).sch ⟶
      (W.abVar.baseChange (AlgebraicClosure ℚ)).sch)
    (h : ∀ σ, resPointEquiv W R X σ = resPointEquiv W R (Additive.ofMul (Additive.toMul Q ≫ α)) σ +
      Fb.map (AV.twistMap σ (Algebra.ofId (AlgebraicClosure ℚ) R)) (resCoord W σ c)) :
    Additive.toMul (X - (W.abVar.baseChange (AlgebraicClosure ℚ)).map
      (Algebra.ofId (AlgebraicClosure ℚ) R) c) = Additive.toMul Q ≫ α := by
  have h' : X - (W.abVar.baseChange (AlgebraicClosure ℚ)).map
      (Algebra.ofId (AlgebraicClosure ℚ) R) c = Additive.ofMul (Additive.toMul Q ≫ α) := by
    apply (resPointEquiv W R).injective
    funext σ
    rw [map_sub, Pi.sub_apply, h σ, resPointEquiv_map W _ c σ, ← resCoord_apply,
      add_sub_cancel_right]
  exact congrArg Additive.toMul h'

/-- Any two embeddings over `E` of the algebraic closure `Ē` into `Ω` differ by an automorphism
of `Ē`: both have image the algebraic closure of `E` in `Ω`. -/
theorem exists_comp_eq_of_algClosure {E : IntermediateField ℚ K}
    (κ κ' : AlgebraicClosure E →ₐ[E] Ω F) :
    ∃ σ : AlgebraicClosure E →ₐ[E] AlgebraicClosure E, κ.comp σ = κ' := by
  let A := algebraicClosure E (Ω F)
  have hmem (ψ : AlgebraicClosure E →ₐ[E] Ω F) (c : AlgebraicClosure E) : ψ c ∈ A :=
    mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic c).algHom ψ)
  let κA : AlgebraicClosure E →ₐ[E] A := κ.codRestrict A.toSubalgebra (hmem κ)
  let κA' : AlgebraicClosure E →ₐ[E] A := κ'.codRestrict A.toSubalgebra (hmem κ')
  have : Module.IsTorsionFree E A := DivisionSemiring.to_moduleIsTorsionFree
  have : Module.IsTorsionFree E (AlgebraicClosure E) := DivisionSemiring.to_moduleIsTorsionFree
  let g : A →ₐ[E] AlgebraicClosure E := IsAlgClosed.lift
  have hbij := (Algebra.IsAlgebraic.algHom_bijective₂ κA g).1
  let eA := AlgEquiv.ofBijective κA hbij
  refine ⟨eA.symm.toAlgHom.comp κA', AlgHom.ext fun c ↦ ?_⟩
  change ((κA (eA.symm (κA' c)) : A) : Ω F) = κ' c
  rw [show κA (eA.symm (κA' c)) = eA (eA.symm (κA' c)) from rfl, AlgEquiv.apply_symm_apply]
  rfl

/-- A generic value of a normalized Abel map can be written with any given embedding `κ` of the
constants: changing `κ` moves the constant point `q` and the constant `t`. -/
theorem IsTowerAbelValue.exists_of_emb {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} {E : IntermediateField ℚ K} {D : MarkDescent φ f E} {p : ℕ}
    [Fact p.Prime] {𝒞 : CoverTower D.fE p} {n : ℕ} {g : (ofTC (𝒞.𝒥 n).J).Point (Ω F)}
    (hg : D.IsTowerAbelValue 𝒞 n g) (κ : AlgebraicClosure E →ₐ[E] Ω F) :
    ∃ (m : ℤ) (_ : m ≠ 0) (q : SAV.spec E (AlgebraicClosure E) ⟶ (𝒞.C n).toOver)
      (t : (ofTC (𝒞.𝒥 n).J).Point (AlgebraicClosure E)),
      g = m • D.towerAbelValue 𝒞 n q κ + (ofTC (𝒞.𝒥 n).J).map κ t := by
  obtain ⟨m, hm, q, κ', t, rfl⟩ := hg
  obtain ⟨σ, rfl⟩ := exists_comp_eq_of_algClosure κ κ'
  refine ⟨m, hm, specMap σ ≫ q, (ofTC (𝒞.𝒥 n).J).map σ t, ?_⟩
  rw [← SAV.AbVar.map_comp]
  congr 2
  simp only [towerAbelValue, specMap_comp, Category.assoc]

/-- The Abel value of the tower at `q` is minus the value at the generic point of the Abel map
based at `q` (`abelValue_abelJacobi_swap`). -/
theorem towerAbelValue_eq_neg {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) {p : ℕ} [Fact p.Prime]
    (𝒞 : CoverTower D.fE p) (n : ℕ)
    (q : SAV.spec E (AlgebraicClosure E) ⟶ (𝒞.C n).toOver) (κ : AlgebraicClosure E →ₐ[E] Ω F) :
    D.towerAbelValue 𝒞 n q κ = -abelValue (ofTC (𝒞.𝒥 n).J)
      ((𝒞.𝒥 n).abelJacobi (AlgebraicClosure E) ((𝒞.C n).rationalPointOfSpec q)) κ
      (specMap (D.coverEmb p n) ≫ 𝒞.ηC n) := by
  rw [towerAbelValue, JacobianData.genericAbel,
    abelValue_abelJacobi_baseChange_field (𝒞.𝒥 n) (D.coverEmb p n) (𝒞.ηC n),
    abelValue_abelJacobi_swap,
    abelValue_abelJacobi_baseChange_field (𝒞.𝒥 n) κ q]

open Classical in
/-- The coordinate `σ` of `levelPoint` is the point `P` on the chart of the coordinate
`coordOf j σ`. -/
theorem resPointEquiv_levelPoint {E : IntermediateField ℚ K} (j : AlgebraicClosure ℚ →+* Kbar K F)
    (U : Subgroup (Pi1 K F)) (s : Coord K F E → Bool) {Fb : AbVar E}
    (W : Weil.Restriction ℚ E Fb) (P : ∀ b : Bool, Fb.Point (LevelCoord K F E U b))
    (σ : E →ₐ[ℚ] AlgebraicClosure ℚ) :
    letI := levelAlgebra (E := E) j U s
    haveI : IsScalarTower ℚ (AlgebraicClosure ℚ) (LevelChartRing K F E U s) :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    resPointEquiv W (LevelChartRing K F E U s) (levelPoint j U s W P) σ =
      Fb.map (levelCoordIncl j U s σ) (P (s (coordOf j σ))) := by
  let := levelAlgebra (E := E) j U s
  have : IsScalarTower ℚ (AlgebraicClosure ℚ) (LevelChartRing K F E U s) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  exact congrFun ((resPointEquiv W _).apply_symm_apply _) σ

section LevelDeckCoord

variable {E : IntermediateField ℚ K}

/-- An embedding `κ : Ē → Ω` over `E` lands in the algebraic closure `K̄` of `K` in `Ω`. -/
noncomputable def kbarEmb (κ : AlgebraicClosure E →ₐ[E] Ω F) :
    AlgebraicClosure E →ₐ[E] Kbar K F where
  toFun c := ⟨κ c, mem_algebraicClosure_iff.mpr
    (((Algebra.IsAlgebraic.isAlgebraic c).algHom κ).tower_top K)⟩
  map_one' := Subtype.ext (map_one κ)
  map_mul' x y := Subtype.ext (map_mul κ x y)
  map_zero' := Subtype.ext (map_zero κ)
  map_add' x y := Subtype.ext (map_add κ x y)
  commutes' a := Subtype.ext (κ.commutes a)

/-- The constants `Ē` of a chart of the cover, through `κ : Ē → K̄`. -/
noncomputable def levelConst (κ : AlgebraicClosure E →ₐ[E] Ω F) (U : Subgroup (Pi1 K F))
    (b : Bool) : AlgebraicClosure E →ₐ[E] LevelCoord K F E U b where
  toRingHom := (algebraMap (Kbar K F) (levelChart K F U b)).comp (kbarEmb κ).toRingHom
  commutes' a := Subtype.ext (κ.commutes a)

/-- A deck transformation as an `E`-algebra endomorphism of the chart `LevelCoord U b`. -/
noncomputable def levelDeckCoord {U : Subgroup (Pi1 K F)} (γ : levelDeck K F U) (b : Bool) :
    LevelCoord K F E U b →ₐ[E] LevelCoord K F E U b where
  toRingHom := (γ.1 : Ω F →+* Ω F).restrict (levelChart K F U b) (levelChart K F U b)
    fun _ ha ↦ levelDeck_apply_mem γ.2 ha
  commutes' a := Subtype.ext ((galAlgHomE (E := E) (γ : Gal(Ω F / F))).commutes a)

/-- On the constants, the inclusion of a chart into `Ω` is `κ`. -/
theorem levelCoordVal_comp_levelConst (κ : AlgebraicClosure E →ₐ[E] Ω F)
    (U : Subgroup (Pi1 K F)) (b : Bool) : (levelCoordVal U b).comp (levelConst κ U b) = κ :=
  AlgHom.ext fun _ ↦ rfl

/-- `levelDeckCoord γ` is the restriction of `γ` to the chart. -/
theorem levelCoordVal_comp_levelDeckCoord {U : Subgroup (Pi1 K F)} (γ : levelDeck K F U)
    (b : Bool) : (levelCoordVal (E := E) U b).comp (levelDeckCoord γ b) =
      (galAlgHomE (γ : Gal(Ω F / F))).comp (levelCoordVal U b) :=
  AlgHom.ext fun _ ↦ rfl

/-- A chart of the cover is a domain, as a subring of `Ω`. -/
instance (U : Subgroup (Pi1 K F)) (b : Bool) : IsDomain (LevelCoord K F E U b) :=
  inferInstanceAs (IsDomain (levelChart K F U b))

/-- The points of an abelian variety over a chart of the cover inject into those over `Ω`
(`PointKummer.map_injective`). -/
theorem map_levelCoordVal_injective (A : AbVar E) (U : Subgroup (Pi1 K F)) (b : Bool) :
    Function.Injective (A.map (levelCoordVal (E := E) U b)) :=
  PointKummer.map_injective A (levelCoordVal U b) Subtype.val_injective

variable (j : AlgebraicClosure ℚ →+* Kbar K F)

/-- `j : ℚ̄ → K̄` is an isomorphism: both are algebraic closures of `ℚ`. -/
noncomputable def jEquiv : AlgebraicClosure ℚ ≃+* Kbar K F :=
  RingEquiv.ofBijective j ⟨j.injective, by
    let e := IsAlgClosure.equivOfAlgebraic ℚ K (Kbar K F) (AlgebraicClosure ℚ)
    exact (Algebra.IsAlgebraic.algHom_bijective₂ j.toRatAlgHom e.toAlgHom).1.2⟩

/-- The constants of the coordinate `σ`: `j⁻¹ ∘ ι.aut ∘ κ : Ē → ℚ̄` for `ι = coordOf j σ`, an
`E`-algebra map when `E` acts on `ℚ̄` through `σ`. -/
noncomputable def coordConstEmb (κ : AlgebraicClosure E →ₐ[E] Ω F)
    (σ : E →ₐ[ℚ] AlgebraicClosure ℚ) : AlgebraicClosure E →ₐ[E] Twist σ (AlgebraicClosure ℚ) where
  toRingHom := (jEquiv j).symm.toRingHom.comp
    ((coordOf j σ).aut.toRingHom.comp (kbarEmb κ).toRingHom)
  commutes' a := by
    change (jEquiv j).symm ((coordOf j σ).aut (kbarEmb κ (algebraMap E _ a))) = σ a
    rw [AlgHom.commutes]
    change (jEquiv j).symm ((coordOf j σ).aut (algebraMap K (Kbar K F) (a : K))) = σ a
    rw [Coord.aut_apply_embedding]
    exact (jEquiv j).symm_apply_apply (σ a)

open Classical in
/-- On the constants, the coordinate `σ` of the map to `B` is `coordConstEmb`. -/
theorem levelCoordIncl_comp_levelConst (κ : AlgebraicClosure E →ₐ[E] Ω F)
    (U : Subgroup (Pi1 K F)) (s : Coord K F E → Bool) (σ : E →ₐ[ℚ] AlgebraicClosure ℚ) :
    letI := levelAlgebra (E := E) j U s
    (levelCoordIncl j U s σ).comp (levelConst κ U (s (coordOf j σ))) =
      (AV.twistMap σ (Algebra.ofId (AlgebraicClosure ℚ) (LevelChartRing K F E U s))).comp
        (coordConstEmb j κ σ) := by
  let := levelAlgebra (E := E) j U s
  ext c
  change PiTensorProduct.singleAlgHom (R := Kbar K F)
      (A := fun ι ↦ LevelRing K F E U (s ι) ι) (coordOf j σ)
      (algebraMap (Kbar K F) (levelChart K F U _) (kbarEmb κ c)) =
    algebraMap (Kbar K F) (LevelChartRing K F E U s)
      (j ((jEquiv j).symm ((coordOf j σ).aut (kbarEmb κ c))))
  have h : (algebraMap (Kbar K F) (levelChart K F U _) (kbarEmb κ c) :
      LevelRing K F E U (s (coordOf j σ)) (coordOf j σ)) =
      algebraMap (Kbar K F) (LevelRing K F E U (s (coordOf j σ)) (coordOf j σ))
        ((coordOf j σ).aut (kbarEmb κ c)) := by
    change _ = algebraMap (Kbar K F) (levelChart K F U _)
      ((coordOf j σ).aut.symm ((coordOf j σ).aut _))
    rw [RingEquiv.symm_apply_apply]
  rw [h, AlgHom.commutes]
  congr 1
  exact ((jEquiv j).apply_symm_apply _).symm

open Classical in
/-- On the chart of the coordinate `σ`, the deck family `γ` acts through `γ (coordOf j σ)`
(`levelDeckMap_single`). -/
theorem twistMap_levelDeckAlgHom_comp (U : Subgroup (Pi1 K F)) (s : Coord K F E → Bool)
    (γ : Coord K F E → levelDeck K F U) (σ : E →ₐ[ℚ] AlgebraicClosure ℚ) :
    letI := levelAlgebra (E := E) j U s
    (AV.twistMap σ (levelDeckAlgHom j s γ)).comp (levelCoordIncl j U s σ) =
      (levelCoordIncl j U s σ).comp (levelDeckCoord (γ (coordOf j σ)) (s (coordOf j σ))) := by
  let := levelAlgebra (E := E) j U s
  ext x
  exact levelDeckMap_single s γ (coordOf j σ) x

end LevelDeckCoord

/-- The generic point of the cover `C_b` and its image under a deck transformation `γ` have the
same image in `X`: `γ` fixes the function field `F ⊇ e(FE)` of `X` (`e_field`). -/
theorem comp_π_galAlgHomE_coverEmb {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} {E : IntermediateField ℚ K} (D : MarkDescent φ f E) {p : ℕ}
    [Fact p.Prime] (𝒞 : CoverTower D.fE p) (b : ℕ) (γ : levelDeck K F (coverSubgroup f p b)) :
    (specMap (D.coverEmb p b) ≫ 𝒞.ηC b) ≫ 𝒞.π b =
      (specMap ((galAlgHomE (E := E) (γ : Gal(Ω F / F))).comp (D.coverEmb p b)) ≫ 𝒞.ηC b) ≫
        𝒞.π b := by
  have hfix : (galAlgHomE (E := E) (γ : Gal(Ω F / F))).comp ((D.coverEmb p b).comp
      (IsScalarTower.toAlgHom E D.FE (coverField D.fE p b))) =
      (D.coverEmb p b).comp (IsScalarTower.toAlgHom E D.FE (coverField D.fE p b)) := by
    ext y
    obtain ⟨z, hz⟩ := D.e_field y
    change (γ : Gal(Ω F / F)) (D.e (algebraMap D.FE (Ω D.FE) y)) =
      D.e (algebraMap D.FE (Ω D.FE) y)
    rw [hz, AlgEquiv.commutes]
  rw [Category.assoc, Category.assoc, 𝒞.ηC_π, ← Category.assoc, ← Category.assoc,
    ← specMap_comp, ← specMap_comp, AlgHom.comp_assoc, hfix]

set_option maxHeartbeats 400000 in
open CategoryTheory.Limits in
/-- **The deck element is read on the roots of the Abel value** (layerfinite.tex l.45–46: the
cover is the pullback of `[p^b]` by the Abel map, and its deck transformations translate the roots).
Let `γ` be a deck transformation of the level-`b` cover and `t ∈ T_b` such that `γ` moves the
generic point of `C_{b,Ē}` (through `coverEmb` and `κ`) by `τ_b(t)`. Then `γ` translates every
`p^b`-th root of `abelXValue = AJ_η(q)` by `-κ(t)`.

Proof. Let `Θ = φ_b(η_b)` be the value of `φ_b` at the generic point. Then `γ Θ = φ_b(τ_b(t) η_b) =
Θ + κ(t)` (`τ_φ`). By `φ_pow`, `p^b Θ = AJ_{x₀}(η)`, and `AJ_η(q) + AJ_{x₀}(η) = AJ_{x₀}(q)`
(`abelValue_abelJacobi_swap`, `abelValue_abelJacobi_translate`), a constant. So for a root `Φ`,
`p^b (Φ + Θ)` is constant, and `Φ + Θ` is constant too: `J_X(Ē)` is divisible (`SAV.PowAPI.surj`)
and `p^b`-torsion over `Ω` is constant (`SAV.PowAPI.desc`). As `γ` fixes `K̄`, it fixes `Φ + Θ`, so
`γ Φ = Φ + Θ - γ Θ = Φ - κ(t)`. -/
theorem map_root_of_deck {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) {p : ℕ} [Fact p.Prime]
    (𝒞 : CoverTower D.fE p) (b : ℕ) (q : SAV.spec E (AlgebraicClosure E) ⟶ 𝒞.X.toOver)
    (κ : AlgebraicClosure E →ₐ[E] Ω F) (γ : levelDeck K F (coverSubgroup f p b)) (t : 𝒞.Deck b)
    (ht : baseChangePoint κ
        (specMap ((galAlgHomE (γ : Gal(Ω F / F))).comp (D.coverEmb p b)) ≫ 𝒞.ηC b) =
      baseChangePoint κ (specMap (D.coverEmb p b) ≫ 𝒞.ηC b) ≫ (𝒞.τ b t).hom.left)
    (Φ : (ofTC 𝒞.𝒥X.J).Point (Ω F)) (hΦ : p ^ b • Φ = D.abelXValue 𝒞 q κ) :
    (ofTC 𝒞.𝒥X.J).map (galAlgHomE (γ : Gal(Ω F / F))) Φ =
      Φ - (ofTC 𝒞.𝒥X.J).map κ (Multiplicative.toAdd t).1 := by
  classical
  have hN : 0 < p ^ b := pow_pos (Fact.out : p.Prime).pos b
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  let γE : Ω F →ₐ[E] Ω F := galAlgHomE (γ : Gal(Ω F / F))
  -- `γ` fixes the constants.
  have hγκ : γE.comp κ = κ := AlgHom.ext fun c ↦ γ.2.1 _ (kbarEmb κ c).2
  change (ofTC 𝒞.𝒥X.J).map γE Φ = _
  -- `γ` is a token under `MonObj`, so it is not mentioned from here on.
  open scoped CategoryTheory.MonObj in
  · -- The generic point of `C_b`, over `Ē` through `κ`.
    let y₀ : SAV.spec E (Ω F) ⟶ (𝒞.C b).toOver := specMap (D.coverEmb p b) ≫ 𝒞.ηC b
    let Y : Over (Spec (.of (AlgebraicClosure E))) := Over.mk (SAV.specMap κ).left
    let z : Y ⟶ (𝒞.C b).baseChange (AlgebraicClosure E) :=
      Over.homMk (baseChangePoint κ y₀) (pullback.lift_snd _ _ _)
    let g : SAV.spec E (Ω F) ⟶
        (Over.map (Spec.map (CommRingCat.ofHom (algebraMap E (AlgebraicClosure E))))).obj Y :=
      Over.homMk (𝟙 _) (by
        change 𝟙 _ ≫ (SAV.specMap κ).left ≫ _ = _
        rw [Category.id_comp]
        exact (SAV.specMap κ).w)
    have hg : g ≫ toSpecOver Y = SAV.specMap κ := by
      ext1
      exact Category.id_comp _
    -- `Θ = φ_b(η_b)`.
    let Θ₀ : SAV.spec E (Ω F) ⟶ 𝒞.𝒥X.J.toOver :=
      g ≫ (Over.map (Spec.map (CommRingCat.ofHom (algebraMap E (AlgebraicClosure E))))).map z ≫
        𝒞.φ b
    let Θ : (ofTC 𝒞.𝒥X.J).Point (Ω F) :=
      show Additive (SAV.spec E (Ω F) ⟶ 𝒞.𝒥X.J.toOver) from Additive.ofMul Θ₀
    -- `γ Θ = Θ + κ(t)`.
    have hγz : (specMap γE).left ≫ baseChangePoint κ y₀ =
        baseChangePoint κ y₀ ≫ (𝒞.τ b t).hom.left := by
      rw [← ht]
      apply pullback.hom_ext
      · simp only [Category.assoc, baseChangePoint, pullback.lift_fst, y₀, specMap_comp,
          Over.comp_left]
        rfl
      · simp only [Category.assoc, baseChangePoint, pullback.lift_snd, ← Over.comp_left,
          ← specMap_comp, hγκ]
    have hγΘ : (ofTC 𝒞.𝒥X.J).map γE Θ = Θ + (ofTC 𝒞.𝒥X.J).map κ (Multiplicative.toAdd t).1 := by
      have h2 : specMap γE ≫ g ≫
          (Over.map (Spec.map (CommRingCat.ofHom (algebraMap E (AlgebraicClosure E))))).map z =
          g ≫ (Over.map (Spec.map (CommRingCat.ofHom (algebraMap E (AlgebraicClosure E))))).map
            (z ≫ (𝒞.τ b t).hom) := by
        ext1
        change (specMap γE).left ≫ 𝟙 _ ≫ baseChangePoint κ y₀ =
          𝟙 _ ≫ baseChangePoint κ y₀ ≫ (𝒞.τ b t).hom.left
        rw [Category.id_comp, Category.id_comp, hγz]
      have hτ : (Over.map (Spec.map (CommRingCat.ofHom (algebraMap E (AlgebraicClosure E))))).map
          (𝒞.τ b t).hom ≫ 𝒞.φ b = 𝒞.φ b * (toSpecOver _ ≫ 𝒞.deckPt t) := 𝒞.τ_φ b t
      change Additive.ofMul (specMap γE ≫ Θ₀) =
        Additive.ofMul (Θ₀ * (specMap κ ≫ 𝒞.deckPt t))
      congr 1
      rw [show specMap γE ≫ Θ₀ = (specMap γE ≫ g ≫ (Over.map (Spec.map (CommRingCat.ofHom
        (algebraMap E (AlgebraicClosure E))))).map z) ≫ 𝒞.φ b by simp only [Θ₀, Category.assoc],
        h2, Functor.map_comp, Category.assoc, Category.assoc, hτ, MonObj.comp_mul, MonObj.comp_mul,
        map_toSpecOver_assoc, reassoc_of% hg]
    -- `p^b Θ = AJ_{x₀}(η)`.
    have hpowΘ : p ^ b • Θ = abelValue (ofTC 𝒞.𝒥X.J)
        (𝒞.𝒥X.abelJacobi (AlgebraicClosure E) 𝒞.x₀) κ (y₀ ≫ 𝒞.π b) := by
      have hφp : 𝒞.φ b ^ p ^ b = LocalCover.toJacOver 𝒞.𝒥X
          ((baseChangeOver E (AlgebraicClosure E)).map (𝒞.π b) ≫
            𝒞.𝒥X.abelJacobi (AlgebraicClosure E) 𝒞.x₀) := by
        rw [𝒞.φ_pow, LocalCover.toJacOver_eq]
      let z' : Y ⟶ 𝒞.X.baseChange (AlgebraicClosure E) :=
        Over.homMk (baseChangePoint κ (y₀ ≫ 𝒞.π b)) (pullback.lift_snd _ _ _)
      have hzπ : z ≫ (baseChangeOver E (AlgebraicClosure E)).map (𝒞.π b) = z' := by
        ext1
        change baseChangePoint κ y₀ ≫ ((baseChangeOver E (AlgebraicClosure E)).map (𝒞.π b)).left =
          baseChangePoint κ (y₀ ≫ 𝒞.π b)
        apply pullback.hom_ext
        · rw [Category.assoc, pullback_map_left_fst, baseChangePoint, baseChangePoint,
            pullback.lift_fst_assoc, pullback.lift_fst]
          rfl
        · rw [Category.assoc, pullback_map_left_snd]
          simp only [baseChangePoint, pullback.lift_snd]
      have hval : g ≫ LocalCover.toJacOver 𝒞.𝒥X (z' ≫ 𝒞.𝒥X.abelJacobi (AlgebraicClosure E) 𝒞.x₀) =
          baseChangeValue (Z := 𝒞.𝒥X.J.toOver) (𝒞.𝒥X.abelJacobi (AlgebraicClosure E) 𝒞.x₀) κ
            (y₀ ≫ 𝒞.π b) := by
        ext1
        rw [LocalCover.toJacOver_eq]
        change 𝟙 _ ≫ (baseChangePoint κ (y₀ ≫ 𝒞.π b) ≫
            (𝒞.𝒥X.abelJacobi (AlgebraicClosure E) 𝒞.x₀).left) ≫ pullback.fst _ _ =
          baseChangePoint κ (y₀ ≫ 𝒞.π b) ≫ (𝒞.𝒥X.abelJacobi (AlgebraicClosure E) 𝒞.x₀).left ≫
            pullback.fst _ _
        rw [Category.id_comp]
        exact Category.assoc _ _ _
      have hpow : Θ₀ ^ p ^ b =
          g ≫ LocalCover.toJacOver 𝒞.𝒥X (z' ≫ 𝒞.𝒥X.abelJacobi (AlgebraicClosure E) 𝒞.x₀) := by
        simp only [Θ₀, ← MonObj.comp_pow, hφp, ← LocalCover.toJacOver_comp, reassoc_of% hzπ]
      change Additive.ofMul (Θ₀ ^ p ^ b) = _
      rw [hpow, hval]
      rfl
    have hy₀π : y₀ ≫ 𝒞.π b = specMap D.baseEmb ≫ 𝒞.ηX := by
      simp only [y₀, Category.assoc, 𝒞.ηC_π]
      rw [← Category.assoc, ← specMap_comp]
      rfl
    -- `AJ_η(q) = -AJ_q(η)`.
    have hD : D.abelXValue 𝒞 q κ = -abelValue (ofTC 𝒞.𝒥X.J)
        (𝒞.𝒥X.abelJacobi (Ω F) (𝒞.X.rationalPointOfSpec (specMap κ ≫ q))) (AlgHom.id E (Ω F))
        (specMap D.baseEmb ≫ 𝒞.ηX) := by
      rw [abelXValue, JacobianData.genericAbel,
        abelValue_abelJacobi_baseChange_field 𝒞.𝒥X D.baseEmb 𝒞.ηX, abelValue_abelJacobi_swap]
    -- The base point `x₀` as a morphism `Spec Ē → X`.
    have hx : 𝒞.x₀.left ≫ pullback.snd _ _ = 𝟙 _ := by simpa using Over.w 𝒞.x₀
    let x₀' : SAV.spec E (AlgebraicClosure E) ⟶ 𝒞.X.toOver :=
      Over.homMk (𝒞.x₀.left ≫ pullback.fst _ _) (by
        change (𝒞.x₀.left ≫ pullback.fst _ _) ≫ 𝒞.X.toOver.hom = _
        rw [Category.assoc, pullback.condition, ← Category.assoc, hx, Category.id_comp]
        rfl)
    have hx₀ : 𝒞.X.rationalPointOfSpec x₀' = 𝒞.x₀ := by
      ext1
      rw [SmoothProjCurve.rationalPointOfSpec_left]
      apply pullback.hom_ext
      · rw [baseChangePoint, pullback.lift_fst]
        rfl
      · rw [baseChangePoint, pullback.lift_snd, hx, specMap_id]
        rfl
    clear_value x₀'
    have hC' : abelValue (ofTC 𝒞.𝒥X.J) (𝒞.𝒥X.abelJacobi (AlgebraicClosure E) 𝒞.x₀) κ
        (specMap D.baseEmb ≫ 𝒞.ηX) = abelValue (ofTC 𝒞.𝒥X.J)
          (𝒞.𝒥X.abelJacobi (Ω F) (𝒞.X.rationalPointOfSpec (specMap κ ≫ x₀')))
          (AlgHom.id E (Ω F)) (specMap D.baseEmb ≫ 𝒞.ηX) := by
      have e := abelValue_abelJacobi_baseChange_field 𝒞.𝒥X κ x₀' (specMap D.baseEmb ≫ 𝒞.ηX)
      rw [hx₀] at e
      exact e
    -- The constant `AJ_{x₀}(q)`.
    let c₀ : (ofTC 𝒞.𝒥X.J).Point (AlgebraicClosure E) := abelValue (ofTC 𝒞.𝒥X.J)
      (𝒞.𝒥X.abelJacobi (AlgebraicClosure E) (𝒞.X.rationalPointOfSpec x₀'))
      (AlgHom.id E (AlgebraicClosure E)) q
    have hconst : abelValue (ofTC 𝒞.𝒥X.J)
        (𝒞.𝒥X.abelJacobi (Ω F) (𝒞.X.rationalPointOfSpec (specMap κ ≫ x₀')))
        (AlgHom.id E (Ω F)) (specMap κ ≫ q) = (ofTC 𝒞.𝒥X.J).map κ c₀ := by
      have e1 := map_abelValue (ofTC 𝒞.𝒥X.J)
        (𝒞.𝒥X.abelJacobi (AlgebraicClosure E) (𝒞.X.rationalPointOfSpec x₀'))
        (AlgHom.id E (AlgebraicClosure E)) κ κ (AlgHom.comp_id κ) q
      have e2 := abelValue_abelJacobi_baseChange_field 𝒞.𝒥X κ x₀' (specMap κ ≫ q)
      rw [← e2, ← e1]
    clear_value Θ c₀
    have hsum : p ^ b • (Φ + Θ) = (ofTC 𝒞.𝒥X.J).map κ c₀ := by
      rw [smul_add, hΦ, hpowΘ, hy₀π, hD, hC',
        abelValue_abelJacobi_translate 𝒞.𝒥X (specMap κ ≫ x₀') (specMap κ ≫ q), hconst]
      abel
    -- So `Φ + Θ` is constant.
    obtain ⟨a, ha⟩ := SAV.PowAPI.surj (ofTC 𝒞.𝒥X.J) (AlgebraicClosure E) hN c₀
    obtain ⟨s, -, hs⟩ := SAV.PowAPI.desc (ofTC 𝒞.𝒥X.J) hN κ
      (Φ + Θ - (ofTC 𝒞.𝒥X.J).map κ a) (by
        rw [smul_sub, hsum, ← map_nsmul]
        change _ - (ofTC 𝒞.𝒥X.J).map κ (p ^ b • a) = 0
        rw [show p ^ b • a = c₀ from ha, sub_self])
    have hΦc : Φ = (ofTC 𝒞.𝒥X.J).map κ (a + s) - Θ := by
      rw [map_add, hs]
      abel
    have hfix : (ofTC 𝒞.𝒥X.J).map γE ((ofTC 𝒞.𝒥X.J).map κ (a + s)) =
        (ofTC 𝒞.𝒥X.J).map κ (a + s) := by
      rw [← SAV.AbVar.map_comp, hγκ]
    rw [hΦc, map_sub, hfix, hγΘ]
    abel

set_option maxHeartbeats 400000 in
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety in
/-- **A deck transformation acts on the point `P` over a chart of the cover through `β`**
(layerfinite.tex l.101–110: the deck transformations act on the coordinates through their action
on `F_n`). Let `P_c` be a point of `F_b` over the chart `c` of the cover whose image over `Ω` is
`a(g)`, for a generic value `g` of a normalized Abel map of `C_b`. Let `γ` be a deck transformation
that moves the generic point of `C_{b,Ē}` by `τ_b(t)`. Then `γ` acts on `P_c` as `β(t)` (with `Ē`
acting through `κ`), up to a constant.

Proof. Write `g = m · AJ_η(q) + κ(t₀)` with this `κ` (`IsTowerAbelValue.exists_of_emb`). As `γ`
fixes `κ(Ē)`, it moves `AJ_q(η)` to `AJ_q(τ_b(t) η) = τ_b(t)_*(AJ_q(η)) + c`
(`exists_abelValue_aut`), and fixes `κ(t₀)`. So `γ g = τ_b(t)_* g + κ(c')`, and applying `a`,
`γ a(g) = β(t)(a(g)) + κ(a(c'))` (`hβ`, `pointHom_endPointVia`). Both sides come from points over
the chart; the points of `F_b` over the chart inject into those over `Ω`
(`map_levelCoordVal_injective`). -/
theorem map_levelDeckCoord_eq {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} {E : IntermediateField ℚ K} (D : MarkDescent φ f E) (p : ℕ)
    [Fact p.Prime] (𝒞 : CoverTower D.fE p) (b : ℕ) (Fb : AbelianVariety E)
    (a : (𝒞.𝒥 b).J ⟶ Fb) (g : (ofTC (𝒞.𝒥 b).J).Point (Ω F)) (hgv : D.IsTowerAbelValue 𝒞 b g)
    (κ : AlgebraicClosure E →ₐ[E] Ω F)
    (β : 𝒞.Deck b →* AbelianVariety.End (Fb.baseChange (AlgebraicClosure E)))
    (hβ : ∀ t, Hom.baseChange a (AlgebraicClosure E) ≫ End.toHom (β t) =
      End.toHom ((𝒞.𝒥 b).autAction (AlgebraicClosure E) (𝒞.c₀ b) (𝒞.τ b t)) ≫
        Hom.baseChange a (AlgebraicClosure E))
    {c : Bool} (Pc : (ofTC Fb).Point (LevelCoord K F E (coverSubgroup f p b) c))
    (hPc : (ofTC Fb).map (levelCoordVal _ c) Pc = AV.homPoint (ofTCHom a) _ g)
    (γ : levelDeck K F (coverSubgroup f p b)) (t : 𝒞.Deck b)
    (ht : baseChangePoint κ
        (specMap ((galAlgHomE (γ : Gal(Ω F / F))).comp (D.coverEmb p b)) ≫ 𝒞.ηC b) =
      baseChangePoint κ (specMap (D.coverEmb p b) ≫ 𝒞.ηC b) ≫ (𝒞.τ b t).hom.left) :
    ∃ d : (ofTC Fb).Point (AlgebraicClosure E),
      (ofTC Fb).map (levelDeckCoord γ c) Pc =
        AbelianVariety.endPointVia (β t) (levelConst κ _ c) Pc +
          (ofTC Fb).map (levelConst κ _ c) d := by
  set γE := galAlgHomE (E := E) (γ : Gal(Ω F / F)) with hγE
  have hγκ : γE.comp κ = κ := AlgHom.ext fun x ↦ γ.2.1 _ (kbarEmb κ x).2
  obtain ⟨m, -, q, t₀, rfl⟩ := hgv.exists_of_emb κ
  set ρ := (𝒞.𝒥 b).autAction (AlgebraicClosure E) (𝒞.c₀ b) (𝒞.τ b t) with hρ
  obtain ⟨c₁, hc₁⟩ := (𝒞.𝒥 b).exists_abelValue_aut ((𝒞.C b).rationalPointOfSpec q) (𝒞.τ b t) κ
    _ _ ht
  rw [(𝒞.𝒥 b).autAction_eq _ ((𝒞.C b).rationalPointOfSpec q) (𝒞.c₀ b)] at hc₁
  have hT : (ofTC (𝒞.𝒥 b).J).map γE (D.towerAbelValue 𝒞 b q κ) =
      AbelianVariety.endPointVia ρ κ (D.towerAbelValue 𝒞 b q κ) -
        (ofTC (𝒞.𝒥 b).J).map κ c₁ := by
    have h1 := map_abelValue (ofTC (𝒞.𝒥 b).J)
      ((𝒞.𝒥 b).abelJacobi (AlgebraicClosure E) ((𝒞.C b).rationalPointOfSpec q)) κ κ γE hγκ
      (specMap (D.coverEmb p b) ≫ 𝒞.ηC b)
    rw [← Category.assoc, ← specMap_comp, hc₁] at h1
    rw [towerAbelValue_eq_neg, map_neg, map_neg]
    erw [h1]
    abel
  have hC : (ofTC (𝒞.𝒥 b).J).map γE ((ofTC (𝒞.𝒥 b).J).map κ t₀) =
      AbelianVariety.endPointVia ρ κ ((ofTC (𝒞.𝒥 b).J).map κ t₀) +
        (ofTC (𝒞.𝒥 b).J).map κ (t₀ - AbelianVariety.endPointVia ρ (AlgHom.id E _) t₀) := by
    rw [← SAV.AbVar.map_comp, hγκ, map_sub, ← AbelianVariety.endPointVia_map ρ (AlgHom.id E _) κ,
      AlgHom.comp_id]
    abel
  set c₂ := -(m • c₁) + (t₀ - AbelianVariety.endPointVia ρ (AlgHom.id E _) t₀)
  have hJ : (ofTC (𝒞.𝒥 b).J).map γE (m • D.towerAbelValue 𝒞 b q κ + (ofTC (𝒞.𝒥 b).J).map κ t₀) =
      AbelianVariety.endPointVia ρ κ
        (m • D.towerAbelValue 𝒞 b q κ + (ofTC (𝒞.𝒥 b).J).map κ t₀) +
        (ofTC (𝒞.𝒥 b).J).map κ c₂ := by
    rw [map_add, map_zsmul, hT, hC, map_add (AbelianVariety.endPointVia ρ κ),
      map_zsmul (AbelianVariety.endPointVia ρ κ), map_add, map_neg, map_zsmul, smul_sub]
    abel
  have hhp {M : Type} [CommRing M] [Algebra E M] (x : (ofTC (𝒞.𝒥 b).J).Point M) :
      AV.homPoint (ofTCHom a) M x = SectionConjecture.AbelianVariety.pointHom a M x := rfl
  refine ⟨SectionConjecture.AbelianVariety.pointHom a _ c₂, map_levelCoordVal_injective _ _ c ?_⟩
  rw [map_add, ← SAV.AbVar.map_comp, levelCoordVal_comp_levelDeckCoord, SAV.AbVar.map_comp,
    hPc, ← SAV.AbVar.map_comp, levelCoordVal_comp_levelConst,
    ← AbelianVariety.endPointVia_map, levelCoordVal_comp_levelConst, hPc, hhp,
    ← SectionConjecture.AbelianVariety.pointHom_map, hJ, map_add,
    SectionConjecture.AbelianVariety.pointHom_map,
    AbelianVariety.pointHom_endPointVia a ρ (β t) (hβ t) κ]

set_option maxHeartbeats 400000 in
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety in
/-- **A deck family acts on the image of the cover space in `B` by an affine map, coordinatewise,
through the deck action on `F_b`** (layerfinite.tex l.101–110). Let `β` be an action of `T_b` on
`F_b` over `Ē` compatible with `a : J_b → F_b` and with the deck action on `J_b`
(`CoverTower.exists_factorAction`), and fix `κ`, `q` as in `Separates`. Then there are
embeddings `e σ : Ē → ℚ̄` over each `σ`, and an automorphism `ψ` of `T_b` that permutes
`levelSubgroups`, with the following property. Let `γ` be a family of deck transformations that
acts trivially on the cover in the coordinate `σ₁` and, in the coordinate `σ₀ ≠ σ₁`, translates
the `p^b`-th roots of `AJ_η(q)` by `t` (as in `Separates`). Then `γ` acts on the point
`levelPoint` of `B` over the cover ring as an affine map: on the coordinate `σ` it acts as
`β (u σ)`, with `Ē` acting through `e σ`, plus a constant `c`, where `u σ₀ = ψ (t mod p^b)` and
`u σ₁ = 1`.

Proof: `ψ` is the inversion `t ↦ -t`, which maps every subgroup to itself (so `hstab` is not
needed), and `e σ = j⁻¹ ∘ ι.aut ∘ κ` (`coordConstEmb`) for `ι = coordOf j σ`.
* The deck element: the coordinate `ι` of `γ` fixes the function field of `X`, so it moves the
  generic point of `C_{b,Ē}` (through `coverEmb` and `κ`) to a point over the same point of `X`
  (`comp_π_galAlgHomE_coverEmb`), hence by some `τ_b(u σ)`
  (`CoverTower.exists_τ_of_comp_π_eq`).
* It acts on `P (s ι)` through `β (u σ)`, up to a constant (`map_levelDeckCoord_eq`, from Abel
  values under automorphisms, `exists_abelValue_aut`). Through `levelCoordIncl` this is the
  coordinate `σ` of `levelPoint` (`twistMap_levelDeckAlgHom_comp`, `resPointEquiv_map`,
  `levelCoordIncl_comp_levelConst`).
* `γ ι` translates the `p^b`-th roots of `AJ_η(q)` by `-κ(u σ)` (`map_root_of_deck`). For `σ₀`
  this is `κ(t)` by assumption, so `u σ₀ = -t`. For `σ₁`, `γ ι` fixes `levelGeom`, over which
  the roots are defined (`levelGeom_roots`), so `u σ₁ = 0`.

The main difficulty is the deck element (`CoverTower.exists_τ_of_comp_π_eq`): the Galois group
of the cover acts on its geometric generic fibre through the deck group. -/
theorem exists_levelDeck_resPoint (hF : IsCurveFunctionField K F)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) (p : ℕ) [Fact p.Prime]
    (𝒞 : CoverTower D.fE p) {ℋ : Set (Submodule ℤ_[p] 𝒞.T)}
    (hstab : ∀ τ, ∀ H ∈ ℋ, H.map (Standard.integralTateRep (ofTC 𝒞.𝒥X.J) p τ) ∈ ℋ)
    (b : ℕ) (Fb : AbelianVariety E) (a : (𝒞.𝒥 b).J ⟶ Fb)
    (W : Weil.Restriction ℚ E (ofTC Fb)) (j : AlgebraicClosure ℚ →+* Kbar K F)
    (g : (ofTC (𝒞.𝒥 b).J).Point (Ω F)) (hgv : D.IsTowerAbelValue 𝒞 b g)
    (P : ∀ c : Bool, (ofTC Fb).Point (LevelCoord K F E (coverSubgroup f p b) c))
    (hP : ∀ c, (ofTC Fb).map (levelCoordVal _ c) (P c) = AV.homPoint (ofTCHom a) _ g)
    (s : Coord K F E → Bool)
    (κ : AlgebraicClosure E →ₐ[E] Ω F) (q : SAV.spec E (AlgebraicClosure E) ⟶ 𝒞.X.toOver)
    (β : 𝒞.Deck b →* AbelianVariety.End (Fb.baseChange (AlgebraicClosure E)))
    (hβ : ∀ t, Hom.baseChange a (AlgebraicClosure E) ≫ End.toHom (β t) =
      End.toHom ((𝒞.𝒥 b).autAction (AlgebraicClosure E) (𝒞.c₀ b) (𝒞.τ b t)) ≫
        Hom.baseChange a (AlgebraicClosure E)) :
    letI := levelAlgebra (E := E) j (coverSubgroup f p b) s
    haveI : IsScalarTower ℚ (AlgebraicClosure ℚ) (LevelChartRing K F E (coverSubgroup f p b) s) :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    ∃ (e : ∀ σ : E →ₐ[ℚ] AlgebraicClosure ℚ,
        AlgebraicClosure E →ₐ[E] Twist σ (AlgebraicClosure ℚ)) (ψ : 𝒞.Deck b ≃* 𝒞.Deck b),
      (∀ S, S ∈ 𝒞.levelSubgroups ℋ b ↔
        S.map (ψ : 𝒞.Deck b →* 𝒞.Deck b) ∈ 𝒞.levelSubgroups ℋ b) ∧
      ∀ σ₀ σ₁ : E →ₐ[ℚ] AlgebraicClosure ℚ, σ₀ ≠ σ₁ → ∀ (t : 𝒞.T)
        (γ : Coord K F E → levelDeck K F (coverSubgroup f p b)),
        (∀ w ∈ levelGeom K F (coverSubgroup f p b), (γ (coordOf j σ₁) : Gal(Ω F / F)) w = w) →
        (∀ Φ : (ofTC 𝒞.𝒥X.J).Point (Ω F), p ^ b • Φ = D.abelXValue 𝒞 q κ →
          (ofTC 𝒞.𝒥X.J).map (galAlgHomE (γ (coordOf j σ₀) : Gal(Ω F / F))) Φ =
            Φ + (ofTC 𝒞.𝒥X.J).map κ (TauCeti.TateModule.proj b t).1) →
        ∃ (u : (E →ₐ[ℚ] AlgebraicClosure ℚ) → 𝒞.Deck b)
          (c : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ)),
          u σ₀ = ψ (Multiplicative.ofAdd (TauCeti.TateModule.proj b t)) ∧ u σ₁ = 1 ∧
          ∀ σ, resPointEquiv W (LevelChartRing K F E (coverSubgroup f p b) s)
              ((W.abVar.baseChange (AlgebraicClosure ℚ)).map (levelDeckAlgHom j s γ)
                (levelPoint j _ s W P)) σ =
            AbelianVariety.endPointVia (β (u σ))
                ((AV.twistMap σ (Algebra.ofId (AlgebraicClosure ℚ) _)).comp (e σ))
                (resPointEquiv W _ (levelPoint j _ s W P) σ) +
              (ofTC Fb).map (AV.twistMap σ (Algebra.ofId (AlgebraicClosure ℚ) _))
                (resCoord W σ c) := by
  classical
  -- `ψ` will be the inversion, which maps every subgroup to itself, so `hstab` is not needed.
  have hab (g h : GK E D.FE) (n : ℕ) :
      D.fE (g * h) * (D.fE g * D.fE h)⁻¹ ∈ abelianLevel E D.FE p n :=
    closure_commutator_le_abelianLevel p n (D.ab_fE g h)
  refine ⟨coordConstEmb j κ, MulEquiv.inv (𝒞.Deck b), fun S ↦ ?_, ?_⟩
  · have hS : S.map ((MulEquiv.inv (𝒞.Deck b) : 𝒞.Deck b ≃* 𝒞.Deck b) :
        𝒞.Deck b →* 𝒞.Deck b) = S := by
      ext x
      simp only [Subgroup.mem_map]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ S.inv_mem hy, fun hx ↦ ⟨x⁻¹, S.inv_mem hx, inv_inv x⟩⟩
    rw [hS]
  intro σ₀ σ₁ _ t γ hγ₁ hγ₀
  choose u hu using fun σ : E →ₐ[ℚ] AlgebraicClosure ℚ ↦
    𝒞.exists_τ_of_comp_π_eq D.curve D.continuous_fE D.res_fE hab b κ _ _
      (D.comp_π_galAlgHomE_coverEmb 𝒞 b (γ (coordOf j σ)))
  choose d hd using fun σ : E →ₐ[ℚ] AlgebraicClosure ℚ ↦
    map_levelDeckCoord_eq D p 𝒞 b Fb a g hgv κ β hβ (P (s (coordOf j σ))) (hP _)
      (γ (coordOf j σ)) (u σ) (hu σ)
  obtain ⟨Φ, hΦ⟩ := SAV.PowAPI.surj (ofTC 𝒞.𝒥X.J) (Ω F)
    (pow_pos (Fact.out : p.Prime).pos b) (D.abelXValue 𝒞 q κ)
  refine ⟨u, (resPointEquiv W (AlgebraicClosure ℚ)).symm
    fun σ ↦ (ofTC Fb).map (coordConstEmb j κ σ) (d σ), ?_, ?_, fun σ ↦ ?_⟩
  · have h1 := map_root_of_deck D 𝒞 b q κ (γ (coordOf j σ₀)) (u σ₀) (hu σ₀) Φ hΦ
    rw [hγ₀ Φ hΦ] at h1
    have h2 : (ofTC 𝒞.𝒥X.J).map κ (Multiplicative.toAdd (u σ₀)).1 =
        (ofTC 𝒞.𝒥X.J).map κ (-(TauCeti.TateModule.proj b t).1) := by
      rw [map_neg, add_left_cancel (h1.trans (sub_eq_add_neg _ _)), neg_neg]
    have h3 := Standard.TorsionField.map_injective (ofTC 𝒞.𝒥X.J) κ h2
    rw [MulEquiv.inv_apply]
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    simpa using h3
  · obtain ⟨⟨Φ₀, hΦ₀⟩, -⟩ := D.levelGeom_roots hF 𝒞 b q κ Φ hΦ
    have hfix : (ofTC 𝒞.𝒥X.J).map (galAlgHomE (γ (coordOf j σ₁) : Gal(Ω F / F))) Φ = Φ := by
      have hc : (galAlgHomE (E := E) (γ (coordOf j σ₁) : Gal(Ω F / F))).comp
          (IsScalarTower.toAlgHom E (levelGeom K F (coverSubgroup f p b)) (Ω F)) =
          IsScalarTower.toAlgHom E (levelGeom K F (coverSubgroup f p b)) (Ω F) :=
        AlgHom.ext fun x ↦ hγ₁ _ x.2
      rw [← hΦ₀, ← SAV.AbVar.map_comp, hc]
    have h1 := map_root_of_deck D 𝒞 b q κ (γ (coordOf j σ₁)) (u σ₁) (hu σ₁) Φ hΦ
    rw [hfix] at h1
    have h2 : (ofTC 𝒞.𝒥X.J).map κ (Multiplicative.toAdd (u σ₁)).1 =
        (ofTC 𝒞.𝒥X.J).map κ 0 := by
      rw [map_zero]
      exact sub_eq_self.mp h1.symm
    have h3 := Standard.TorsionField.map_injective (ofTC 𝒞.𝒥X.J) κ h2
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    simpa using h3
  · let := levelAlgebra (E := E) j (coverSubgroup f p b) s
    have : IsScalarTower ℚ (AlgebraicClosure ℚ)
        (LevelChartRing K F E (coverSubgroup f p b) s) :=
      IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    rw [resPointEquiv_map, resPointEquiv_levelPoint, ← SAV.AbVar.map_comp,
      twistMap_levelDeckAlgHom_comp, SAV.AbVar.map_comp, hd, map_add,
      ← AbelianVariety.endPointVia_map, ← SAV.AbVar.map_comp, levelCoordIncl_comp_levelConst,
      resCoord_apply, AddEquiv.apply_symm_apply, SAV.AbVar.map_comp]

set_option maxHeartbeats 400000 in
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety in
/-- **Deck transformations fixing a point of the cover space act on `B` coordinatewise, through
the deck action on `F_b`** (Proposition 7.2, layerfinite.tex l.101–110: the deck transformations
act on the coordinates through their action on `F_n`). Let `Z` be the closure of the image in
`B = (Res_{E/ℚ} F_b)_{ℚ̄} = ∏_σ F_b^σ` of a point `y` of the cover space, and fix `κ`, `q` as in
`Separates`. There are actions `R σ` of the deck group `T_b` on the coordinates `F_b^σ(ℚ̄)`,
killed by the elements of `ℤ[T_b]` that kill `retainedNum`, with the following property. Let `γ`
be a family of deck transformations fixing `y` that acts trivially on the cover in the
coordinate `σ₁` and, in the coordinate `σ₀ ≠ σ₁`, translates the `p^b`-th roots of
`AJ_η(q)` by `t` (as in `Separates`). Then some endomorphism `ε` of `B`, given by a morphism,
maps the differences of `Z(ℚ̄)` to differences, acts on the coordinate `σ₀` as `R σ₀ (t mod p^b)`
and trivially on the coordinate `σ₁`, and maps the kernel of each coordinate into itself.

Proof: from four pieces.
* `F_b` inherits the deck action: an action `β` of `T_b` on `F_b` over `Ē` with
  `β(t) ∘ a = a ∘ ρ(t)`, killed by what kills `retainedNum` (`CoverTower.exists_factorAction`).
* `γ` acts on the point `levelPoint` of `B` over the cover ring as an affine map, coordinate by
  coordinate through `β`, transported along embeddings `e σ : Ē → ℚ̄` over `σ`, and through an
  automorphism `ψ` of `T_b` that permutes `levelSubgroups` (`exists_levelDeck_resPoint`, the
  main difficulty). Take `R σ = β ∘ ψ`, transported along `e σ` (`endPointViaHom`); it is killed
  by what kills `retainedNum` as `ψ` fixes `retainedNum` (`GroupRing.mapAut_retainedNum`).
* The coordinatewise linear parts glue to a morphism `α` of `B` (`exists_resEndo`); let `ε` be
  its action on `B(ℚ̄)`.
* As `γ` fixes `y`, the affine map `α + c` fixes the image of `y`, so `ε` keeps the differences
  of `Z(ℚ̄)` (`AV.map_mem_diffSubgroup_of_affine`). -/
theorem exists_coordEndo_of_levelDeck (hF : IsCurveFunctionField K F)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) (p : ℕ) [Fact p.Prime]
    (𝒞 : CoverTower D.fE p) {ℋ : Set (Submodule ℤ_[p] 𝒞.T)}
    (hstab : ∀ τ, ∀ H ∈ ℋ, H.map (Standard.integralTateRep (ofTC 𝒞.𝒥X.J) p τ) ∈ ℋ)
    (b : ℕ) (Fb : AbelianVariety E) (a : (𝒞.𝒥 b).J ⟶ Fb) (i : Fb ⟶ (𝒞.𝒥 b).J)
    (ha : AlgebraicGeometry.Surjective (Hom.toOverHom a).left)
    (hi : IsClosedImmersion (Hom.toOverHom i).left)
    (hai : Hom.baseChange (a ≫ i) (AlgebraicClosure E) = End.toHom (𝒞.retainedEnd ℋ b))
    (W : Weil.Restriction ℚ E (ofTC Fb)) (j : AlgebraicClosure ℚ →+* Kbar K F)
    (g : (ofTC (𝒞.𝒥 b).J).Point (Ω F)) (hgv : D.IsTowerAbelValue 𝒞 b g)
    (P : ∀ c : Bool, (ofTC Fb).Point (LevelCoord K F E (coverSubgroup f p b) c))
    (hP : ∀ c, (ofTC Fb).map (levelCoordVal _ c) (P c) = AV.homPoint (ofTCHom a) _ g)
    (s : Coord K F E → Bool) (y : LevelSpace K F E (coverSubgroup f p b) s)
    (κ : AlgebraicClosure E →ₐ[E] Ω F) (q : SAV.spec E (AlgebraicClosure E) ⟶ 𝒞.X.toOver) :
    haveI := 𝒞.finite_deck b
    letI := Fintype.ofFinite (𝒞.Deck b)
    ∃ R : ∀ σ : E →ₐ[ℚ] AlgebraicClosure ℚ,
        𝒞.Deck b →* AddMonoid.End ((ofTC Fb).Point (Twist σ (AlgebraicClosure ℚ))),
      (∀ σ (r : MonoidAlgebra ℤ (𝒞.Deck b)),
        r * GroupRing.retainedNum p b (𝒞.levelSubgroups ℋ b) = 0 →
          MonoidAlgebra.lift ℤ _ (𝒞.Deck b) (R σ) r = 0) ∧
      ∀ σ₀ σ₁ : E →ₐ[ℚ] AlgebraicClosure ℚ, σ₀ ≠ σ₁ → ∀ (t : 𝒞.T)
        (γ : Coord K F E → levelDeck K F (coverSubgroup f p b)),
        PrimeSpectrum.comap (levelDeckMap s γ) y = y →
        (∀ w ∈ levelGeom K F (coverSubgroup f p b), (γ (coordOf j σ₁) : Gal(Ω F / F)) w = w) →
        (∀ Φ : (ofTC 𝒞.𝒥X.J).Point (Ω F), p ^ b • Φ = D.abelXValue 𝒞 q κ →
          (ofTC 𝒞.𝒥X.J).map (galAlgHomE (γ (coordOf j σ₀) : Gal(Ω F / F))) Φ =
            Φ + (ofTC 𝒞.𝒥X.J).map κ (TauCeti.TateModule.proj b t).1) →
        ∃ ε : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ) →+
            (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ),
          AV.Represented ε ∧
          (∀ d ∈ diffSubgroup (closure {levelMap j _ s W P y}),
            ε d ∈ diffSubgroup (closure {levelMap j _ s W P y})) ∧
          (∀ z, resCoord W σ₀ (ε z) =
            R σ₀ (Multiplicative.ofAdd (TauCeti.TateModule.proj b t)) (resCoord W σ₀ z)) ∧
          (∀ z, resCoord W σ₁ (ε z) = resCoord W σ₁ z) ∧
          ∀ τ z, resCoord W τ z = 0 → resCoord W τ (ε z) = 0 := by
  classical
  have := 𝒞.finite_deck b
  let := Fintype.ofFinite (𝒞.Deck b)
  obtain ⟨β, hβa, hβr⟩ := 𝒞.exists_factorAction ℋ b Fb a i ha hi hai
  obtain ⟨e, ψ, hψ, hact⟩ :=
    D.exists_levelDeck_resPoint hF p 𝒞 hstab b Fb a W j g hgv P hP s κ q β hβa
  have hone (σ : E →ₐ[ℚ] AlgebraicClosure ℚ) (w : (ofTC Fb).Point (Twist σ (AlgebraicClosure ℚ))) :
      AbelianVariety.endPointVia (1 : AbelianVariety.End _) (e σ) w = w := by
    rw [← AbelianVariety.endPointViaHom_apply, map_one]
    rfl
  refine ⟨fun σ ↦ (AbelianVariety.endPointViaHom (e σ)).toMonoidHom.comp
    (β.comp ψ.toMonoidHom), fun σ r hr ↦ ?_, fun σ₀ σ₁ hne t γ hγy hγσ₁ hγσ₀ ↦ ?_⟩
  · -- The action on a coordinate is killed by what kills `retainedNum`.
    have key (r : MonoidAlgebra ℤ (𝒞.Deck b)) :
        MonoidAlgebra.lift ℤ _ (𝒞.Deck b) ((AbelianVariety.endPointViaHom (e σ)).toMonoidHom.comp
          (β.comp ψ.toMonoidHom)) r =
        AbelianVariety.endPointViaHom (e σ)
          (MonoidAlgebra.lift ℤ _ (𝒞.Deck b) β (GroupRing.mapAut ψ r)) := by
      induction r using MonoidAlgebra.induction_on with
      | of m =>
        simp [GroupRing.mapAut, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single]
      | add x y hx hy => simp only [map_add, hx, hy]
      | smul n x hx => simp only [map_zsmul, hx]
    rw [key, hβr _ ?_, map_zero]
    rw [← GroupRing.mapAut_retainedNum ψ hψ, ← map_mul, hr, map_zero]
  · obtain ⟨u, c, hu₀, hu₁, hcoord⟩ := hact σ₀ σ₁ hne t γ hγσ₁ hγσ₀
    obtain ⟨α, hα⟩ := exists_resEndo W e (fun σ ↦ β (u σ))
    have hα₀ (z : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ)) (σ) :
        resPointEquiv W (AlgebraicClosure ℚ) (Additive.ofMul (Additive.toMul z ≫ α)) σ =
          AbelianVariety.endPointVia (β (u σ)) (e σ) (resCoord W σ z) := by
      have htw : (AV.twistMap σ (Algebra.ofId (AlgebraicClosure ℚ) (AlgebraicClosure ℚ))).comp
          (e σ) = e σ := AlgHom.ext fun _ ↦ rfl
      rw [hα, htw, resCoord_apply]
    let ε : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ) →+
        (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ) :=
      (resPointEquiv W (AlgebraicClosure ℚ)).symm.toAddMonoidHom.comp
        (AddMonoidHom.pi fun σ ↦ (AbelianVariety.endPointVia (β (u σ)) (e σ)).comp (resCoord W σ))
    have hε (z) (σ) : resCoord W σ (ε z) =
        AbelianVariety.endPointVia (β (u σ)) (e σ) (resCoord W σ z) := by
      simp only [ε, resCoord, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.apply_symm_apply, Pi.evalAddMonoidHom_apply, AddMonoidHom.pi_apply]
    have hεα (z) : Additive.toMul (ε z) = Additive.toMul z ≫ α := by
      have : ε z = Additive.ofMul (Additive.toMul z ≫ α) := by
        apply (resPointEquiv W (AlgebraicClosure ℚ)).injective
        funext σ
        rw [hα₀]
        exact hε z σ
      rw [this]
      rfl
    refine ⟨ε, ⟨α, hεα⟩, ?_, fun z ↦ ?_, fun z ↦ ?_, fun τ z hz ↦ ?_⟩
    · let := levelAlgebra (E := E) j (coverSubgroup f p b) s
      have : IsScalarTower ℚ (AlgebraicClosure ℚ)
          (LevelChartRing K F E (coverSubgroup f p b) s) :=
        IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
      have h := toMul_sub_eq_of_resPointEquiv W
        ((W.abVar.baseChange (AlgebraicClosure ℚ)).map (levelDeckAlgHom j s γ)
          (levelPoint j _ s W P)) (levelPoint j _ s W P) c α fun σ ↦ by
        rw [hcoord σ, hα]
      have hy' : PrimeSpectrum.comap ((levelDeckAlgHom j s γ :
          LevelChartRing K F E (coverSubgroup f p b) s →ₐ[AlgebraicClosure ℚ] _) :
            LevelChartRing K F E (coverSubgroup f p b) s →+* _) y = y := hγy
      exact AV.map_mem_diffSubgroup_of_affine (levelPoint j _ s W P) (levelDeckAlgHom j s γ) y
        hy' α ε hεα c h
    · rw [hε, hu₀]
      rfl
    · rw [hε, hu₁, map_one, hone]
    · rw [hε, hz, map_zero]

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety in
/-- **An endomorphism of `B` that keeps one coordinate of the image of the cover space**
(Proposition 7.2, layerfinite.tex l.101–110: "the different coordinates have disjoint character
support on `H_n`"). Let `Z` be the closure of the image in `B = (Res_{E/ℚ} F_b)_{ℚ̄} = ∏_σ F_b^σ`
of a point `y` of the cover space over `x`, and suppose the monodromy over `x` separates the
coordinates through `ℋ` (`Separates`). For each coordinate `σ` some endomorphism `ε` of `B`,
given by a morphism, maps the subgroup generated by the differences of `Z(ℚ̄)` into itself, acts on
the coordinate `σ` as a nonzero integer `N`, and kills the other coordinates.

Proof: take `κ`, `q` from `Separates`, and let `R σ` be the actions of `T_b` on the coordinates
given by `exists_coordEndo_of_levelDeck` (the main difficulty).
* For a coordinate `τ ≠ σ`, `Separates` for `coordOf j τ ≠ coordOf j σ` gives `H_τ ∈ ℋ`. For
  each `u` in the image `S_τ` of `H_τ` in `T_b` it gives a family of deck transformations fixing
  `y`, trivial in the coordinate `σ` and acting as `u` in the coordinate `τ`; let `ε_u` be its
  endomorphism of `B`. Then `ε_τ = Σ_{u ∈ S_τ} ε_u` acts on the coordinate `σ` as `|S_τ|` and on
  the coordinate `τ` through the image under `R τ` of the norm element of `S_τ`. As `S_τ` is a
  member of `levelSubgroups`, that norm element kills `retainedNum`
  (`GroupRing.subgroupSum_mul_retainedNum`: every retained character is nontrivial on `S_τ`), so
  `ε_τ` kills the coordinate `τ`.
* Each `ε_τ` maps the kernel of every coordinate into itself, so `ε = ∏_{τ ≠ σ} ε_τ` kills every
  coordinate `τ ≠ σ` and acts on the coordinate `σ` as `N = ∏_{τ ≠ σ} |S_τ|`. -/
theorem exists_coordProjector_of_separates (hF : IsCurveFunctionField K F)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) (p : ℕ) [Fact p.Prime]
    (𝒞 : CoverTower D.fE p) (x : TowerSpace K F E) (hx : NondegenerateAt x)
    {ℋ : Set (Submodule ℤ_[p] 𝒞.T)}
    (hstab : ∀ τ, ∀ H ∈ ℋ, H.map (Standard.integralTateRep (ofTC 𝒞.𝒥X.J) p τ) ∈ ℋ)
    (hsep : D.Separates 𝒞 x ℋ) (b : ℕ) (Fb : AbelianVariety E)
    (a : (𝒞.𝒥 b).J ⟶ Fb) (i : Fb ⟶ (𝒞.𝒥 b).J)
    (ha : AlgebraicGeometry.Surjective (Hom.toOverHom a).left)
    (hi : IsClosedImmersion (Hom.toOverHom i).left)
    (hai : Hom.baseChange (a ≫ i) (AlgebraicClosure E) = End.toHom (𝒞.retainedEnd ℋ b))
    (W : Weil.Restriction ℚ E (ofTC Fb)) (j : AlgebraicClosure ℚ →+* Kbar K F)
    (g : (ofTC (𝒞.𝒥 b).J).Point (Ω F)) (hgv : D.IsTowerAbelValue 𝒞 b g)
    (P : ∀ c : Bool, (ofTC Fb).Point (LevelCoord K F E (coverSubgroup f p b) c))
    (hP : ∀ c, (ofTC Fb).map (levelCoordVal _ c) (P c) = AV.homPoint (ofTCHom a) _ g)
    (s : Coord K F E → Bool) (y : LevelSpace K F E (coverSubgroup f p b) s)
    (hy : levelProj _ s y = x) (σ : E →ₐ[ℚ] AlgebraicClosure ℚ) :
    ∃ (ε : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ) →+
        (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ)) (N : ℕ), N ≠ 0 ∧
      (∃ α : (W.abVar.baseChange (AlgebraicClosure ℚ)).sch ⟶
          (W.abVar.baseChange (AlgebraicClosure ℚ)).sch, ∀ z, α.left (image z) = image (ε z)) ∧
      (∀ d ∈ diffSubgroup (closure {levelMap j _ s W P y}),
        ε d ∈ diffSubgroup (closure {levelMap j _ s W P y})) ∧
      (∀ z, resCoord W σ (ε z) = N • resCoord W σ z) ∧
      ∀ τ, τ ≠ σ → ∀ z, resCoord W τ (ε z) = 0 := by
  classical
  obtain ⟨κ, q, hsep⟩ := hsep
  have := 𝒞.finite_deck b
  let := Fintype.ofFinite (𝒞.Deck b)
  obtain ⟨R, hR, hε⟩ := D.exists_coordEndo_of_levelDeck hF p 𝒞 hstab b Fb a i ha hi hai W j g
    hgv P hP s y κ q
  -- One coordinate `τ ≠ σ`: the sum of the endomorphisms of the families given by `Separates`.
  have hτ (τ : E →ₐ[ℚ] AlgebraicClosure ℚ) (hτσ : τ ≠ σ) :
      ∃ (ε : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ) →+
          (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ)) (N : ℕ),
        N ≠ 0 ∧ AV.Represented ε ∧
        (∀ d ∈ diffSubgroup (closure {levelMap j _ s W P y}),
          ε d ∈ diffSubgroup (closure {levelMap j _ s W P y})) ∧
        (∀ z, resCoord W σ (ε z) = N • resCoord W σ z) ∧ (∀ z, resCoord W τ (ε z) = 0) ∧
        ∀ ρ z, resCoord W ρ z = 0 → resCoord W ρ (ε z) = 0 := by
    have hne : coordOf j τ ≠ coordOf j σ := fun h ↦
      hτσ (AlgHom.ext fun w ↦ j.injective (congrArg (· w) h))
    obtain ⟨H, hH, hsepH⟩ := hsep _ _ hne
    set S : Subgroup (𝒞.Deck b) :=
      AddSubgroup.toSubgroup (H.toAddSubgroup.map (TauCeti.TateModule.proj b)) with hSdef
    have hS : S ∈ 𝒞.levelSubgroups ℋ b := ⟨H, Set.mem_insert_of_mem _ hH, rfl⟩
    have hu (u : 𝒞.Deck b) (hu : u ∈ S) :
        ∃ ε : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ) →+
            (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ),
          AV.Represented ε ∧
          (∀ d ∈ diffSubgroup (closure {levelMap j _ s W P y}),
            ε d ∈ diffSubgroup (closure {levelMap j _ s W P y})) ∧
          (∀ z, resCoord W τ (ε z) = R τ u (resCoord W τ z)) ∧
          (∀ z, resCoord W σ (ε z) = resCoord W σ z) ∧
          ∀ ρ z, resCoord W ρ z = 0 → resCoord W ρ (ε z) = 0 := by
      obtain ⟨t, ht, htu⟩ := hu
      obtain ⟨γ, hγy, hγσ, hγτ⟩ := hsepH b s y hy t ht
      obtain ⟨ε, h1, h2, h3, h4, h5⟩ := hε τ σ hτσ t γ hγy hγσ hγτ
      refine ⟨ε, h1, h2, fun z ↦ ?_, h4, h5⟩
      rw [h3, htu]
      rfl
    choose! εu hεu using hu
    have hmem {u} (hu : u ∈ Finset.univ.filter (· ∈ S)) : u ∈ S := (Finset.mem_filter.mp hu).2
    refine ⟨∑ u ∈ Finset.univ.filter (· ∈ S), εu u, (Finset.univ.filter (· ∈ S)).card,
      Finset.card_ne_zero.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.one_mem⟩⟩,
      AV.Represented.sum _ fun u hu ↦ (hεu u (hmem hu)).1, fun d hd ↦ ?_, fun z ↦ ?_,
      fun z ↦ ?_, fun ρ z hz ↦ ?_⟩
    · rw [AddMonoidHom.finsetSum_apply]
      exact AddSubgroup.sum_mem _ fun u hu ↦ (hεu u (hmem hu)).2.1 d hd
    · rw [AddMonoidHom.finsetSum_apply, map_sum,
        Finset.sum_congr rfl fun u hu ↦ (hεu u (hmem hu)).2.2.2.1 z, Finset.sum_const]
    · rw [AddMonoidHom.finsetSum_apply, map_sum,
        Finset.sum_congr rfl fun u hu ↦ (hεu u (hmem hu)).2.2.1 z]
      have h0 := hR τ _ (GroupRing.subgroupSum_mul_retainedNum (Fact.out : p.Prime) hS le_rfl)
      rw [GroupRing.subgroupSum, map_sum] at h0
      simp only [MonoidAlgebra.lift_single, one_smul] at h0
      exact (AddMonoidHom.finsetSum_apply (fun u ↦ (R τ u : _ →+ _)) _ _).symm.trans
        (congrArg (fun e : AddMonoid.End _ ↦ e (resCoord W τ z)) h0)
    · rw [AddMonoidHom.finsetSum_apply, map_sum]
      exact Finset.sum_eq_zero fun u hu ↦ (hεu u (hmem hu)).2.2.2.2 ρ z hz
  -- All coordinates `τ ≠ σ`: the composite of the endomorphisms of the coordinates.
  have hT (T : Finset (E →ₐ[ℚ] AlgebraicClosure ℚ)) (hσT : σ ∉ T) :
      ∃ (ε : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ) →+
          (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (AlgebraicClosure ℚ)) (N : ℕ),
        N ≠ 0 ∧ AV.Represented ε ∧
        (∀ d ∈ diffSubgroup (closure {levelMap j _ s W P y}),
          ε d ∈ diffSubgroup (closure {levelMap j _ s W P y})) ∧
        (∀ z, resCoord W σ (ε z) = N • resCoord W σ z) ∧ (∀ τ ∈ T, ∀ z, resCoord W τ (ε z) = 0) ∧
        ∀ ρ z, resCoord W ρ z = 0 → resCoord W ρ (ε z) = 0 := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨AddMonoidHom.id _, 1, one_ne_zero, AV.Represented.id, fun d hd ↦ hd,
        fun z ↦ (one_smul _ _).symm, by simp, fun _ _ h ↦ h⟩
    | @insert τ T hτT ih =>
      obtain ⟨ε, N, hN, h1, h2, h3, h4, h5⟩ := ih fun h ↦ hσT (Finset.mem_insert_of_mem h)
      obtain ⟨ε', N', hN', h1', h2', h3', h4', h5'⟩ :=
        hτ τ fun h ↦ hσT (h ▸ Finset.mem_insert_self _ _)
      refine ⟨ε'.comp ε, N' * N, mul_ne_zero hN' hN, h1'.comp h1, fun d hd ↦ h2' _ (h2 d hd),
        fun z ↦ ?_, fun τ' hτ' z ↦ ?_, fun ρ z hz ↦ h5' ρ _ (h5 ρ z hz)⟩
      · rw [AddMonoidHom.comp_apply, h3', h3, smul_smul]
      · rcases Finset.mem_insert.mp hτ' with rfl | hτ'
        · exact h4' _
        · exact h5' τ' _ (h4 τ' hτ' z)
  obtain ⟨ε, N, hN, ⟨α, hα⟩, h2, h3, h4, -⟩ := hT (Finset.univ.erase σ) (Finset.notMem_erase σ _)
  refine ⟨ε, N, hN, ⟨α, fun z ↦ ?_⟩, h2, h3, fun τ hτ z ↦
    h4 τ (Finset.mem_erase.mpr ⟨hτ, Finset.mem_univ _⟩) z⟩
  change _ = (Additive.toMul (ε z)).left _
  rw [hα]
  rfl

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety in
/-- **Proposition 7.2: the images of the cover space generate by differences** (`prop:generate`,
layerfinite.tex l.67–112). Suppose the monodromy over the nondegenerate locus `x` separates the
coordinates through `ℋ` (`Separates`). Let `F_b` be a factor of the retained endomorphism `E_b`
of `J_b`, and `f_b` a generic value of a normalized Abel map of `C_b` with denominators cleared
(`IsTowerAbelValue`) followed by `a`, extended over the charts of the cover (`hP`). Then the image
of each point `y` of the cover space over `x` under the product of the conjugates of `f_b`
generates `B = (Res_{E/ℚ} F_b)_{ℚ̄}` by differences.

Proof: the argument of the draft, with points in place of invariant differentials. Let `Z` be the
closure of the image of `y`, `D₀` the subgroup of `B(ℚ̄)` generated by the differences of
`Z(ℚ̄)`, and `C₀` the identity component of its closure (`AV.closureSubvariety`). If `C` contains
`Z(ℚ̄) − u` it contains `D₀`, hence `C₀`, and `C₀` contains `Z(ℚ̄) − x₀` for a point `x₀` of `Z`
(`AV.sub_mem_closureSubvariety`, as `Z` is connected). Each coordinate maps `C₀(ℚ̄)` onto
`F_b(ℚ̄)` (`exists_resCoord_eq_of_levelMap`), and for each coordinate `C₀` is stable under an
endomorphism of `B` which is a nonzero integer on that coordinate and `0` on the others
(`exists_coordProjector_of_separates`, the main difficulty), as `D₀` is. Since `F_b(ℚ̄)` is
divisible, such a subgroup is all of `B(ℚ̄)` (`AV.Subvariety.carrier_eq_univ_of_proj`), so
`C = B`. -/
theorem differencesGenerate_of_separates (ci : ClassicalInputs) (hF : IsCurveFunctionField K F)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) (p : ℕ) [Fact p.Prime]
    (𝒞 : CoverTower D.fE p) (x : TowerSpace K F E) (hx : NondegenerateAt x)
    {ℋ : Set (Submodule ℤ_[p] 𝒞.T)}
    (hstab : ∀ τ, ∀ H ∈ ℋ, H.map (Standard.integralTateRep (ofTC 𝒞.𝒥X.J) p τ) ∈ ℋ)
    (hsep : D.Separates 𝒞 x ℋ) (b : ℕ) (Fb : AbelianVariety E)
    (a : (𝒞.𝒥 b).J ⟶ Fb) (i : Fb ⟶ (𝒞.𝒥 b).J)
    (ha : AlgebraicGeometry.Surjective (Hom.toOverHom a).left)
    (hi : IsClosedImmersion (Hom.toOverHom i).left)
    (hai : Hom.baseChange (a ≫ i) (AlgebraicClosure E) = End.toHom (𝒞.retainedEnd ℋ b))
    (W : Weil.Restriction ℚ E (ofTC Fb)) (j : AlgebraicClosure ℚ →+* Kbar K F)
    (g : (ofTC (𝒞.𝒥 b).J).Point (Ω F)) (hgv : D.IsTowerAbelValue 𝒞 b g)
    (P : ∀ c : Bool, (ofTC Fb).Point (LevelCoord K F E (coverSubgroup f p b) c))
    (hP : ∀ c, (ofTC Fb).map (levelCoordVal _ c) (P c) = AV.homPoint (ofTCHom a) _ g)
    (s : Coord K F E → Bool) (y : LevelSpace K F E (coverSubgroup f p b) s)
    (hy : levelProj _ s y = x) :
    DifferencesGenerate (W.abVar.baseChange (AlgebraicClosure ℚ))
      (closure {levelMap j _ s W P y}) := by
  intro C u hC
  have hZc : IsClosed (closure {levelMap j _ s W P y}) := isClosed_closure
  obtain ⟨x₀, hx₀⟩ := AV.exists_point_of_nonempty
    (G := W.abVar.baseChange (AlgebraicClosure ℚ)) (U := closure {levelMap j _ s W P y})
    ⟨_, subset_closure (Set.mem_singleton _)⟩ hZc.isLocallyClosed
  set D₀ := AV.diffSubgroup (closure {levelMap j _ s W P y})
  have hC₀ (z) (hz : image z ∈ closure {levelMap j _ s W P y}) :
      z - x₀ ∈ (AV.closureSubvariety D₀).points :=
    AV.sub_mem_closureSubvariety hZc isPreconnected_singleton.closure hx₀
      (fun _ hz ↦ AV.sub_mem_diffSubgroup hz hx₀) hz
  have hsub : (AV.closureSubvariety D₀).carrier ⊆ C.carrier :=
    AV.closureSubvariety_subset C.closed fun d hd ↦ AV.diffSubgroup_le hC hd
  choose ε N hN hα hεD hεi hεj using fun σ ↦ D.exists_coordProjector_of_separates hF p 𝒞 x hx
    hstab hsep b Fb a i ha hi hai W j g hgv P hP s y hy σ
  have huniv := AV.Subvariety.carrier_eq_univ_of_proj (fun σ ↦ resCoord W σ)
    (fun _ ↦ eq_zero_of_resCoord_eq_zero W) (fun σ n hn m ↦ by
      have : IsAlgClosed (Twist σ (AlgebraicClosure ℚ)) :=
        inferInstanceAs (IsAlgClosed (AlgebraicClosure ℚ))
      exact PowAPI.surj (ofTC Fb) (Twist σ (AlgebraicClosure ℚ)) (Nat.pos_of_ne_zero hn) m)
    (AV.closureSubvariety D₀) (fun σ w ↦ D.exists_resCoord_eq_of_levelMap hF p 𝒞 x hx b Fb a ha
      W j g hgv P hP s y hy _ x₀ hC₀ σ w) ε N hN
    (fun σ c hc ↦ by
      obtain ⟨α, hα⟩ := hα σ
      exact AV.closureSubvariety_stable (ε σ) α hα (hεD σ) hc) hεi hεj
  exact (C.dim_eq_of_carrier_eq_univ (Set.eq_univ_of_univ_subset (huniv ▸ hsub))).ge

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety in
/-- **Lemma 7.1, (eq:lonesep) and Proposition 7.2** (`lem:separate`, `prop:generate`,
layerfinite.tex l.10–112). Let `x` be a nondegenerate locus: all coordinates are dominant and no
two are related by the graph of an isomorphism. There is a finite set `ℋ` of nonzero closed
`G_E`-stable submodules of `T` such that, for every level `b` and every factor `F_b` of the
retained endomorphism `E_b` of `J_b`, the image of each point `y` of the cover space over `x`
under the product of the conjugates of `f_b` generates `B = (Res_{E/ℚ} F_b)_{ℚ̄}` by differences.

Proof: `exists_separates` gives `ℋ` such that the monodromy over `x` separates the coordinates
(Lemma 7.1, the monodromy and (eq:lonesep)), and `differencesGenerate_of_separates` is
Proposition 7.2. -/
theorem exists_submodules_generates (ci : ClassicalInputs) (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) (p : ℕ) [Fact p.Prime]
    (𝒞 : CoverTower D.fE p) (x : TowerSpace K F E) (hx : NondegenerateAt x) :
    ∃ ℋ : Set (Submodule ℤ_[p] 𝒞.T), ℋ.Finite ∧ (∀ H ∈ ℋ, H ≠ ⊥) ∧
      (∀ H ∈ ℋ, IsClosed (H : Set 𝒞.T)) ∧
      (∀ τ, ∀ H ∈ ℋ, H.map (Standard.integralTateRep (ofTC 𝒞.𝒥X.J) p τ) ∈ ℋ) ∧
      ∀ (b : ℕ) (Fb : AbelianVariety E) (a : (𝒞.𝒥 b).J ⟶ Fb) (i : Fb ⟶ (𝒞.𝒥 b).J),
        AlgebraicGeometry.Surjective (Hom.toOverHom a).left →
        IsClosedImmersion (Hom.toOverHom i).left →
        Hom.baseChange (a ≫ i) (AlgebraicClosure E) = End.toHom (𝒞.retainedEnd ℋ b) →
        ∀ (W : Weil.Restriction ℚ E (ofTC Fb)) (j : AlgebraicClosure ℚ →+* Kbar K F)
          (g : (ofTC (𝒞.𝒥 b).J).Point (Ω F)), D.IsTowerAbelValue 𝒞 b g →
        ∀ P : ∀ c : Bool, (ofTC Fb).Point (LevelCoord K F E (coverSubgroup f p b) c),
          (∀ c, (ofTC Fb).map (levelCoordVal _ c) (P c) = AV.homPoint (ofTCHom a) _ g) →
        ∀ (s : Coord K F E → Bool) (y : LevelSpace K F E (coverSubgroup f p b) s),
          levelProj _ s y = x →
          DifferencesGenerate (W.abVar.baseChange (AlgebraicClosure ℚ))
            (closure {levelMap j _ s W P y}) := by
  obtain ⟨ℋ, hfin, hne, hcl, hstab, hsep⟩ := D.exists_separates ci hF hg p 𝒞 x hx
  exact ⟨ℋ, hfin, hne, hcl, hstab, fun b Fb a i ha hi hai W j g hgv P hP s y hy ↦
    D.differencesGenerate_of_separates ci hF p 𝒞 x hx hstab hsep b Fb a i ha hi hai W j g hgv P hP
      s y hy⟩

/-- **The lifted marks** (draft Lemma 8.2, `lem:graph`, cutjoint.tex l.163–173, where the
subfield is called `F`: "The marked points descend as well. … This gives a point over that
completion of `F`, with the indicated section after restriction", and "The `p`-tower over `F`
pulls back to the one over `K`. The lifted marks agree by uniqueness of compatible systems").
Let `Zu` be a mark at a finite place `u` of `E` of a section `fw` that agrees with `fE` modulo
`closure ⁅Δ_E, Δ_E⁆`, as `D.marks` gives, and let `θ : E_u → K_w` be a continuous
`E`-embedding (so `w ∣ u`). Through `e` and `θ`, `Zu` lifts to a mark `Z` at `w` of a section
`f'` over `K` that agrees with `f` modulo `closure ⁅Δ_K, Δ_K⁆`. Let `x` be a point over `Ω_{FE}`
of an abelian variety `A` over `E`, fixed by the elements that represent values of `fE` (as the
generic value of a map `C_b → A` over `E` from a cover of the tower is). If its value at `Zu` is
`y ∈ A(E_u)`, then the value at `Z` of its image under `e` is the image of `y` under `θ`.

This is the converse of `SectionDescent.exists_openSubgroup_residue`, which pulls marks over `K`
back to `E`.

Proof sketch. Extend `θ` to `θ̄ : Ē_u → K̄_w`; it is an isomorphism, as `K_w` is finite over
`θ(E_u)`. On the constants, `θ̄ ∘ Zu.r ∘ e⁻¹` is an `E`-embedding `K̄ → K̄_w`, so it is the
chosen embedding `(w.lift K).top ∘ φ⁻¹` after some `h ∈ Gal(K̄/E)` (`SAV.embeddings_differ`).
Let `τ₀ ∈ Gal(Ω_{FE}/FE)` represent the value of `fE` at the corresponding element of `G_E`, and
take `Z.W = e(τ₀⁻¹ Zu.W)` and `Z.r = θ̄ ∘ Zu.r ∘ τ₀ ∘ e⁻¹`. On the constants `Z.r` is the
chosen embedding; in particular it is `K`-linear. For `g ∈ G_{K_w}`, let `τ_u` be a
decomposition element of `Zu` at `θ̄⁻¹ g θ̄ ∈ G_{E_u}`. Then `σ = e τ₀⁻¹ τ_u τ₀ e⁻¹` acts through
`Z.r` as `g` does. So it acts on the constants as `g` does; in particular it fixes `K`, hence
`F = K · e(FE)` (`exists_conjGal_eq_of_fixes`), and it preserves `Z.W`. The element `τ_u`
represents `fw`, which agrees with `fE` modulo `closure ⁅Δ_E, Δ_E⁆`. Since `fE` is multiplicative
modulo it, `τ₀⁻¹ τ_u τ₀` represents `fE` modulo it, so `σ` represents `f` modulo
`closure ⁅Δ_K, Δ_K⁆` (`compat`). Let `f'` be the class of `σ` on the
image of `G_{K_w}`, which is a copy of `G_{K_w}` (`lift_res_injective`), and `f` elsewhere.
Finally `τ₀` fixes `x`, since it represents a value of `fE`, so the value of `e(x)` at `Z` is
`θ̄` of the value of `x` at `Zu`.

Proof: from `exists_lift_constants_twist`, `exists_mark_residue_pushforward`,
`apply_constants_of_equivariant`, `exists_conjGal_eq_of_fixes`,
`MarkedPlace.res_eq_of_residue_smul`, `conj_mul_inv_mem_closure_commutator`, `compat`,
`lift_res_injective` and `reduce_baseChange_eq_map_reduce`. -/
theorem exists_liftedMark {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) {u : HeightOneSpectrum (𝓞 E)}
    {fw : GK E D.FE → Pi1 E D.FE}
    (hfw : ∀ g, fw g * (D.fE g)⁻¹ ∈
      (⁅(pi1Res E D.FE).ker, (pi1Res E D.FE).ker⁆ : Subgroup (Pi1 E D.FE)).topologicalClosure)
    (Zu : MarkedPlace D.φE fw (SAV.Place.finite u)) (w : HeightOneSpectrum (𝓞 K))
    (θ : (SAV.Place.finite u).Completion →ₐ[E] (SAV.Place.finite w).Completion)
    (hθ : Continuous θ) :
    ∃ f' : GK K F → Pi1 K F, (∀ g, f' g * (f g)⁻¹ ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) ∧
      ∃ Z : MarkedPlace φ f' (SAV.Place.finite w),
        ∀ (A : SAV.AbVar E) (x : A.Point (Ω D.FE)),
          (∀ τ : Gal(Ω D.FE / D.FE), (τ : Pi1 E D.FE) ∈ Set.range D.fE →
            A.map (τ.toAlgHom.restrictScalars E) x = x) →
          ∀ y : A.Point (SAV.Place.finite u).Completion,
            PointKummer.reduce A Zu.r x = A.toGeom _ y →
            PointKummer.reduce (A.baseChange K) Z.r ((baseChangePointEquiv A (Ω F)).symm
                (A.map (D.eSymm.symm : Ω D.FE →ₐ[E] Ω F) x)) =
              (A.baseChange K).toGeom _ ((baseChangePointEquiv A _).symm (A.map θ y)) := by
  classical
  -- The continuity of `θ` is not needed: `SAV.Lift.of` extends every `E`-embedding `θ` to the
  -- algebraic closures, and `SAV.Lift.res` restricts `G_{K_w}` to `G_{E_u}` along the extension.
  have _ := hθ
  -- `θ̄ : Ē_u → K̄_w` extending `θ`, as an `E`-algebra map for the instance on `K̄_w` through `K`.
  let Θ := SAV.Lift.of θ
  let T : AlgebraicClosure (SAV.Place.finite u).Completion →ₐ[E]
      AlgebraicClosure (SAV.Place.finite w).Completion :=
    { Θ.top.toRingHom with commutes' := fun a ↦ (Θ.top.commutes a).trans rfl }
  -- `τ₀` represents a value of `fE` and corrects `T ∘ Zu.r ∘ e⁻¹` on the constants.
  obtain ⟨τ₀, hτ₀, htop⟩ := exists_lift_constants_twist (φ := φ) (w := w) (fE := D.fE) Zu
    T D.e D.e_constants D.res_fE
  -- The lifted residue map `T ∘ Zu.r ∘ i` on the preimage of `Zu.W` under `i = τ₀ ∘ e⁻¹`.
  let i : Ω F ≃+* Ω D.FE := D.e.symm.trans τ₀.toRingEquiv
  obtain ⟨W, iA, iT, r, c, hc, hon, hW, hr, htrans⟩ :=
    exists_mark_residue_pushforward Zu T i htop
  -- The restriction of the local Galois group, through `φ`; it is injective.
  let γ (g : SAV.GK (SAV.Place.finite w).Completion) : GK K F :=
    φ.autCongr (((SAV.Place.finite w).lift K).res g)
  have hγ : Function.Injective γ :=
    (AlgEquiv.autCongr φ).injective.comp (lift_res_injective w)
  -- Over each `g`, a decomposition element `σ = e τ₀⁻¹ τu τ₀ e⁻¹` acting through `g` and
  -- representing `f` modulo the closed commutator subgroup.
  have hσ (g : SAV.GK (SAV.Place.finite w).Completion) :
      ∃ σ : ValuationSubring.decompositionSubgroup F W,
        (σ.val : Pi1 K F) * (f (γ g))⁻¹ ∈
          (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ∧
        ∀ z : W, r (σ • z) = g (r z) := by
    let h := Θ.res g
    have hTh : ∀ x, T (h x) = g (T x) := Θ.res_spec g
    obtain ⟨τu, hτu, hτur⟩ := Zu.equivariant h
    have hconst := apply_constants_of_equivariant Zu T i htop g h hTh τu hτur
    -- `τ₀⁻¹ τu τ₀` fixes `e⁻¹(K)`, so it is `e⁻¹ σ e` for some `σ` over `F`.
    have hK (k : K) : (τ₀⁻¹ * τu.val * τ₀) (D.e.symm (algebraMap K (Ω F) k)) =
        D.e.symm (algebraMap K (Ω F) k) := by
      have h1 := hconst (algebraMap K (Kbar K F) k)
      rw [AlgEquiv.commutes] at h1
      change τ₀⁻¹ (τu.val (τ₀ (D.e.symm (algebraMap K (Ω F) k)))) = _
      change τu.val (τ₀ (D.e.symm (algebraMap K (Ω F) k))) =
        τ₀ (D.e.symm (algebraMap K (Ω F) k)) at h1
      rw [h1, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    obtain ⟨σ, hσ⟩ := exists_conjGal_eq_of_fixes D.e_field D.generates _ hK
    have hconj (x : Ω D.FE) : D.e ((τ₀⁻¹ * τu.val * τ₀) x) = σ (D.e x) := by
      rw [← hσ]
      exact apply_conjGal D.e D.e_field σ x
    have hiσ (x : Ω F) : i (σ x) = τu.val (i x) := by
      have h1 := hconj (D.e.symm x)
      rw [RingEquiv.apply_symm_apply] at h1
      change τ₀ (D.e.symm (σ x)) = τu.val (τ₀ (D.e.symm x))
      rw [← h1, RingEquiv.symm_apply_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
        AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
    obtain ⟨hσW, hσr⟩ := htrans g h hTh τu hτur σ hiσ
    -- `σ` acts on the constants as `g`.
    have hres : res K F σ = γ g := by
      refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
      rw [res_apply_coe]
      exact i.injective ((hiσ x).trans (hconst x))
    -- `τu` represents `fw`, hence `fE` modulo the closed commutator subgroup, and so does its
    -- conjugate by `τ₀`. By `compat`, `σ` represents `f`.
    have hτuN : (τu.val : Pi1 E D.FE) * (D.fE (res E D.FE τu.val))⁻¹ ∈
        (⁅(pi1Res E D.FE).ker, (pi1Res E D.FE).ker⁆ :
          Subgroup (Pi1 E D.FE)).topologicalClosure := by
      rw [hτu, Zu.res_eq_of_residue_smul τu h hτur]
      exact hfw _
    have hrep := (D.compat σ _ hconj).mpr
      (conj_mul_inv_mem_closure_commutator D.ab_fE τ₀ hτ₀ τu.val hτuN)
    refine ⟨⟨σ, hσW⟩, ?_, hσr⟩
    rw [← hres]
    exact hrep
  choose σ hσN hσr using hσ
  -- The local section on the image of `G_{K_w}`, and `f` elsewhere.
  let f' : GK K F → Pi1 K F := fun x ↦
    if hx : ∃ g, γ g = x then ((σ hx.choose).val : Pi1 K F) else f x
  have hf' (g : SAV.GK (SAV.Place.finite w).Completion) :
      f' (γ g) = ((σ g).val : Pi1 K F) := by
    have hx : ∃ g', γ g' = γ g := ⟨g, rfl⟩
    simp only [f', dite_eq_left hx]
    rw [hγ hx.choose_spec]
  let Z : MarkedPlace φ f' (SAV.Place.finite w) :=
    { W := W
      r := r
      c := c
      coe_c := hc
      on_constants := hon
      equivariant := fun g ↦ ⟨σ g, (hf' g).symm, hσr g⟩ }
  refine ⟨f', fun x ↦ ?_, Z, ?_⟩
  · by_cases hx : ∃ g, γ g = x
    · obtain ⟨g, rfl⟩ := hx
      rw [hf']
      exact hσN g
    · simp only [f', dite_eq_right hx, mul_inv_cancel]
      exact one_mem _
  · -- `τ₀` fixes `x`, so the value of `e(x)` at `Z` is `T` of the value of `x` at `Zu`.
    intro A x hx y hy
    let ψ : Ω F →ₐ[E] Ω D.FE :=
      (τ₀.toAlgHom.restrictScalars E).comp (D.eSymm : Ω F →ₐ[E] Ω D.FE)
    have hx0 : A.map ψ (A.map (D.eSymm.symm : Ω D.FE →ₐ[E] Ω F) x) = x := by
      rw [← A.map_comp]
      have h1 : ψ.comp (D.eSymm.symm : Ω D.FE →ₐ[E] Ω F) = τ₀.toAlgHom.restrictScalars E :=
        AlgHom.ext fun z ↦ by
          change τ₀ (D.eSymm (D.eSymm.symm z)) = τ₀ z
          rw [AlgEquiv.apply_symm_apply]
      rw [h1]
      exact hx τ₀ ⟨_, hτ₀.symm⟩
    change PointKummer.reduce (A.baseChange K) r _ = _
    rw [reduce_baseChange_eq_map_reduce A r Zu.r ψ hW T hr, hx0, hy]
    apply (baseChangePointEquiv A _).injective
    rw [AddEquiv.apply_symm_apply]
    unfold SAV.AbVar.toGeom
    rw [baseChangePointEquiv_map, AddEquiv.apply_symm_apply, ← A.map_comp, ← A.map_comp]
    congr 2
    refine AlgHom.ext fun z ↦ ?_
    exact Θ.comm z

open TauCeti.AlgebraicGeometry in
/-- **The local values descend to the completions of `E`** (draft Theorem 7.5, layerfinite.tex
l.243–245; the marks over `E` as in cutjoint.tex l.141–144 and l.163–173, where the subfield is
called `F`). Let `L` be a marked level with the subgroup and the abelian variety of level `b` of
the tower `𝒞`, whose generic value is defined over `E` (`hE`). At every finite place `u` of `E`
there is a point `z ∈ J_b(E_u)` whose image in `J_b(K_w)` is the local value `L.y w`, for every
place `w` of `K` with a continuous `E`-embedding `θ : E_u → K_w` (that is, for every `w ∣ u`).

The marks over `E` (`D.marks`) give a point of `C_b(E_u)` whose section agrees with `f` modulo
`closure ⁅Δ, Δ⁆` after restriction to `K_w` (`D.compat`; cutjoint.tex l.163–166), and `z` is the
value there of the generic value of `L`, a map `C_b → J_b` over `E` by `hE`. At `w ∣ u` the image
of that point in `C_b(K_w)` is the point of the marks of `f` at `w`, where `L.y w` is the value
(`L.specializes`, `MarkedPlace.reduce_eq_reduce`): the images of the two points in `X(K_w)` agree
by Kummer injectivity for `J_X(K_w)`, and two points of `C_b(K_w)` over one point of `X(K_w)`
with such sections differ by an element of `Δ` whose image in `Δ^{ab}` is fixed by `G_{K_w}`,
hence trivial (the geometric centralizer is zero over a finite extension of a local field,
cutjoint.tex l.141–144; "The lifted marks agree by uniqueness of compatible systems", l.173).

Proof: from `exists_liftedMark` and `MarkedPlace.reduce_eq_reduce_of_mod_commutator`. -/
theorem exists_point_completion_eq_localValue (ci : ClassicalInputs)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) {f : GK K F → Pi1 K F}
    (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {E : IntermediateField ℚ K}
    (D : MarkDescent φ f E) (p : ℕ) [Fact p.Prime] (𝒞 : CoverTower D.fE p) (b : ℕ)
    (L : MarkedLevel φ f) (hU : (L.U : Subgroup (Pi1 K F)) = coverSubgroup f p b)
    (hJ : L.J = (ofTC (𝒞.𝒥 b).J).baseChange K) (hE : D.IsDescendedValue 𝒞 b (L.valueE _ hJ))
    (u : HeightOneSpectrum (𝓞 E)) :
    ∃ z : (ofTC (𝒞.𝒥 b).J).Point (SAV.Place.finite u).Completion,
      ∀ (w : HeightOneSpectrum (𝓞 K))
        (θ : (SAV.Place.finite u).Completion →ₐ[E] (SAV.Place.finite w).Completion),
        Continuous θ →
          (ofTC (𝒞.𝒥 b).J).map θ z =
            baseChangePointEquiv (ofTC (𝒞.𝒥 b).J) _ (hJ ▸ L.y w) := by
  obtain ⟨LU, hpointed, hnormal, habelian, LJ, La, hfixed, Ly, hspec⟩ := L
  dsimp only at hJ hE ⊢
  subst hJ
  -- The descended mark at `u`, and the descended generic value `aE = e⁻¹(L.valueE)`, which is
  -- fixed over `coverSubgroup fE p b` (`hE`).
  obtain ⟨fw, hfw, ⟨Zu⟩⟩ := D.marks u
  have hfwU (g : GK E D.FE) : fw g ∈ coverSubgroup D.fE p b := by
    have h := (coverSubgroup D.fE p b).mul_mem (abelianLevel_le_coverSubgroup D.fE p b
      (closure_commutator_le_abelianLevel p b (hfw g))) (mem_coverSubgroup D.fE p b g)
    rwa [inv_mul_cancel_right] at h
  obtain ⟨aE, haE_def⟩ : ∃ aE : (ofTC (𝒞.𝒥 b).J).Point (Ω D.FE), (ofTC (𝒞.𝒥 b).J).map
      (D.eSymm : Ω F →ₐ[E] Ω D.FE) (baseChangePointEquiv (ofTC (𝒞.𝒥 b).J) (Ω F) La) = aE :=
    ⟨_, rfl⟩
  have haE (τ : Gal(Ω D.FE / D.FE)) (hτ : (τ : Pi1 E D.FE) ∈ coverSubgroup D.fE p b) :
      (ofTC (𝒞.𝒥 b).J).map (τ.toAlgHom.restrictScalars E) aE = aE := by
    have hcomm : (τ.toAlgHom.restrictScalars E).comp (D.eSymm : Ω F →ₐ[E] Ω D.FE) =
        (D.eSymm : Ω F →ₐ[E] Ω D.FE).comp (D.galConj τ) := by
      ext x
      change τ (D.e.symm x) = D.e.symm (D.e (τ (D.e.symm x)))
      rw [RingEquiv.symm_apply_apply]
    rw [← haE_def, ← SAV.AbVar.map_comp, hcomm, SAV.AbVar.map_comp]
    exact congrArg _ (hE τ hτ)
  -- `z` is the value of `aE` at the descended mark.
  refine ⟨Zu.localValue (ofTC (𝒞.𝒥 b).J) (U := coverSubgroup D.fE p b) hfwU haE,
    fun w θ hθ ↦ ?_⟩
  show _ = baseChangePointEquiv (ofTC (𝒞.𝒥 b).J) _ (Ly w)
  -- Lift the descended mark to a mark `Z'` at `w` of a section `f'` over `K`.
  obtain ⟨f', hf', Z', hZ'⟩ := D.exists_liftedMark hfw Zu w θ hθ
  have h1 := hZ' (ofTC (𝒞.𝒥 b).J) aE (fun τ ⟨g, hg⟩ ↦ haE τ (hg ▸ mem_coverSubgroup D.fE p b g))
    _ (Zu.reduce_eq_toGeom_localValue (ofTC (𝒞.𝒥 b).J) hfwU haE)
  have hx : (baseChangePointEquiv (ofTC (𝒞.𝒥 b).J) (Ω F)).symm
      ((ofTC (𝒞.𝒥 b).J).map (D.eSymm.symm : Ω D.FE →ₐ[E] Ω F) aE) = La := by
    have hid : (D.eSymm.symm : Ω D.FE →ₐ[E] Ω F).comp (D.eSymm : Ω F →ₐ[E] Ω D.FE) =
        AlgHom.id E (Ω F) := AlgHom.ext fun x ↦ D.eSymm.symm_apply_apply x
    rw [← haE_def, ← SAV.AbVar.map_comp, hid, SAV.AbVar.map_id, AddEquiv.symm_apply_apply]
  rw [hx] at h1
  -- The marks of `f` at `w`, where `L.y w` is the value, give the same reduction.
  obtain ⟨Z, hZ⟩ := hspec w
  have h2 := MarkedPlace.reduce_eq_reduce_of_mod_commutator ci hF hg hres hab hf' Z Z'
    ((ofTC (𝒞.𝒥 b).J).baseChange K) (U := (LU : Subgroup (Pi1 K F))) hpointed habelian hfixed
  rw [hZ, h1] at h2
  have h3 := ((ofTC (𝒞.𝒥 b).J).baseChange K).map_injective (IsScalarTower.toAlgHom K
    (SAV.Place.finite w).Completion (AlgebraicClosure (SAV.Place.finite w).Completion)) h2
  rw [h3, AddEquiv.apply_symm_apply]

open Classical TauCeti.AlgebraicGeometry in
/-- **Values** (draft Theorem 7.5, layerfinite.tex l.231–232 and l.243–245; the marks over `E` as
in cutjoint.tex l.141–144 and l.163–173). Let `L` be as in `exists_levelSpace_logInSpan`, and let
`ψ : LevelChartRing U s → ℚ̄_ℓ`, for `U = coverSubgroup f p b`, be `ℚ̄`-linear through `j` (`hψ`)
and, at each coordinate `ι`, the residue map `β ∘ r` of a mark at a place `w` after an element
`g` over `U` (`hmk`, as given by `exists_levelChartRing_hom_of_mem_baseTuples`). Then the image
of `ker ψ` in `B = (Res_{E/ℚ} F_b)_{ℚ̄}` is a point `Q₀ ∈ B(ℚ_ℓ)`, whose image under
`E ⊗ ℚ_ℓ → K_w` is the image under `a` of the local value `L.y w`, for every `w ∣ ℓ`.

Proof. At the coordinate `σ`, `ι = j ∘ σ`, the image of `ker ψ` is the value of `P' (s ι)` under
`β ∘ r ∘ g`. As `g` lies over `U`, it fixes `L.valueE` (`MarkedLevel.map_valueE`), so this is `β`
of the reduction of `a(L.valueE)` at the mark. That reduction depends only on `w`: at two marks
of `f` at `w`, the Kummer cocycles of the reductions of `L.a` are both `γ ↦ c(f(γ))`, where `c`
is the Kummer cocycle of `L.a`, and the Kummer map of the profinite group `L.J(K_w)` is
injective. By `L.specializes` it is the image of `L.y w`. The marks over `E` (`D.marks`) give a
point of `C_b(E_u)` at each place `u ∣ ℓ` of `E`, with a section that agrees with `f` modulo
`closure ⁅Δ, Δ⁆` (`D.compat`). It is the point of the marks of `f` at every `w ∣ u`: their images
in `X(K_w)` agree by Kummer injectivity for `J_X(K_w)`, and two points of `C_b(K_w)` over one
point of `X(K_w)` with such sections differ by an element of `Δ` whose image in `Δ^{ab}` is fixed
by `G_{K_w}`, hence trivial (the geometric centralizer is zero over a local field, cutjoint.tex
l.141–144 and l.163–173). The generic value is defined over `E` (`hE`), so the images of `L.y w`
for `w ∣ u` all come from one point `z_u ∈ F_b(E_u)`. Put
`Q₀ = (z_u)_u ∈ ∏_u F_b(E_u) = F_b(E ⊗ ℚ_ℓ) = B(ℚ_ℓ)`. On `E`, `β` is `σ` followed by `ℚ̄ → ℚ̄_ℓ`
(`hψ`), and `β` is continuous on `K_w` (`IsIntegralLocalEmbedding`), so `β` matches the
coordinate `σ` of `Q₀`. Without `hE` this fails (see `exists_levelSpace_logInSpan`).

Proof: from `exists_point_completion_eq_localValue`, `exists_point_tensor_padic`,
`MarkedPlace.reduce_eq_reduce` and `exists_levelCoord_map_eq_of_mark`. -/
theorem exists_levelMap_eq_image (ci : ClassicalInputs) (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) {f : GK K F → Pi1 K F} (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} (hmarks : HasMarkedPlaces φ f)
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) (p : ℕ) [Fact p.Prime]
    (𝒞 : CoverTower D.fE p) (b : ℕ) (L : MarkedLevel φ f)
    (hU : (L.U : Subgroup (Pi1 K F)) = coverSubgroup f p b)
    (hJ : L.J = (ofTC (𝒞.𝒥 b).J).baseChange K) (hE : D.IsDescendedValue 𝒞 b (L.valueE _ hJ))
    (Fb : AbelianVariety E) (a : (𝒞.𝒥 b).J ⟶ Fb) (W : Weil.Restriction ℚ E (ofTC Fb))
    (j : AlgebraicClosure ℚ →+* Kbar K F)
    (P' : ∀ c : Bool, (ofTC Fb).Point (LevelCoord K F E (coverSubgroup f p b) c))
    (hP' : ∀ c, (ofTC Fb).map (levelCoordVal _ c) (P' c) =
      AV.homPoint (ofTCHom a) _ (L.valueE _ hJ))
    (s : Coord K F E → Bool) (ℓ : ℕ) [Fact ℓ.Prime]
    [Algebra (AlgebraicClosure ℚ) (PadicAlgCl ℓ)]
    (ψ : LevelChartRing K F E (coverSubgroup f p b) s →+* PadicAlgCl ℓ)
    (hψ : ∀ c, ψ (algebraMap (Kbar K F) _ (j c)) = algebraMap (AlgebraicClosure ℚ) _ c)
    (hmk : ∀ ι : Coord K F E, ∃ (w : HeightOneSpectrum (𝓞 K))
      (Z : MarkedPlace φ f (SAV.Place.finite w)) (g : Gal(Ω F / F))
      (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* PadicAlgCl ℓ),
      (g : Pi1 K F) ∈ coverSubgroup f p b ∧ IsIntegralLocalEmbedding w β ∧
      ∀ a : levelChart K F (coverSubgroup f p b) (s ι), ∃ h : g a ∈ Z.W,
        ψ (PiTensorProduct.singleAlgHom (R := Kbar K F)
          (A := fun ι ↦ LevelRing K F E (coverSubgroup f p b) (s ι) ι) ι a) =
            β (Z.r ⟨g a, h⟩)) :
    ∃ Q₀ : W.abVar.Point ℚ_[ℓ],
      levelMap j _ s W P' ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩ =
        AV.image (AV.toBaseChange (k := AlgebraicClosure ℚ) W.abVar
          (W.abVar.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).toRatAlgHom Q₀)) ∧
      ∀ w : HeightOneSpectrum (𝓞 K), ‖(ℓ : (SAV.Place.finite w).Completion)‖ < 1 →
        ∀ ι : ℚ_[ℓ] →+* (SAV.Place.finite w).Completion, Continuous ι →
          (ofTC Fb).map (Algebra.TensorProduct.lift (Algebra.ofId E _) ι.toRatAlgHom
              fun _ _ ↦ .all _ _) (W.pointEquiv ℚ_[ℓ] Q₀) =
            AV.homPoint (ofTCHom a) _
              (baseChangePointEquiv (ofTC (𝒞.𝒥 b).J) _ (hJ ▸ L.y w)) := by
  -- The local values come from one point `Z` of `J_b` over `E ⊗ ℚ_ℓ`.
  choose zU hzU using fun u ↦
    D.exists_point_completion_eq_localValue ci hF hg hcont hres hab p 𝒞 b L hU hJ hE u
  obtain ⟨Z, hZ⟩ := exists_point_tensor_padic (K := K) (X := ofTC (𝒞.𝒥 b).J) ℓ zU
  have hloc (w : HeightOneSpectrum (𝓞 K)) (ι : ℚ_[ℓ] →+* (SAV.Place.finite w).Completion)
      (hι : Continuous ι) :
      (ofTC (𝒞.𝒥 b).J).map (Algebra.TensorProduct.lift (Algebra.ofId E _) ι.toRatAlgHom
        fun _ _ ↦ .all _ _) Z = baseChangePointEquiv (ofTC (𝒞.𝒥 b).J) _ (hJ ▸ L.y w) := by
    obtain ⟨u, θ, hθ, h⟩ := hZ w ι hι
    rw [h, hzU u w θ hθ]
  -- Step 6: `Q₀` is the image of `Z` under `a`, through `B(ℚ_ℓ) = F_b(E ⊗ ℚ_ℓ)`.
  have hWQ : W.pointEquiv ℚ_[ℓ] ((W.pointEquiv ℚ_[ℓ]).symm (AV.homPoint (ofTCHom a) _ Z)) =
      AV.homPoint (ofTCHom a) _ Z := AddEquiv.apply_symm_apply _ _
  refine ⟨(W.pointEquiv ℚ_[ℓ]).symm (AV.homPoint (ofTCHom a) _ Z), ?_, fun w _ ι hι ↦ ?_⟩
  swap
  · rw [hWQ, ← homPoint_map, hloc w ι hι]
  -- The image of `ker ψ` is the base change of `Q₀`, coordinate by coordinate.
  have : IsScalarTower ℚ (AlgebraicClosure ℚ) (PadicAlgCl ℓ) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  rw [levelMap_ker_eq_image j _ s W P' ψ hψ]
  refine congrArg AV.image (levelPoint_map_eq_toBaseChange j _ s W P' ψ hψ
    (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).toRatAlgHom _ fun σ ↦ ?_)
  obtain ⟨w, Z', g, β, hgU, hβ, hψg⟩ := hmk (coordOf j σ)
  -- Step 3: the reduction of the generic value at the mark `Z'` is the local value at `w`.
  have hred : PointKummer.reduce ((ofTC (𝒞.𝒥 b).J).baseChange K) Z'.r (hJ ▸ L.a) =
      ((ofTC (𝒞.𝒥 b).J).baseChange K).toGeom _ (hJ ▸ L.y w) := by
    have key : ∀ (J₁ : SAV.AbVar K) (h : J₁ = (ofTC (𝒞.𝒥 b).J).baseChange K)
        (a₁ : J₁.Point (Ω F)) (y₁ : J₁.Point (SAV.Place.finite w).Completion),
        (∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ L.U →
          J₁.map (σ.toAlgHom.restrictScalars K) a₁ = a₁) →
        (∃ Z : MarkedPlace φ f (SAV.Place.finite w),
          PointKummer.reduce J₁ Z.r a₁ = J₁.toGeom _ y₁) →
        PointKummer.reduce ((ofTC (𝒞.𝒥 b).J).baseChange K) Z'.r (h ▸ a₁) =
          ((ofTC (𝒞.𝒥 b).J).baseChange K).toGeom _ (h ▸ y₁) := by
      intro J₁ h a₁ y₁ hfix ⟨Zw, hZw⟩
      subst h
      exact (MarkedPlace.reduce_eq_reduce (U := (L.U : Subgroup (Pi1 K F))) Z' Zw _
        L.pointed hfix).trans hZw
    exact key L.J hJ L.a (L.y w) L.fixed (L.specializes w)
  -- Steps 1–2 and 4–6 at the coordinate `σ`.
  obtain ⟨ι, hι, -⟩ := exists_padic_of_norm_lt_one ℓ w hβ.norm_natCast_lt_one
  rw [hWQ]
  exact exists_levelCoord_map_eq_of_mark j _ s σ ψ hψ (ofTCHom a) (P' _) (hJ ▸ L.a) (hP' _) Z' g
    (L.map_valueE _ hJ g (show (g : Pi1 K F) ∈ (L.U : Subgroup (Pi1 K F)) from hU ▸ hgU)) hβ
    hψg _ hred Z ι hι (hloc w ι hι)

open TauCeti.AlgebraicGeometry in
/-- **The test at level `b` gives the logarithm condition on the cover space** (draft Theorem 7.5,
layerfinite.tex l.241–247; the trace to `E` as in cutjoint.tex l.174–178). Let `L` be a
marked level with the subgroup and the abelian variety of level `b` of the tower, whose generic
value is defined over `E` (`hE`), and `f_b` its generic value followed by `a`, extended over the
charts of the cover (`hP'`). Let `x` be a base
tuple at an odd prime `ℓ` in the chart `s`, and suppose that `L` passes the simultaneous test at
`ℓ`.
* **Lift.** The residue maps of the marks of the tuple extend its evaluation from `ChartRing s` to
  the integral closure `LevelChartRing U s` (`chartBase_le_comap`). This gives `y` over `x` with
  `f y = image Q`, where `Q ∈ B(ℚ̄_ℓ)` has the values of `f_b` at the marks as coordinates.
* **Values.** The value of `L.a` at a mark depends only on the point of `C_b(K_w)` that the mark
  gives, and that point is determined by the section (Kummer injectivity). So the coordinates of
  `Q` are the images under `a` of the values `L.y w`, and those at the places `w` over one place
  `u` of `E` agree: the marks descend (`D.marks`), and the generic value is defined over `E`
  (`hE`), so these values are those of one map over `E` at one point of `C_b(E_u)`. Without `hE`
  this fails, for instance for `b_b + π^* s` with `s ∈ J_X(K)` of infinite order and `J_X(E)`
  finite.
* **Logarithms.** The test gives the logarithms of `L.y w` at all `w ∣ ℓ` as one combination of
  the logarithms of points of `J_b(K)`. Take the trace to `E` (`Σ_{w ∣ u} log_w P = log_u Tr P`,
  as `ℓ` splits), apply `a` (functoriality of logarithms), and use `B(ℚ) = F_b(E)`, generated by
  `P`.

Proof: from `exists_levelChartRing_hom_of_mem_baseTuples`, `exists_levelMap_eq_image` and
`logInSpan_of_jointLogTest`. -/
theorem exists_levelSpace_logInSpan (ci : ClassicalInputs) (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) {f : GK K F → Pi1 K F} (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} (hmarks : HasMarkedPlaces φ f)
    {E : IntermediateField ℚ K} (D : MarkDescent φ f E) (p : ℕ) [Fact p.Prime]
    (𝒞 : CoverTower D.fE p) (b : ℕ) (L : MarkedLevel φ f)
    (hU : (L.U : Subgroup (Pi1 K F)) = coverSubgroup f p b)
    (hJ : L.J = (ofTC (𝒞.𝒥 b).J).baseChange K) (hE : D.IsDescendedValue 𝒞 b (L.valueE _ hJ))
    (Fb : AbelianVariety E) (a : (𝒞.𝒥 b).J ⟶ Fb) (W : Weil.Restriction ℚ E (ofTC Fb))
    {s' : ℕ} (P : Fin s' → W.abVar.Point ℚ) (hP : Submodule.span ℤ (Set.range P) = ⊤)
    (j : AlgebraicClosure ℚ →+* Kbar K F)
    (P' : ∀ c : Bool, (ofTC Fb).Point (LevelCoord K F E (coverSubgroup f p b) c))
    (hP' : ∀ c, (ofTC Fb).map (levelCoordVal _ c) (P' c) =
      AV.homPoint (ofTCHom a) _ (L.valueE _ hJ))
    (s : Coord K F E → Bool) (ℓ : Nat.Primes) (hℓ : Odd ℓ.val)
    (htest : JointLogTest L.J L.y ℓ.val) (x : TowerSpace K F E) (hx : x ∈ baseTuples E φ f ℓ)
    (hxs : x ∈ Set.range (chartPoint s)) :
    ∃ y : LevelSpace K F E (coverSubgroup f p b) s, levelProj _ s y = x ∧
      ∃ (_ : Algebra (AlgebraicClosure ℚ) (PadicAlgCl ℓ.val))
        (Q : (W.abVar.baseChange (AlgebraicClosure ℚ)).Point (PadicAlgCl ℓ.val)),
        levelMap j _ s W P' y = AV.image Q ∧
        LogInSpan (fun i ↦ AV.toBaseChange (k := AlgebraicClosure ℚ) W.abVar
          (W.abVar.map (Algebra.ofId ℚ (AlgebraicClosure ℚ)) (P i))) Q := by
  -- The argument works at every prime, odd or not.
  clear hℓ
  obtain ⟨ψ, hψx, hmk⟩ := exists_levelChartRing_hom_of_mem_baseTuples hres
    (U := coverSubgroup f p b) (fun g ↦ by rw [← hU]; exact L.pointed g) s ℓ hx hxs
  let alg : Algebra (AlgebraicClosure ℚ) (PadicAlgCl ℓ.val) :=
    (ψ.comp ((algebraMap (Kbar K F) _).comp j)).toAlgebra
  obtain ⟨Q₀, himg, hQ₀⟩ := D.exists_levelMap_eq_image ci hF hg hcont hres hab hmarks p 𝒞 b L
    hU hJ hE Fb a W j P' hP' s ℓ.val ψ (fun _ ↦ rfl) hmk
  exact ⟨⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩, hψx, alg, _, himg,
    logInSpan_of_jointLogTest L.y hJ a W P hP ℓ.val htest Q₀ hQ₀⟩

end MarkDescent

end TowerLevels

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.AbelianVariety in
/-- **Theorem 7.5 at one locus** (draft `thm:cutoff`, layerfinite.tex l.200–255, with Lemma 7.1,
`lem:separate`, (eq:lonesep), Proposition 7.2, `prop:generate`, and "Descending the tests" of
Lemma 8.2). Let `D` be the descent to the fixed constants `E`, `p` a prime as in §5 for the
descended curve, and `𝒞` the tower of the descended section. Then there are marked levels `C`
over `K`, the levels of `𝒞` pulled back to `K` with the normalized Abel points `b_n`
(cuttest.tex, `eq:mv`) and their values at the marks. For every nondegenerate locus `x` there is
a finite `G_E`-stable set `ℋ` of nonzero closed submodules of `T_p J_X`, the submodules
(eq:lonesep) of Lemma 7.1 with their conjugates. For every level `b` and every factor `F_b` of
the retained endomorphism for `ℋ`, take the Weil restriction `B = Res_{E/ℚ} F_b` and generators
`P` of `B(ℚ) = F_b(E)`. If the logarithms of `P` at `p` have rank at most `r` and
`r + 2 [E:ℚ] < dim B`, then `x` has an omission level.

The omission level uses `B_{ℚ̄}` for `B`, and the product of the covers at level `b` over the
chart of `x` for `Y`. `f` is the product of the conjugate maps `f_b = (projection to F_b) ∘ b_b`,
and `P` and `r` are as given.

Proof:
* the marked levels and the descent of the test along the tower are `exists_towerLevels`;
* `Y` is `LevelSpace` for the subgroup of level `b`, open since it is that of a marked level. Its
  topology comes from the finiteness of the cover chart (`finite_levelChartMap`);
* `f` is `levelMap`, from the extension of the generic value over the charts of the cover
  (`exists_levelCoord_point`);
* `ℋ` and generation (`generates`) are Lemma 7.1 and Proposition 7.2,
  `exists_submodules_generates`;
* `defect`: each image has dimension at most the number `[E:ℚ]` of coordinates
  (`exists_dim_closure_levelMap_le`), and `r + 2 [E:ℚ] < dim B`;
* `passes`: a tuple passing the test at level `n ≥ b` passes it at level `b`, and then
  `exists_levelSpace_logInSpan` gives its point on `Y` and the logarithm condition. -/
theorem exists_markedLevels_omissionLevel
    (ci : ClassicalInputs) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)
    (D : MarkDescent φ f (fixedConstantsField K (markGraphSubgroup φ f)))
    (p : ℕ) [Fact p.Prime]
    (hp : Standard.IsGoodPrime (fixedConstantsField K (markGraphSubgroup φ f)) D.FE p)
    (𝒞 : CoverTower D.fE p) :
    ∃ C : ℕ → MarkedLevel φ f,
      ∀ x : TowerSpace K F (fixedConstantsField K (markGraphSubgroup φ f)), NondegenerateAt x →
        ∃ ℋ : Set (Submodule ℤ_[p] 𝒞.T), ℋ.Finite ∧ (∀ H ∈ ℋ, H ≠ ⊥) ∧
          (∀ H ∈ ℋ, IsClosed (H : Set 𝒞.T)) ∧
          (∀ g, ∀ H ∈ ℋ, H.map (Standard.integralTateRep (ofTC 𝒞.𝒥X.J) p g) ∈ ℋ) ∧
          ∀ (b : ℕ) (Fb : AbelianVariety (fixedConstantsField K (markGraphSubgroup φ f)))
            (a : (𝒞.𝒥 b).J ⟶ Fb) (i : Fb ⟶ (𝒞.𝒥 b).J),
            AlgebraicGeometry.Surjective (Hom.toOverHom a).left →
            IsClosedImmersion (Hom.toOverHom i).left →
            Hom.baseChange (a ≫ i)
                (AlgebraicClosure (fixedConstantsField K (markGraphSubgroup φ f))) =
              End.toHom (𝒞.retainedEnd ℋ b) →
            ∀ (W : Weil.Restriction ℚ (fixedConstantsField K (markGraphSubgroup φ f)) (ofTC Fb))
              {s : ℕ} (P : Fin s → W.abVar.Point ℚ), Submodule.span ℤ (Set.range P) = ⊤ →
              ∀ [Algebra (AlgebraicClosure ℚ) (PadicAlgCl p)] (r : ℕ),
              LogRankLE p (fun j ↦ AV.toBaseChange (k := AlgebraicClosure ℚ) W.abVar
                (W.abVar.map (Algebra.ofId ℚ (AlgebraicClosure ℚ)) (P j))) r →
              ((r + 2 * Module.finrank ℚ (fixedConstantsField K (markGraphSubgroup φ f)) : ℕ) :
                WithBot ℕ∞) < (W.abVar.baseChange (AlgebraicClosure ℚ)).dim →
              Nonempty (OmissionLevel (testedTuples
                (baseTuples (fixedConstantsField K (markGraphSubgroup φ f)) φ f) C) x) := by
  classical
  obtain ⟨C, hC, hdesc⟩ := D.exists_towerLevels ci hF hg hcont hres hab hmarks p 𝒞
  refine ⟨C, fun x hx ↦ ?_⟩
  obtain ⟨ℋ, hℋ, hℋ₀, hℋc, hℋG, hgen⟩ := D.exists_submodules_generates ci hF hg p 𝒞 x hx
  refine ⟨ℋ, hℋ, hℋ₀, hℋc, hℋG, fun b Fb a i ha hi hai W s' P hP _ r hr hdim ↦ ?_⟩
  obtain ⟨s, η, -, rfl⟩ := hx
  obtain ⟨hU, hJ, habel, hEd⟩ := hC b
  have hUo : IsOpen ((coverSubgroup f p b : Subgroup (Pi1 K F)) : Set (Pi1 K F)) :=
    hU ▸ (C b).U.isOpen
  -- The generic value of `f_b`, and its extension over the charts of the cover.
  have hfix : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ coverSubgroup f p b →
      (ofTC Fb).map (galAlgHomE σ) (AV.homPoint (ofTCHom a) _ ((C b).valueE _ hJ)) =
        AV.homPoint (ofTCHom a) _ ((C b).valueE _ hJ) := by
    intro σ hσ
    have hσ' : (σ : Pi1 K F) ∈ ((C b).U : Subgroup (Pi1 K F)) := by rw [hU]; exact hσ
    rw [← AV.homPoint_map, (C b).map_valueE _ hJ σ hσ']
  choose P' hP' using fun c ↦ exists_levelCoord_point hF hUo c _ hfix
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  let j : AlgebraicClosure ℚ →+* Kbar K F :=
    (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] Kbar K F).toRingHom
  have hodd : Odd p := by
    have h2 := D.genus_eq ▸ hp.1
    exact (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have := isNoetherianRing_levelChartRing (E := fixedConstantsField K (markGraphSubgroup φ f))
    hF hUo s
  refine ⟨{
    b := b
    Y := LevelSpace K F _ (coverSubgroup f p b) s
    π := levelProj _ s
    continuous := continuous_levelProj _ s
    closedMap := isClosedMap_levelProj hF hUo s
    discrete := isDiscrete_levelProj_preimage hF hUo s _
    B := W.abVar.baseChange (AlgebraicClosure ℚ)
    f := levelMap j _ s W P'
    continuous_f := continuous_levelMap j _ s W P'
    s := s'
    P := fun k ↦ AV.toBaseChange (k := AlgebraicClosure ℚ) W.abVar
      (W.abVar.map (Algebra.ofId ℚ (AlgebraicClosure ℚ)) (P k))
    p := p
    odd := hodd
    r := r
    rank := hr
    generates := fun y hy ↦ hgen b Fb a i ha hi hai W j _ habel P' hP' s y hy
    defect := fun y _ ↦ ?_
    passes := fun n hn x' hx' ↦ ?_ }⟩
  · obtain ⟨e, he, hle⟩ := exists_dim_closure_levelMap_le j hF hUo s W P' y
    refine ⟨e, he, lt_of_le_of_lt ?_ hdim⟩
    exact_mod_cast (by omega : r + 2 * e ≤ r + 2 * Module.finrank ℚ _)
  · obtain ⟨⟨ℓ, hℓ, htest, hxT⟩, hcl⟩ := hx'
    have hxs : x' ∈ Set.range (chartPoint s) :=
      closure_minimal (Set.singleton_subset_iff.mpr (Set.mem_range_self η))
        (isClosedEmbedding_chartPoint s).isClosed_range hcl
    have : Fact ℓ.val.Prime := ⟨ℓ.prop⟩
    obtain ⟨y, hy, alg, Q, hQ, hlog⟩ := D.exists_levelSpace_logInSpan ci hF hg hcont hres
      hab hmarks p 𝒞 b (C b) hU hJ hEd Fb a W P hP j P' hP' s ℓ hℓ (hdesc ℓ.val b n hn htest)
      x' hxT hxs
    exact ⟨y, hy, ℓ.val, this, alg, Q, hℓ, hQ, hlog⟩

/-- **Omission levels at the nondegenerate loci** (draft §5, `thm:metrotower`, Lemma 7.1,
`lem:separate`, Proposition 7.2, `prop:generate`, (eq:big), the proof of Theorem 7.5,
`thm:cutoff`, and Lemma 8.2, `lem:graph`). Let `E` be the fixed constants of the subgroup
preserving the marks. Descend once to `E` ("Take $Z=X$" to the end of "Descending the tests").
The marks are Zariski dense in each coordinate since they are nonconstant (`hne`), so each
isomorphism carrying them is unique and these give descent data for the curve. The geometrically
abelian section descends through its normalizer, and the marks at the permitted places descend
by equivariance. Take the pointed levels of the tower of the descended section at a prime `p`
as in §5, pulled back to `K`, with the local values at the marks.

For a nondegenerate locus apply Proposition 7.2 over `E` with all coordinates, and choose the
level `b` so that `δ_p(F_b/E)` exceeds twice the number of coordinates (Theorem 5.1). Use the
base change of `Res_{E/ℚ} F_b` for `B`, the product of the covers at level `b` over the chart for
`Y`, the product of the conjugate maps for `f`, and generators of `B(ℚ) = F_b(E)` for `P`. By
(eq:big) the defect bounds the rank, and each image has dimension at most the number of
coordinates. A tuple passing the test over `K` at a level `n ≥ b` lifts to level `b`. Its
logarithm condition passes down by norm, by the trace to `E`, and through the factor
projection.

Proof: the descent is `nonempty_markDescent`, the prime `Standard.exists_isGoodPrime_gt`, the
lifts of the marks `CoverTower.exists_lift_of_markedPlace`, the factors `CoverTower.exists_factor`,
Theorem 5.1 `metrotower`, (eq:big) `defect_restriction` with `logRankLE_of_defect` and
`lt_dim_of_defect`, and Theorem 7.5 at one locus `exists_markedLevels_omissionLevel`. -/
theorem exists_omissionLevels_of_nondegenerate
    (ci : ClassicalInputs) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)
    (hne : ∀ W : ValuationSubring (Ω F), (∀ c : Kbar K F, (c : Ω F) ∈ W) →
      (∃ a : F, algebraMap F (Ω F) a ∉ W) →
        ∃ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) ∧
          ¬ IsLocalMark f W V) :
    ∃ C : ℕ → MarkedLevel φ f,
      ∀ x : TowerSpace K F (fixedConstantsField K (markGraphSubgroup φ f)), NondegenerateAt x →
        Nonempty (OmissionLevel
          (testedTuples (baseTuples (fixedConstantsField K (markGraphSubgroup φ f)) φ f) C) x) := by
  classical
  set E := fixedConstantsField K (markGraphSubgroup φ f)
  -- Lemma 8.2: descend the curve, the section and the marks to `E`.
  obtain ⟨D⟩ := nonempty_markDescent ci hF hg f hcont hres hab φ hmarks hne
  have hgE : 2 ≤ genus E D.FE := D.genus_eq ▸ hg
  -- The prime of §5 for the descended curve.
  obtain ⟨p, -, hp, hgood⟩ := Standard.exists_isGoodPrime_gt D.curve hgE 0
  have := Fact.mk hp
  obtain ⟨hpg, hsplit, hgr⟩ := id hgood
  -- The tower of the descended section, and the lifts of its marks.
  have habn : ∀ g h n, D.fE (g * h) * (D.fE g * D.fE h)⁻¹ ∈ abelianLevel E D.FE p n :=
    fun g h n ↦ Subgroup.topologicalClosure_mono le_sup_left (D.ab_fE g h)
  obtain ⟨𝒞⟩ := CoverTower.nonempty D.curve D.fE D.continuous_fE D.res_fE p habn
  have hloc := fun (w : HeightOneSpectrum (𝓞 E))
      (_ : ∀ q ∈ (∅ : Finset Nat.Primes), ((q : ℕ) : 𝓞 E) ∉ w.asIdeal) ↦
    𝒞.exists_lift_of_markedPlace (D.marks w).choose_spec.1 w (D.marks w).choose_spec.2.some
  -- Theorem 7.5 at one locus.
  obtain ⟨C, hC⟩ := exists_markedLevels_omissionLevel ci hF hg f hcont hres hab φ hmarks D p
    hgood 𝒞
  refine ⟨C, fun x hx ↦ ?_⟩
  obtain ⟨ℋ, hℋ, hℋ₀, hℋc, hℋG, hom⟩ := hC x hx
  -- Theorem 5.1 for the factors `F_n` of the retained endomorphisms.
  choose Fn a i ha hi hai using 𝒞.exists_factor D.curve D.continuous_fE D.res_fE habn ℋ hℋG
  let σ₀ : E →+* ℂ_[p] := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ_[p]).toRingHom
  obtain ⟨O, u, hlim⟩ := metrotower D.curve D.fE D.continuous_fE D.res_fE p habn 𝒞 ∅ hloc hgE
    hpg (by simp) hsplit (fun σ ↦ (hgr _ _ 𝒞.flat_ηX 𝒞.mono_ηX 𝒞.𝒥X σ).1)
    (fun σ ↦ (hgr _ _ 𝒞.flat_ηX 𝒞.mono_ηX 𝒞.𝒥X σ).2) ℋ hℋ hℋ₀ hℋc hℋG σ₀ Fn a i ha hi hai
  -- A level `b` with `δ_p(F_b/E) > 2 [E : ℚ]`.
  obtain ⟨b, hb⟩ := (hlim.eventually_gt_atTop (2 * Module.finrank ℚ E : ℝ)).exists
  have hdef : (2 * Module.finrank ℚ E : ℤ) < defect p (ofTC (Fn b)) (O b) (u b) := by
    have hq : (1 : ℝ) ≤ (p : ℝ) ^ ((ofTC 𝒞.𝒥X.J).reductionPRank (placeSubring p σ₀) p * b) :=
      one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
    rw [lt_div_iff₀ (by positivity)] at hb
    have h0 : (0 : ℝ) ≤ 2 * Module.finrank ℚ E := by positivity
    have : (2 * Module.finrank ℚ E : ℝ) < defect p (ofTC (Fn b)) (O b) (u b) := by nlinarith
    exact_mod_cast this
  -- (eq:big) for the Weil restriction `B = Res_{E/ℚ} F_b`, and generators of `B(ℚ)`.
  obtain ⟨W⟩ := Weil.nonempty_restriction (k := ℚ) (ofTC (Fn b))
  obtain ⟨O₀⟩ := AV.originChart_nonempty W.abVar
  let u₀ := fun σ : ℚ →+* ℂ_[p] ↦ (EmbCp.exists_logarithm σ O₀).some
  have : Module.Finite ℤ (W.abVar.Point ℚ) := SAV.mordellWeil.fg W.abVar ℚ
  obtain ⟨s, P, hP⟩ := Module.Finite.exists_fin (R := ℤ) (M := W.abVar.Point ℚ)
  let : Algebra (AlgebraicClosure ℚ) (PadicAlgCl p) :=
    (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p).toAlgebra
  have hδ := defect_restriction p (ofTC (Fn b)) W O₀ u₀ (O b) (u b)
  exact hom b (Fn b) (a b) (i b) (ha b) (hi b) (hai b) W P hP _
    (logRankLE_of_defect (k := AlgebraicClosure ℚ) p W.abVar O₀ u₀ P)
    (lt_dim_of_defect (k := AlgebraicClosure ℚ) p W.abVar O₀ u₀ (hδ ▸ hdef))

/-- **The tower over the fixed field of the marked subgroup** (draft §5,
`thm:metrotower`, Proposition 7.2, `prop:generate`, and Lemma 8.2,
`lem:graph`). Descend along the isomorphisms preserving the marks. Over
the fixed field use the product of the conjugate curves. In each exceptional
locus choose a constant coordinate or a graph between distinct coordinates.
For the other loci use generation on the dominant components and the
defect estimate at a sufficiently high level, depending on the locus.
Pull back the pointed levels to the original field and transfer the
logarithm test by norm, trace and projection. Here the space is `TowerSpace` for the fixed
constants, with `baseTuples` and `exceptionalLoci`. -/
theorem exists_tower_with_exceptional_conditions
    (ci : ClassicalInputs) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)
    (hne : ∀ W : ValuationSubring (Ω F), (∀ c : Kbar K F, (c : Ω F) ∈ W) →
      (∃ a : F, algebraMap F (Ω F) a ∉ W) →
        ∃ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) ∧
          ¬ IsLocalMark f W V) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T0Space X)
      (_ : TopologicalSpace.NoetherianSpace X) (_ : QuasiSober X)
      (T : Nat.Primes → Set X) (Exc : Set (Set X)) (C : ℕ → MarkedLevel φ f),
      HasExceptionalConditions φ f T Exc ∧
        ∀ η, closure {η} ∉ Exc → Nonempty (OmissionLevel (testedTuples T C) η) := by
  set E := fixedConstantsField K (markGraphSubgroup φ f)
  obtain ⟨C, hC⟩ :=
    exists_omissionLevels_of_nondegenerate ci hF hg f hcont hres hab φ hmarks hne
  have := isNoetherianRing_towerRing (E := E) hF
  refine ⟨TowerSpace K F E, inferInstance, inferInstance, inferInstance, inferInstance,
    baseTuples E φ f, exceptionalLoci E φ f, C, ?_, fun x hx ↦ hC x
      (nondegenerateAt_of_closure_not_mem hF x hx)⟩
  refine ⟨fun i ↦ i.2.2.choose, fun i ↦ i.2.2.choose_spec.1, Filter.Eventually.of_forall ?_⟩
  intro p hp e he t
  obtain ⟨x, hx⟩ := tuplePoints_nonempty (E := E) t
  exact ⟨x, ⟨e, he, t, hx⟩, fun i hxi ↦ i.2.2.choose_spec.2 p hp e he t x hx hxi⟩

end

end PartI

set_option maxHeartbeats 400000 in
/-- **Tower and generating factors for the nondiagonal marks**, draft §5
(`thm:metrotower`), Proposition 7.2 (`prop:generate`) and Lemma 8.2 (`lem:graph`).
Descend the curve, abelian section and marks along universal graphs to a
terminal field. Use the product of its conjugate curves over the algebraic
closure of the rationals for `X`, with the base tuples at odd split primes.
The exceptional loci are those with a constant coordinate or lying on an
isomorphism graph. A constant mark would be diagonal, and a universal graph
would force a further descent. This gives the point and graph comparisons
over a common field after any finite list of exceptional loci is fixed.

Take the pulled-back pointed levels over the original field. For each
nonexceptional irreducible locus use Proposition 7.2, at a level chosen for
that locus, to obtain generation and the defect bound. Norm, trace to the
terminal field and projection give the linear span condition on the
lifted tuples. This needs further decomposition. -/
theorem exists_generating_tower_of_nonconstant_marks [NumberField K]
    (ci : ClassicalInputs) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)
    (hne : ∀ W : ValuationSubring (Ω F), (∀ c : Kbar K F, (c : Ω F) ∈ W) →
      (∃ a : F, algebraMap F (Ω F) a ∉ W) →
        ∃ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) ∧
          ¬ IsLocalMark f W V) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T0Space X)
      (_ : TopologicalSpace.NoetherianSpace X) (_ : QuasiSober X)
      (T : Nat.Primes → Set X) (Exc : Set (Set X)) (C : ℕ → PartI.MarkedLevel φ f),
      PartI.RealizesExceptions T Exc ∧
        ∀ η, closure {η} ∉ Exc → Nonempty (PartI.OmissionLevel (PartI.testedTuples T C) η) := by
  obtain ⟨X, t, t0, no, qs, T, Exc, C, ⟨D, ha, ht⟩, hlevels⟩ :=
    PartI.exists_tower_with_exceptional_conditions ci hF hg f hcont hres hab φ hmarks hne
  refine ⟨X, t, t0, no, qs, T, Exc, C, ?_, hlevels⟩
  intro S hs
  let j : S → Exc := fun i ↦ ⟨i.val, hs i.property⟩
  obtain ⟨L, kL, nL, gL, A, B, B', hsep, hm⟩ :=
    PartI.exists_marked_maps_of_separated ci hF hg f hcont hres hab φ hmarks (D ∘ j)
      fun i ↦ (D (j i)).separated_of_allowed φ f hne (ha (j i))
  refine ⟨L, kL, nL, gL, A, B, B', hsep, ?_⟩
  filter_upwards [ht, hm] with p hp hmap
  intro ho w hw hsplit
  obtain ⟨e, he, heq⟩ := hmap ho w hw hsplit
  have hmax (v : HeightOneSpectrum (𝓞 K)) :
      ∃ Z : MarkedPlace φ f (SAV.Place.finite v), Z.HasMaximalDomain := by
    obtain ⟨Z⟩ := hmarks.nonempty_markedPlace hF hg v
    exact Z.exists_maximalDomain
  obtain ⟨u⟩ := PartI.exists_markedTuple hF hmax he
  obtain ⟨x, hx, hcond⟩ := hp ho e he u
  exact ⟨x, hx, fun i hi ↦ heq i (u.holds (hcond (j i) hi))⟩

/-- **Point and graph equalities at a split prime**, draft Theorem 7.5 (`thm:cutoff`)
and Lemma 8.2 (`lem:graph`). For the fixed nondiagonal marks, descend the abelian
section and marks while an isomorphism graph holds everywhere. The degree drops
at each step. An everywhere constant coordinate would give a rational point with
these marks. At the final descent take the level of Theorem 7.5, pull it back and
use trace to descend the logarithm condition at the testing prime.

Over a common Galois field `L` use the actual conjugate factors, taking their
sections and marks by restriction from the original field. Take `A` to be the
product of the Jacobians used in the tests. For a point condition compare the
based Abel map with a constant map. For a graph compare the two based Abel maps
after identification by the isomorphism. The maps of each pair land in the same
factor of `A`. Every equality fails at some place. At a testing prime where (6.1)
holds, at least one equality holds at the place of `L` induced by the specified
embedding. -/
theorem exists_point_graph_equalities_of_no_diagonal [NumberField K] (hZP : Inputs.RelativeAbelianZP)
    (ci : ClassicalInputs) (hL : LogBound) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)
    (hnd : ¬ ∃ P : Place K F, P.IsRational ∧
      ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∃ γ : GK K F, HasSameLocalMark f P (γ • V)) :
    ∃ U : OpenSubgroup (Pi1 K F), (∀ g, f g ∈ U) ∧
      (U.toSubgroup ⊓ (pi1Res K F).ker).Normal ∧
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤
        U.toSubgroup ∧
      ∃ (J : SAV.AbVar K) (a : J.Point (Ω F)),
        (∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U →
          J.map (σ.toAlgHom.restrictScalars K) a = a) ∧
        ∃ y : ∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion,
          (∀ w, let v := SAV.Place.finite w
            ∃ Z : MarkedPlace φ f v, PointKummer.reduce J Z.r a = J.toGeom v.Completion (y w)) ∧
          ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
            (A : SAV.AbVar L) (ι : Type) (_ : Finite ι) (B D : ι → PartI.MarkedMap A),
            (∀ i, ∃ w x y, (B i).HasValue w x ∧ (D i).HasValue w y ∧ x ≠ y) ∧
            ∀ᶠ p : Nat.Primes in cofinite, Odd p.val → PartI.JointLogTest J y p.val →
              ∀ j : Kbar L L →+* Qpbar p,
                (∀ a : L, ∃ t : ℚ_[p.val], j (algebraMap L (Kbar L L) a) =
                  algebraMap ℚ_[p.val] (Qpbar p) t) →
                ∃ (w : HeightOneSpectrum (𝓞 L)) (χ : (SAV.Place.finite w).Completion ≃+* ℚ_[p.val]),
                  (∀ a : L, j (algebraMap L (Kbar L L) a) = algebraMap ℚ_[p.val] (Qpbar p)
                    (χ (algebraMap L (SAV.Place.finite w).Completion a))) ∧
                  ∃ i x, (B i).HasValue w x ∧ (D i).HasValue w x := by
  obtain ⟨X, _, _, _, _, T, Exc, C, hex, hlev⟩ :=
    exists_generating_tower_of_nonconstant_marks ci hF hg f hcont hres hab φ hmarks fun _ hw hproper ↦
      exists_not_isLocalMark_of_no_diagonal hF hnd hw hproper
  obtain ⟨n, S, hS, hcut⟩ := PartI.cutoff_of_omission_levels hL hZP
    (PartI.testedTuples T C) Exc hlev
  obtain ⟨L, _, _, hgal, A, B, D, hne, htuple⟩ := hex S hS
  refine ⟨(C n).U, (C n).pointed, (C n).normal, (C n).abelian, (C n).J, (C n).a,
    (C n).fixed, (C n).y, (C n).specializes, L, inferInstance, inferInstance, hgal,
    A, S, inferInstance, B, D, hne, ?_⟩
  filter_upwards [htuple] with p hp
  intro ho hlog j hj
  obtain ⟨w, χ, hχ, hw⟩ := PartI.exists_completion_equiv_of_split_embedding L p j hj
  obtain ⟨x, hx, h⟩ := hp ho w hw ⟨χ⟩
  obtain ⟨V, hV, hxV⟩ := hcut n le_rfl (show x ∈ PartI.testedTuples T C n from ⟨p, ho, hlog, hx⟩)
  exact ⟨w, χ, hχ, ⟨V, hV⟩, h ⟨V, hV⟩ hxV⟩

/-- **Point and graph tests on a high cover**, draft Theorem 7.5 (`thm:cutoff`)
and §8 (`lem:graph`, `lem:avoid`). For a fixed nondiagonal family first descend
the abelian section and marks along any isomorphism graph holding everywhere.
The degree drops at each step. An everywhere constant coordinate would already
give a rational point with these marks.

On the final descent choose the level of Theorem 7.5 and pull it back, with its
canonical Abel map, to `K`. Trace carries (6.1) down at the same split prime.
Thus (6.1) at just this prime forces one of finitely many point or graph equalities.
Over a common Galois field `L` take their based Abel differences, using the product
`A` of the targets. For each equality choose a prime where its integral Kummer
class is nonzero, possible by local Kummer injectivity at a place where it fails.
Where the equality holds, the class is locally a coboundary. Use the
finite-level Kummer comparison and the inverse limit of torsion witnesses. -/
theorem exists_point_graph_tests_of_no_diagonal [NumberField K] (hZP : Inputs.RelativeAbelianZP)
    (ci : ClassicalInputs) (hL : LogBound) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)
    (hnd : ¬ ∃ P : Place K F, P.IsRational ∧
      ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∃ γ : GK K F, HasSameLocalMark f P (γ • V)) :
    ∃ U : OpenSubgroup (Pi1 K F), (∀ g, f g ∈ U) ∧
      (U.toSubgroup ⊓ (pi1Res K F).ker).Normal ∧
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤
        U.toSubgroup ∧
      ∃ (J : SAV.AbVar K) (a : J.Point (Ω F)),
        (∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U →
          J.map (σ.toAlgHom.restrictScalars K) a = a) ∧
        ∃ y : ∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion,
          (∀ w, let v := SAV.Place.finite w
            ∃ Z : MarkedPlace φ f v, PointKummer.reduce J Z.r a = J.toGeom v.Completion (y w)) ∧
          ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
            (A : SAV.AbVar L) (ι : Type) (_ : Finite ι) (C : ι → PartI.TateTest A),
            ∀ᶠ p : Nat.Primes in cofinite, Odd p.val → PartI.JointLogTest J y p.val →
              ∀ j : Kbar L L →+* Qpbar p,
                (∀ a : L, ∃ t : ℚ_[p.val], j (algebraMap L (Kbar L L) a) =
                  algebraMap ℚ_[p.val] (Qpbar p) t) →
                ∃ i, (C i).LocalZero ((integers (Qpbar p)).comap j) := by
  obtain ⟨U, hU, hn, hN, J, a, hfix, y, hy, L, _, _, hgal, A, ι, hfin, B, D, hne, hcut⟩ :=
    exists_point_graph_equalities_of_no_diagonal hZP ci hL hF hg f hcont hres hab φ hmarks hnd
  let e := IsAlgClosure.equiv L (AlgebraicClosure L) (Kbar L L)
  choose C hC using fun i ↦ (B i).exists_tateTest (D i) e (hne i)
  refine ⟨U, hU, hn, hN, J, a, hfix, y, hy, L, inferInstance, inferInstance, hgal, A,
    ι, hfin, C, ?_⟩
  filter_upwards [hcut] with p hp
  intro ho hlog j hj
  obtain ⟨w, χ, hχ, i, x, hx, hx'⟩ := hp ho hlog j hj
  exact ⟨i, hC i w x hx hx' _ (PartI.exists_splitConjugacy w e p.val j χ hχ)⟩

end SplitTests

/-- **Criterion 6.1 at one finite level** (§6, `crit:sc`, `eq:mv`; sufficiency, the proof is
in §8, `sec:joint`), for the local points of Proposition 9.1 (`prop:pairtest`) with
`S₀ = {2}`. Choose `p` as in §5 (`sec:metrotower`) and let `N` be the level given by the
criterion. Let `U` be the arithmetic group of the cover `C_N` pointed by the abelian section
`f`, with geometric deck group `J_X[p^N]`. Let `J = J_N` be its Jacobian and `a` the generic
value of the canonical Abel map `b_N`. A marked place specializes `a` to `b_N(x_{N,v})` for the
local lift `x_{N,v}` through the section. If these specializations `y` pass the simultaneous
logarithm test (6.1) at every odd prime `ℓ`, then the local marks of `f` at the odd places are
diagonal. Apply simultaneous avoidance to the tests from §8. -/
theorem exists_level_diagonal_of_logTests [NumberField K] (hZP : Inputs.RelativeAbelianZP)
    (ci : ClassicalInputs) (hL : LogBound) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f) :
    ∃ U : OpenSubgroup (Pi1 K F), (∀ g, f g ∈ U) ∧
      (U.toSubgroup ⊓ (pi1Res K F).ker).Normal ∧
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤
        U.toSubgroup ∧
      ∃ (J : SAV.AbVar K) (a : J.Point (Ω F)),
        (∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U →
          J.map (σ.toAlgHom.restrictScalars K) a = a) ∧
        ∀ y : ∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion,
          (∀ w, let v := SAV.Place.finite w
            ∃ Z : MarkedPlace φ f v, PointKummer.reduce J Z.r a = J.toGeom v.Completion (y w)) →
          (∀ (ℓ : ℕ) [Fact ℓ.Prime], Odd ℓ → ∀ (d : ℕ)
            (L : (∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion) →+
              (Fin d → ℚ_[ℓ])), (∃ B : ℝ, ∀ x, ‖L x‖ ≤ B) →
            L y ∈ Submodule.span ℚ_[ℓ] (Set.range fun P : J.Point K =>
              L (fun w => J.map (Algebra.ofId K (SAV.Place.finite w).Completion) P))) →
          ∃ P : Place K F, P.IsRational ∧
            ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
              ∃ γ : GK K F, HasSameLocalMark f P (γ • V) := by
  classical
  by_cases hd : ∃ P : Place K F, P.IsRational ∧
      ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∃ γ : GK K F, HasSameLocalMark f P (γ • V)
  · obtain ⟨X, _, _, _⟩ := hF.exists_smoothProjCurve
    obtain ⟨jd⟩ := ci.jacobians K X
    refine ⟨⊤, fun _ ↦ trivial, ?_, le_top, ofTC jd.J, 0, fun _ _ ↦ map_zero _, fun _ _ _ ↦ hd⟩
    change ((⊤ : Subgroup (Pi1 K F)) ⊓ (pi1Res K F).ker).Normal
    rw [top_inf_eq]
    infer_instance
  obtain ⟨U, hU, hn, hN, J, a, hfix, y, hy, L, _, _, _, A, ι, _, C, hC⟩ :=
    exists_point_graph_tests_of_no_diagonal hZP ci hL hF hg f hcont hres hab φ hmarks hd
  refine ⟨U, hU, hn, hN, J, a, hfix, fun y' hy' hspan ↦ ?_⟩
  have he : y = y' := by
    funext w
    obtain ⟨Z, hZ⟩ := hy w
    obtain ⟨Z', hZ'⟩ := hy' w
    exact MarkedPlace.specialization_unique U hU J a hfix w Z Z' _ _ hZ hZ'
  subst y'
  obtain ⟨p, hp, ho, j, hj, havoid⟩ := exists_split_avoiding_tateTests ci A C _ hC
  let : Fact p.val.Prime := ⟨p.property⟩
  have hlog := PartI.jointLogTest_of_boundedSpanTest J y p.val (hspan p.val ho)
  obtain ⟨i, hi⟩ := hp ho hlog j hj
  exact (havoid i hi).elim

/-- **One-level obstruction in Criterion 6.1** (§6, `crit:sc`, `eq:mv`) for the
local points of Proposition 9.1 (`prop:pairtest`). Take the actual base changes in
`hmarks` and the pointed pro-`p` tower of the abelian section. If the odd-place marks
are not diagonal, at the level given by the criterion the canonical Abel map `b_N`
has generic value `a` with specializations `y` on the distinguished sheets. The local
points are available also over 2. At a split testing prime the simultaneous logarithm
vector fails (6.1). Compose the bounded logarithm on the product over this prime with
a separating linear form (`exists_bounded_scalar_of_notMem_log_span`).
This needs further decomposition. -/
theorem exists_log_obstruction_of_no_diagonal [NumberField K] (hZP : Inputs.RelativeAbelianZP)
    (ci : ClassicalInputs) (hL : LogBound) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (hmarks : HasMarkedPlaces φ f)
    (hnd : ¬ ∃ P : Place K F, P.IsRational ∧
      ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∃ γ : GK K F, HasSameLocalMark f P (γ • V)) :
    ∃ U : OpenSubgroup (Pi1 K F), (∀ g, f g ∈ U) ∧
      (U.toSubgroup ⊓ (pi1Res K F).ker).Normal ∧
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ≤
        U.toSubgroup ∧
      ∃ (J : SAV.AbVar K) (a : J.Point (Ω F)),
        (∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ U →
          J.map (σ.toAlgHom.restrictScalars K) a = a) ∧
        ∃ y : ∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion,
          (∀ w, let v := SAV.Place.finite w
            ∃ Z : MarkedPlace φ f v, PointKummer.reduce J Z.r a = J.toGeom v.Completion (y w)) ∧
          ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), Odd ℓ ∧
            ∃ L : (∀ w : HeightOneSpectrum (𝓞 K), J.Point (SAV.Place.finite w).Completion) →+ ℚ_[ℓ],
              (∃ B : ℝ, ∀ x, ‖L x‖ ≤ B) ∧
              (∀ P : J.Point K, L (fun w => J.map (Algebra.ofId K
                (SAV.Place.finite w).Completion) P) = 0) ∧ L y ≠ 0 := by
  obtain ⟨U, hU, hn, hN, J, a, hfix, hcrit⟩ :=
    exists_level_diagonal_of_logTests hZP ci hL hF hg f hcont hres hab φ hmarks
  have hZ (w : HeightOneSpectrum (𝓞 K)) : ∃ (Z : MarkedPlace φ f (SAV.Place.finite w))
      (y : J.Point (SAV.Place.finite w).Completion),
      PointKummer.reduce J Z.r a = J.toGeom (SAV.Place.finite w).Completion y := by
    obtain ⟨Z⟩ := hmarks.nonempty_markedPlace hF hg w
    refine ⟨Z, PointKummer.exists_reduce_eq_toGeom J _ Z.r a fun g ↦ ?_⟩
    obtain ⟨τ, hτ, hτr⟩ := Z.equivariant g
    exact ⟨τ, hfix τ.val (hτ ▸ hU _), hτr⟩
  choose Z y hy using hZ
  refine ⟨U, hU, hn, hN, J, a, hfix, y, fun w ↦ ⟨Z w, hy w⟩, ?_⟩
  by_contra hcon
  refine hnd (hcrit y (fun w ↦ ⟨Z w, hy w⟩) fun ℓ _ hodd d L hb ↦ ?_)
  by_contra hmem
  let δ (P : J.Point K) (w : HeightOneSpectrum (𝓞 K)) :=
    J.map (Algebra.ofId K (SAV.Place.finite w).Completion) P
  rw [show (Set.range fun P ↦ L (δ P)) = L '' Set.range δ from Set.range_comp L δ] at hmem
  obtain ⟨M, hM, hzero, hne⟩ :=
    exists_bounded_scalar_of_notMem_log_span ℓ (Set.range δ) y d L hb hmem
  exact hcon ⟨ℓ, inferInstance, hodd, M, hM, fun P ↦ hzero _ ⟨P, rfl⟩, hne⟩


/-- **Finite-place application of Criterion 6.1** (`crit:sc`, §6) in draft
Proposition 9.1 (`prop:pairtest`). Take the actual base changes in `hmarks`.
On the pro-`p` tower given by `hfinite`, the local point sections fix the
distinguished sheets. Pull the division towers back along the canonical
Abel maps `b_n` and specialize at these lifts to get the finite-place Kummer
representatives. The bounded logarithms over each split testing prime then
satisfy (6.1). Apply the criterion under (L) and abelian Zilber–Pink and
compare with the localizations of the resulting rational point. -/
theorem exists_diagonal_of_finiteCoverTests [NumberField K] (hZP : Inputs.RelativeAbelianZP)
    (ci : ClassicalInputs) (hL : LogBound) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (hmarks : HasLocalMarks f) (hfinite : HasFiniteCoverTests f) :
    ∃ P : Place K F, P.IsRational ∧
      ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∃ γ : GK K F, HasSameLocalMark f P (γ • V) := by
  by_contra hnd
  let φ : AlgebraicClosure K ≃ₐ[K] Kbar K F := IsAlgClosure.equiv K _ _
  obtain ⟨U, hU, hn, hN, J, a, hfix, y, hy, ℓ, hℓ, hodd, L, hb, hdiag, hne⟩ :=
    exists_log_obstruction_of_no_diagonal hZP ci hL hF hg f hcont hres hab φ
      (hmarks.markedPlaces φ) hnd
  let δ (P : J.Point K) (w : HeightOneSpectrum (𝓞 K)) :=
    J.map (Algebra.ofId K (SAV.Place.finite w).Completion) P
  obtain ⟨M, hM, hfail⟩ :=
    exists_one_coordinate_log_notMem_span_of_scalar ℓ (Set.range δ) y L hb
      (by rintro _ ⟨P, rfl⟩; exact hdiag P) hne
  rw [← Set.range_comp] at hfail
  exact hfail (hfinite.span_of_specialization hres U hU hn hN φ J a hfix y hy ℓ hodd 1 M hM)

end SpecializedTests

/-- The diagonal conclusion for the geometrically abelian quotient in draft
Proposition 9.1 (`prop:pairtest`) and Corollary 9.4 (`cor:full`). Use the covers
with finite-place tests, choose a point section and transport the local
conjugators to all prolongations. -/
theorem exists_diagonal_of_pointedLogTests [NumberField K] (hZP : Inputs.RelativeAbelianZP)
    (ci : ClassicalInputs) (hL : LogBound) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (h1 : f 1 = 1)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (hreal : ∀ g, g ^ 2 = 1 → f g ^ 2 = 1)
    (hmarks : HasLocalMarks f) (htests : PassesPointedLogTests f) :
    ∃ P : Place K F, P.IsRational ∧ ∃ t : GaloisSection K F, IsPointSection K F P t ∧
      ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∃ a ∈ (pi1Res K F).ker, ∀ g ∈ decompositionSubgroup K V,
          a * t.toHom g * a⁻¹ * (f g)⁻¹ ∈
            (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  obtain ⟨P, hP, hloc⟩ := exists_diagonal_of_finiteCoverTests hZP ci hL hF hg f hcont hres
    hab hmarks (htests.finite hcont h1 hres hab hreal)
  obtain ⟨t, ht⟩ := exists_pointSection_of_isRational K F hF P hP
  refine ⟨P, hP, t, ht, fun V hV ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hloc V hV
  obtain ⟨b, hb, he⟩ := hγ.exists_conj hP ht
  simpa only [inv_smul_smul] using transport_conjugator f hres hab hb he γ⁻¹

/-- **The local marks are diagonal at the abelian level.** Draft Cor 9.4 (`cor:full`),
first paragraph. The local section theorem gives the marks and the full section supplies
the simultaneous logarithm tests of Prop 9.1 (`prop:pairtest`). Criterion 6.1 (`crit:sc`)
then gives a rational point whose section agrees with `s` at each odd place up to
geometric conjugation and passage to the geometric abelianization. -/
theorem exists_isRational_conj_mul_inv_mem_closure_commutator [NumberField K]
    (oai : OpenAIInputs) (ci : ClassicalInputs) (hL : LogBound) (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (s : GaloisSection K F) :
    ∃ P : Place K F, P.IsRational ∧ ∃ t : GaloisSection K F, IsPointSection K F P t ∧
      ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∃ a ∈ (pi1Res K F).ker, ∀ g ∈ decompositionSubgroup K V,
          a * t.toHom g * a⁻¹ * (s.toHom g)⁻¹ ∈
            (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  refine exists_diagonal_of_pointedLogTests oai.relativeAbelianZP ci hL hF hg s.toHom
    s.toHom.continuous (map_one s.toHom) s.pi1Res_apply ?_ ?_ (s.hasLocalMarks oai)
    s.passesPointedLogTests
  · intro g h
    rw [map_mul, mul_inv_cancel]
    exact one_mem _
  · intro g hg
    rw [← map_pow, hg, map_one]

/-- **Abelian local conjugacy to a rational point is local conjugacy.** Draft Cor 9.4
(`cor:full`), first paragraph: the local section theorem (`OpenAIInputs.pAdicSection`) at one
odd place `v`, with Kummer theory on `J_X(K_v)`. By the comparison
`π₁(X_{K_v}) ≅ π₁(X) ×_{G_K} D_V` (`blueprint/PartI.md`, "Diagonal local marks"), the
restriction of `s` to `D_V` is a section for `X_{K_v}`, so it is induced by a local point
`x_v ∈ X(K_v)`. The restriction of `t` is induced by the rational point `x`. The difference of
the two geometrically abelian sections is the Kummer class of `[x_v] - [x]` in
`H¹(K_v, T̂ J_X)`, and `Δ_X / Δ_X' = T̂ J_X`. The hypothesis says that this class vanishes. The
Kummer map is injective on `J_X(K_v)`, which has an open subgroup isomorphic to `O_v^g`, and the
Abel map is injective in positive genus. Hence `x_v = x`, and the two sections are conjugate
under the geometric group `Δ_X` of `X_{K_v}`. -/
theorem exists_conj_eq_of_conj_mul_inv_mem_closure_commutator [NumberField K]
    (oai : OpenAIInputs) (ci : ClassicalInputs) (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) {P : Place K F} (hP : P.IsRational) {s t : GaloisSection K F}
    (ht : IsPointSection K F P t) {V : ValuationSubring (Kbar K F)}
    (hV : Odd (ringChar (IsLocalRing.ResidueField V))) {a : Pi1 K F}
    (ha : a ∈ (pi1Res K F).ker)
    (h : ∀ g ∈ decompositionSubgroup K V, a * t.toHom g * a⁻¹ * (s.toHom g)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) :
    ∃ b ∈ (pi1Res K F).ker, ∀ g ∈ decompositionSubgroup K V,
      b * t.toHom g * b⁻¹ = s.toHom g := by
  -- For the identity cover the geometric group is all of Δ and the sheet of 1 is fixed.
  let U : OpenNormalSubgroup (Pi1 K F) := { toSubgroup := ⊤, isOpen' := isOpen_univ }
  have hcover := exists_local_cover hF hg hP s ht U hV ⊤
  rw [OpenSubgroup.toSubgroup_top, inf_top_eq, show U.toSubgroup = ⊤ from rfl,
    inf_top_eq] at hcover
  obtain ⟨M, ⟨v, hv⟩, R, -, hR⟩ := hcover
  have hfix (g : GK K F) (_ : g ∈ decompositionSubgroup K V) :
      (1 : Pi1 K F) * t.toHom g * 1⁻¹ ∈ s.pointedSubgroup U := by
    rw [one_mul, inv_one, mul_one]
    have hd : t.toHom g * (s.toHom g)⁻¹ ∈ (pi1Res K F).ker ⊓ U.toSubgroup := by
      refine Subgroup.mem_inf.mpr ⟨?_, Subgroup.mem_top _⟩
      rw [MonoidHom.mem_ker, map_mul, map_inv, t.pi1Res_apply, s.pi1Res_apply, mul_inv_cancel]
    have hs : s.toHom g ∈ s.pointedSubgroup U :=
      le_sup_right (a := (pi1Res K F).ker ⊓ U.toSubgroup) ⟨g, rfl⟩
    have := mul_mem (le_sup_left (b := s.toHom.toMonoidHom.range) hd) hs
    rwa [inv_mul_cancel_right] at this
  obtain ⟨hr, u, hu, hu'⟩ := hR ⟨1, one_mem _, hfix⟩
  simp only [one_mul, inv_one, mul_one] at hu'
  -- The local section theorem gives a point for v. The abelian test identifies it with R.
  obtain ⟨S, ⟨hS, hvS⟩, -⟩ := (oai.pAdicSection M.p M.k M.L M.curve M.genus_ge).1 v
  have he := M.eq_of_conj_mod_commutator hr hS hu hvS ha fun g => by
    rw [hu', hv]
    exact h _ (M.range_γ.le ⟨g, rfl⟩)
  subst S
  have : CharZero M.k := charZero_of_injective_algebraMap (algebraMap ℚ_[M.p] M.k).injective
  obtain ⟨c, hc, hcuv⟩ := hu.exists_conj_of_charZero hr hvS
  refine ⟨M.ι c, M.map_ker.le ⟨c, hc, rfl⟩, fun g hg => ?_⟩
  obtain ⟨x, rfl⟩ := M.range_γ.ge hg
  simpa only [map_mul, map_inv, hu', hv] using congrArg M.ι (hcuv x)

/-- **Diagonal local marks at one prolongation of each place.** Draft Cor 9.4 (`cor:full`),
first paragraph: the local section theorem (`OpenAIInputs.pAdicSection`, with `S₀ = {2}`)
shows that the restriction of `s` to the decomposition group of each odd place is induced by
a local point. Prop 9.1 (`prop:pairtest`), through Criterion 6.1 (`crit:sc`) under (L) and
`T_ℓ Sha = 0`, shows that these local points are the diagonal family of one rational point.
Changing the local path gives a geometric conjugator on the decomposition group of a single
prolongation of each odd place. See `blueprint/PartI.md`, "Diagonal local marks".

This is the goal `exists_isRational_locallyConjugateAtOddPlaces` for one section `t` of the
point and one prolongation `γ V` of each place. The passage to all prolongations is
`GaloisSection.exists_conj_decompositionSubgroup_smul`, and to all sections of the point it is
`IsPointSection.exists_conj`. -/
theorem exists_isRational_locallyConjugateAtSomeProlongation [NumberField K]
    (oai : OpenAIInputs) (ci : ClassicalInputs) (hL : LogBound) (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (s : GaloisSection K F) :
    ∃ P : Place K F, P.IsRational ∧ ∃ t : GaloisSection K F, IsPointSection K F P t ∧
      ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∃ γ : GK K F, ∃ a ∈ (pi1Res K F).ker, ∀ g ∈ decompositionSubgroup K (γ • V),
          a * t.toHom g * a⁻¹ = s.toHom g := by
  obtain ⟨P, hP, t, ht, h⟩ :=
    exists_isRational_conj_mul_inv_mem_closure_commutator oai ci hL hF hg s
  refine ⟨P, hP, t, ht, fun V hV => ⟨1, ?_⟩⟩
  obtain ⟨a, ha, hag⟩ := h V hV
  rw [one_smul]
  exact exists_conj_eq_of_conj_mul_inv_mem_closure_commutator oai ci hF hg hP ht hV ha hag

/-- **Diagonal local marks.** Draft Cor 9.4 (`cor:full`), first paragraph and application
of the local section theorem (`OpenAIInputs.pAdicSection`) with `S₀ = {2}`. Restrict to each
completion via base change of the fundamental group. The full section supplies both
projections in Prop 9.1 (`prop:pairtest`), so Criterion 6.1 (`crit:sc`) under (L) gives a
single rational point inducing all the local marks. Changing paths gives local geometric
conjugacy with any section of this point. This needs further decomposition. -/
theorem exists_isRational_locallyConjugateAtOddPlaces [NumberField K] (oai : OpenAIInputs)
    (ci : ClassicalInputs) (hL : LogBound) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (s : GaloisSection K F) :
    ∃ P : Place K F, P.IsRational ∧ ∀ t : GaloisSection K F, IsPointSection K F P t →
      s.LocallyConjugateAtOddPlaces t := by
  obtain ⟨P, hP, t, ht, h⟩ :=
    exists_isRational_locallyConjugateAtSomeProlongation oai ci hL hF hg s
  have hst : s.LocallyConjugateAtOddPlaces t := by
    intro V hV
    obtain ⟨γ, a, ha, hag⟩ := h V hV
    have := GaloisSection.exists_conj_decompositionSubgroup_smul ha hag γ⁻¹
    rwa [inv_smul_smul] at this
  refine ⟨P, hP, fun t' ht' => ?_⟩
  obtain ⟨c, hc, hct⟩ := ht.exists_conj hP ht'
  exact hst.of_conj hc hct

/-- **Restriction of the sheet classes** in draft Lemma 8.1 (`lem:avoid`), applied to the
pointed cover in Lemma 9.3 (`lem:fibre`). A conjugator at a passing place determines any
rational coboundary because the local action has no nonzero fixed vectors. Failure elsewhere
therefore gives a nonzero rational class at some prime. On the common kernel of the chosen
Tate actions, each class gives a nonzero homomorphism whose kernel has infinite index and
contains every element passing that sheet's test. -/
theorem exists_infiniteIndex_subgroups_of_sheetTests [NumberField K] (ci : ClassicalInputs)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) {P : Place K F} (hP : P.IsRational)
    {s t : GaloisSection K F} (ht : IsPointSection K F P t) (U : OpenNormalSubgroup (Pi1 K F))
    (G' : OpenSubgroup (GK K F))
    (hG' : ∀ a ∈ (pi1Res K F).ker, ∀ g ∈ G', a * t.toHom g * a⁻¹ ∈ s.pointedSubgroup U)
    (A : Set (Pi1 K F)) (hA : A.Finite) (hgeom : ∀ a : A, (a : Pi1 K F) ∈ (pi1Res K F).ker)
    (hpass : ∀ a : A, ∃ V : ValuationSubring (Kbar K F),
      Odd (ringChar (IsLocalRing.ResidueField V)) ∧ s.SheetTest t U G' a V)
    (hfail : ∀ a : A, ∃ V : ValuationSubring (Kbar K F),
      Odd (ringChar (IsLocalRing.ResidueField V)) ∧ ¬ s.SheetTest t U G' a V) :
    ∃ H : Subgroup (GK K F), H ≤ G'.toSubgroup ∧ ∀ a : A, ∃ N : Subgroup H,
      ¬ N.FiniteIndex ∧ ∀ g : H, (g : GK K F) ∈ s.sheetTestSet t U a → g ∈ N := by
  obtain ⟨T, ⟨C⟩, hfixed⟩ := exists_pointedCover_tateComparison ci hF hg s U G'
  let E (a : A) := {g : G' | (g : GK K F) ∈ s.sheetTestSet t U a}
  have hE (a : A) : T.Detected (E a) := by
    let u := (MulAut.conj (a : Pi1 K F)).toMonoidHom.comp
      (t.toHom.toMonoidHom.comp G'.toSubgroup.subtype)
    have ha := hgeom a
    have hδ (g : G') : u g * (s.toHom g)⁻¹ ∈ (pi1Res K F).ker ⊓ U.toSubgroup := by
      change (a : Pi1 K F) * t.toHom g * (a : Pi1 K F)⁻¹ * (s.toHom g)⁻¹ ∈ _
      refine Subgroup.mem_inf.mpr ⟨?_, GaloisSection.conj_mul_inv_mem_of_mem_pointedSubgroup
        ha (hG' a ha g g.property)⟩
      simp only [MonoidHom.mem_ker, map_mul, map_inv, MonoidHom.mem_ker.mp ha,
        t.pi1Res_apply, s.pi1Res_apply, inv_one, one_mul, mul_one, mul_inv_cancel]
    obtain ⟨V, hV, d, hd, htest⟩ := hpass a
    obtain ⟨W, -, hW⟩ := hfail a
    let L := {g : G' | (g : GK K F) ∈ decompositionSubgroup K V}
    refine C.detected u ?_ ?_ hδ L (E a) ⟨d, hd⟩ (hfixed V hV)
      (fun g hg => htest g hg g.property) ?_ (fun _ h => h)
    · exact s.toHom.continuous.comp continuous_subtype_val
    · exact (IsTopologicalGroup.continuous_conj (a : Pi1 K F)).comp
        (t.toHom.continuous.comp continuous_subtype_val)
    · by_contra! hall
      exact hW ⟨d, hd, fun g _ hg => hall ⟨g, hg⟩⟩
  have : Finite A := hA.to_subtype
  have : IsTopologicalGroup G' := inferInstanceAs (IsTopologicalGroup G'.toSubgroup)
  have : CompactSpace G' := isCompact_iff_compactSpace.mp G'.isClosed.isCompact
  obtain ⟨H, hH⟩ := T.exists_subgroups E hE
  -- Identify the common subgroup of G' with its image in the absolute Galois group.
  let e := H.equivMapOfInjective G'.toSubgroup.subtype G'.toSubgroup.subtype_injective
  refine ⟨H.map G'.toSubgroup.subtype, Subgroup.map_subtype_le (H := G'.toSubgroup) H,
    fun a => ?_⟩
  obtain ⟨N, hN, hmem⟩ := hH a
  refine ⟨N.comap e.symm.toMonoidHom, ?_, fun g hg => ?_⟩
  · rw [Subgroup.not_finiteIndex_iff, N.index_comap_of_surjective
      (f := e.symm.toMonoidHom) e.symm.surjective]
    exact Subgroup.not_finiteIndex_iff.mp hN
  · apply hmem (e.symm g)
    change (e (e.symm g) : GK K F) ∈ s.sheetTestSet t U a
    rwa [e.apply_symm_apply]

/-- For the pointwise test of draft Lemma 9.3, project the closed condition on `(g,d)`
along the compact factor of possible conjugators. -/
private theorem GaloisSection.isClosed_sheetTestSet [NumberField K] (s t : GaloisSection K F)
    (U : OpenNormalSubgroup (Pi1 K F)) (a : Pi1 K F) : IsClosed (s.sheetTestSet t U a) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : T2Space (GK K F) := krullTopology_t2
  have : T1Space (GK K F) := T2Space.t1Space
  have hr : Continuous (pi1Res K F) :=
    (QuotientGroup.isQuotientMap_mk (inertiaKernel K F)).continuous_iff.mpr (continuous_res K F)
  let D := (pi1Res K F).ker ⊓ U.toSubgroup
  have hD : IsClosed (D : Set (Pi1 K F)) :=
    ((isClosed_singleton (x := 1)).preimage hr).inter U.toOpenSubgroup.isClosed
  let f (p : GK K F × Pi1 K F) :=
    s.toHom p.1 * (p.2 * (a * t.toHom p.1 * a⁻¹) * p.2⁻¹)⁻¹
  have hf : Continuous f :=
    (s.toHom.continuous.comp continuous_fst).mul ((continuous_snd.mul
      ((continuous_const.mul (t.toHom.continuous.comp continuous_fst)).mul
        continuous_const)).mul continuous_snd.inv).inv
  let C := {p : GK K F × Pi1 K F | p.2 ∈ D ∧
    f p ∈ (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure}
  have hC : IsClosed C := (hD.preimage continuous_snd).inter
    ((Subgroup.isClosed_topologicalClosure _).preimage hf)
  have he : s.sheetTestSet t U a = Prod.fst '' C := by
    ext g
    constructor
    · rintro ⟨d, hd, h⟩
      exact ⟨(g, d), ⟨hd, h⟩, rfl⟩
    · rintro ⟨⟨g, d⟩, ⟨hd, h⟩, rfl⟩
      exact ⟨d, hd, h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace C hC

/-- **One abelian test holds at every odd place** (draft Lemma 9.3, `lem:fibre`: "If no test
held on all the local marks, the proof of Lemma 8.1 for one curve would give a split prime where
none holds"). If at every odd place one of the finitely many tests `y' = y_a` holds, then one of
them holds at every odd place.

Keep representatives for the sheets passing somewhere. The union of their pointwise tests
is closed and contains all of `G'` by density of the odd decomposition groups. If each failed
somewhere, restriction as in draft Lemma 8.1 (`lem:avoid`) would cover a subgroup of `G'`
by finitely many subgroups of infinite index, contradicting Neumann's lemma. -/
theorem exists_forall_conj_mem_closure_commutator [NumberField K] (ci : ClassicalInputs)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) {P : Place K F} (hP : P.IsRational)
    {s t : GaloisSection K F} (ht : IsPointSection K F P t) (U : OpenNormalSubgroup (Pi1 K F))
    (G' : OpenSubgroup (GK K F))
    (hG' : ∀ a ∈ (pi1Res K F).ker, ∀ g ∈ G', a * t.toHom g * a⁻¹ ∈ s.pointedSubgroup U)
    (h : ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
      ∃ a ∈ (pi1Res K F).ker, ∃ d ∈ (pi1Res K F).ker ⊓ U.toSubgroup,
        ∀ g ∈ decompositionSubgroup K V, g ∈ G' →
          s.toHom g * (d * (a * t.toHom g * a⁻¹) * d⁻¹)⁻¹ ∈
            (⁅(pi1Res K F).ker ⊓ U.toSubgroup, (pi1Res K F).ker ⊓ U.toSubgroup⁆ :
              Subgroup (Pi1 K F)).topologicalClosure) :
    ∃ a ∈ (pi1Res K F).ker, ∀ V : ValuationSubring (Kbar K F),
      Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∃ d ∈ (pi1Res K F).ker ⊓ U.toSubgroup, ∀ g ∈ decompositionSubgroup K V, g ∈ G' →
          s.toHom g * (d * (a * t.toHom g * a⁻¹) * d⁻¹)⁻¹ ∈
            (⁅(pi1Res K F).ker ⊓ U.toSubgroup, (pi1Res K F).ker ⊓ U.toSubgroup⁆ :
              Subgroup (Pi1 K F)).topologicalClosure := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  -- Represent just the sheets passing somewhere, using the finite quotient by U.
  let B := {a : Pi1 K F | a ∈ (pi1Res K F).ker ∧ ∃ V : ValuationSubring (Kbar K F),
    Odd (ringChar (IsLocalRing.ResidueField V)) ∧ s.SheetTest t U G' a V}
  let q := QuotientGroup.mk' U.toSubgroup
  have : Finite (Pi1 K F ⧸ U.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ U.toOpenSubgroup.isOpen
  obtain ⟨A, hAB, hA, hq⟩ :=
    (q '' B).toFinite.exists_subset_finite_image_eq (Set.Subset.refl (q '' B))
  have : Finite A := hA.to_subtype
  have hlocal (V : ValuationSubring (Kbar K F))
      (hV : Odd (ringChar (IsLocalRing.ResidueField V))) : ∃ a : A, s.SheetTest t U G' a V := by
    obtain ⟨b, hb, d, hd, htest⟩ := h V hV
    have hqb : q b ∈ q '' A := by
      rw [hq]
      exact ⟨b, ⟨hb, V, hV, d, hd, htest⟩, rfl⟩
    obtain ⟨a, ha, he⟩ := hqb
    have hba : b * a⁻¹ ∈ (pi1Res K F).ker ⊓ U.toSubgroup := by
      rw [← div_eq_mul_inv]
      exact Subgroup.mem_inf.mpr ⟨(pi1Res K F).ker.div_mem hb (hAB ha).1,
        QuotientGroup.eq_iff_div_mem.mp he.symm⟩
    refine ⟨⟨a, ha⟩, d * (b * a⁻¹), mul_mem hd hba, fun g hg hg' => ?_⟩
    have heq : d * (b * a⁻¹) * (a * t.toHom g * a⁻¹) * (d * (b * a⁻¹))⁻¹ =
        d * (b * t.toHom g * b⁻¹) * d⁻¹ := by group
    rw [heq]
    exact htest g hg hg'
  -- A finite union of closed pointwise tests contains the dense intersection with G'.
  have hcover : (G' : Set (GK K F)) ⊆ ⋃ a : A, s.sheetTestSet t U a := by
    refine ((dense_odd_decomposition K (Kbar K F)).open_subset_closure_inter
      G'.isOpen).trans (closure_minimal ?_ (isClosed_iUnion_of_finite fun a =>
        s.isClosed_sheetTestSet t U a))
    rintro g ⟨hg', V, hV, hg⟩
    obtain ⟨a, d, hd, htest⟩ := hlocal V hV
    exact Set.mem_iUnion.mpr ⟨a, d, hd, htest g hg hg'⟩
  by_contra hnone
  have hfail (a : A) : ∃ V : ValuationSubring (Kbar K F),
      Odd (ringChar (IsLocalRing.ResidueField V)) ∧ ¬ s.SheetTest t U G' a V := by
    by_contra! hall
    exact hnone ⟨a, (hAB a.property).1, hall⟩
  obtain ⟨H, hH, hN⟩ := exists_infiniteIndex_subgroups_of_sheetTests ci hF hg hP ht U G' hG'
    A hA (fun a => (hAB a.property).1) (fun a => (hAB a.property).2) hfail
  choose N hindex hmem using hN
  obtain ⟨g, havoid⟩ := PartI.exists_forall_notMem_of_not_finiteIndex N hindex
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hcover (hH g.property))
  exact havoid a (hmem a g ha)

/-- **A local test determines the sheet** (draft Lemma 9.3, `lem:fibre`, the tests `y' = t`;
draft Cor 9.4, `cor:full`, second paragraph). Let `D_V ∩ G'` fix the sheets `a⁻¹ H` and
`b⁻¹ H` over `x`, and suppose the sections `a t a⁻¹` and `b t b⁻¹` of the two lifts agree on
`D_V ∩ G'` modulo `D'`, up to conjugation by `D`. Then the sheets are equal.

`D_V ∩ G'` is the absolute Galois group of a finite extension `L_w` of `K_v`, and the two
sheets are points `y_a, y_b ∈ Y(L_w)` above `x`. The difference of their geometrically abelian
sections is the Kummer class of `[y_b] - [y_a]` in `H¹(L_w, T̂ J_Y)`. The Kummer map is
injective on `J_Y(L_w)`, and the Abel map of `Y` is injective since `Y` has genus at least two
by Hurwitz. So `y_a = y_b`. -/
theorem mul_inv_mem_pointedSubgroup_of_conj_mem_closure_commutator [NumberField K]
    (ci : ClassicalInputs) (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    {P : Place K F} (hP : P.IsRational) {s t : GaloisSection K F} (ht : IsPointSection K F P t)
    (U : OpenNormalSubgroup (Pi1 K F)) {V : ValuationSubring (Kbar K F)}
    (hV : Odd (ringChar (IsLocalRing.ResidueField V))) (G' : OpenSubgroup (GK K F))
    {a b : Pi1 K F} (ha : a ∈ (pi1Res K F).ker) (hb : b ∈ (pi1Res K F).ker)
    (hag : ∀ g ∈ decompositionSubgroup K V, g ∈ G' →
      a * t.toHom g * a⁻¹ ∈ s.pointedSubgroup U)
    (hbg : ∀ g ∈ decompositionSubgroup K V, g ∈ G' →
      b * t.toHom g * b⁻¹ ∈ s.pointedSubgroup U)
    (h : ∃ d ∈ (pi1Res K F).ker ⊓ U.toSubgroup, ∀ g ∈ decompositionSubgroup K V, g ∈ G' →
      b * t.toHom g * b⁻¹ * (d * (a * t.toHom g * a⁻¹) * d⁻¹)⁻¹ ∈
        (⁅(pi1Res K F).ker ⊓ U.toSubgroup, (pi1Res K F).ker ⊓ U.toSubgroup⁆ :
          Subgroup (Pi1 K F)).topologicalClosure) :
    b * a⁻¹ ∈ s.pointedSubgroup U := by
  obtain ⟨M, -, R, hR, hpt⟩ := exists_local_cover hF hg hP s ht U hV G'
  let B := decompositionSubgroup K V ⊓ G'.toSubgroup
  let x : t.FixedSheet B (s.pointedSubgroup U) := ⟨a, ha, fun g hg => hag g hg.1 hg.2⟩
  let y : t.FixedSheet B (s.pointedSubgroup U) := ⟨b, hb, fun g hg => hbg g hg.1 hg.2⟩
  obtain ⟨hx, u, hu, hu'⟩ := hpt x
  obtain ⟨hy, v, hv, hv'⟩ := hpt y
  obtain ⟨d, hd, hdg⟩ := h
  refine hR x y (M.eq_of_conj_mod_commutator hx hy hu hv hd fun g => ?_)
  rw [hu', hv']
  have hγ : M.γ g ∈ B := M.range_γ.le ⟨g, rfl⟩
  have hi := inv_mem (hdg _ hγ.1 hγ.2)
  rw [mul_inv_rev, inv_inv] at hi
  exact hi

/-- **The fixed sheet at the odd places** (draft Lemma 9.3, `lem:fibre`, first part of the
proof). Let `Y` be the cover pointed by `s` with group `H = s.pointedSubgroup U`, and `x` the
point of the rational place `P`, with path given by `t`. The sheets of `Y` over `x` are the
cosets `a⁻¹ H` with `a` geometric, and `a⁻¹ H` is fixed by a subgroup `D` of `G_K` exactly
when `a t(g) a⁻¹ ∈ H` for `g ∈ D`. At an odd place, the local conjugator of `hloc` gives the
fixed sheet `b⁻¹ H` of a local lift `y_v` inducing the restriction of `s` on `Y`
(draft Cor 9.4, `cor:full`, second paragraph). By the Abel embedding of `Y` and Lemma 8.1
(`lem:avoid`), one geometric point of the fibre equals `y_v` at every odd place, so its
sheet is fixed by every decomposition group at an odd place.

The draft then descends this point to `K`; here that step is
`eq_top_of_decompositionSubgroup_le`. -/
theorem exists_fixedSheet_at_oddPlaces [NumberField K] (ci : ClassicalInputs)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) {P : Place K F} (hP : P.IsRational)
    {s t : GaloisSection K F} (ht : IsPointSection K F P t)
    (hloc : s.LocallyConjugateAtOddPlaces t) (U : OpenNormalSubgroup (Pi1 K F)) :
    ∃ a ∈ (pi1Res K F).ker, ∀ V : ValuationSubring (Kbar K F),
      Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∀ g ∈ decompositionSubgroup K V, a * t.toHom g * a⁻¹ ∈ s.pointedSubgroup U := by
  have hsH (g : GK K F) : s.toHom g ∈ s.pointedSubgroup U :=
    le_sup_right (a := (pi1Res K F).ker ⊓ U.toSubgroup) ⟨g, rfl⟩
  -- an open subgroup fixing every sheet over the point
  let G' : OpenSubgroup (GK K F) :=
    U.toOpenSubgroup.comap t.toHom.toMonoidHom t.toHom.continuous ⊓
      U.toOpenSubgroup.comap s.toHom.toMonoidHom s.toHom.continuous
  have hG' : ∀ a ∈ (pi1Res K F).ker, ∀ g ∈ G', a * t.toHom g * a⁻¹ ∈ s.pointedSubgroup U := by
    intro a ha g hg
    obtain ⟨htg, hsg⟩ := hg
    change t.toHom g ∈ U at htg
    change s.toHom g ∈ U at hsg
    have hx : a * t.toHom g * a⁻¹ * (s.toHom g)⁻¹ ∈ (pi1Res K F).ker ⊓ U.toSubgroup := by
      refine Subgroup.mem_inf.mpr ⟨?_,
        Subgroup.mul_mem _ (U.isNormal'.conj_mem _ htg a) (Subgroup.inv_mem _ hsg)⟩
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
        MonoidHom.mem_ker.mp ha, t.pi1Res_apply, s.pi1Res_apply]
      group
    have := mul_mem (le_sup_left (b := s.toHom.toMonoidHom.range) hx) (hsH g)
    rwa [inv_mul_cancel_right] at this
  -- at each odd place the sheet of the local conjugator passes the test
  obtain ⟨a, ha, hcob⟩ := exists_forall_conj_mem_closure_commutator ci hF hg hP ht U G' hG'
    fun V hV => by
      obtain ⟨b, hb, hbg⟩ := hloc V hV
      refine ⟨b, hb, 1, one_mem _, fun g hg _ => ?_⟩
      rw [one_mul, inv_one, mul_one, hbg g hg, mul_inv_cancel]
      exact one_mem _
  refine ⟨a, ha, fun V hV x hx => ?_⟩
  obtain ⟨b, hb, hbg⟩ := hloc V hV
  obtain ⟨d, hd, hdg⟩ := hcob V hV
  have hba : b * a⁻¹ ∈ s.pointedSubgroup U :=
    mul_inv_mem_pointedSubgroup_of_conj_mem_closure_commutator ci hF hg hP ht U hV G' ha hb
      (fun g _ hg' => hG' a ha g hg') (fun g hg _ => by rw [hbg g hg]; exact hsH g)
      ⟨d, hd, fun g hg hg' => by rw [hbg g hg]; exact hdg g hg hg'⟩
  have he : a * t.toHom x * a⁻¹ = (b * a⁻¹)⁻¹ * (b * t.toHom x * b⁻¹) * (b * a⁻¹) := by group
  rw [he, hbg x hx]
  exact mul_mem (mul_mem (inv_mem hba) (hsH x)) hba

section OddPlaces

open IsLocalRing Polynomial
open scoped _root_.NumberField

private theorem natCast_residue_eq_zero_iff {L : Type*} [Field L] (V : ValuationSubring L) (n : ℕ) :
    (n : ResidueField V) = 0 ↔ V.valuation (n : L) < 1 := by
  rw [← map_natCast (residue V), residue_eq_zero_iff, valuation_lt_one_iff]
  simp

private theorem ringChar_residueField_smul {L G : Type*} [Field L] [Group G] [MulSemiringAction G L]
    (g : G) (V : ValuationSubring L) :
    ringChar (ResidueField (g • V : ValuationSubring L)) = ringChar (ResidueField V) := by
  have : CharP (ResidueField (g • V : ValuationSubring L)) (ringChar (ResidueField V)) :=
    ⟨fun n => by
    rw [natCast_residue_eq_zero_iff, smul_valuation_lt_one_iff,
      show g⁻¹ • (n : L) = n from map_natCast (MulSemiringAction.toRingHom G L g⁻¹) n,
      ← natCast_residue_eq_zero_iff, ringChar.spec]⟩
  exact ringChar.eq _ _

/-- A prime `Q` of a domain `R ⊆ L` is the center of a valuation subring of `L`. -/
private theorem exists_valuationSubring_center {R L : Type*} [CommRing R] [IsDomain R] [Field L]
    (ι : R →+* L) (hι : Function.Injective ι) (Q : Ideal R) [Q.IsPrime] :
    ∃ V : ValuationSubring L, (∀ y, ι y ∈ V) ∧ ∀ y, V.valuation (ι y) < 1 ↔ y ∈ Q := by
  exact PartI.exists_valuationSubring_center ι hι Q

/-- A valuation subring centered at a nonzero prime not containing `2` has odd residue
characteristic. -/
private theorem odd_ringChar_of_center {R L : Type*} [CommRing R] [Field L] (ι : R →+* L)
    (V : ValuationSubring L) (Q : Ideal R) (hQ : ∀ y, V.valuation (ι y) < 1 ↔ y ∈ Q)
    {m : ℕ} (hm : m ≠ 0) (hmQ : (m : R) ∈ Q) (h2 : (2 : R) ∉ Q) :
    Odd (ringChar (ResidueField V)) := by
  have hm' : (m : ResidueField V) = 0 := by
    rw [natCast_residue_eq_zero_iff, ← map_natCast ι, hQ]
    exact hmQ
  have h2' : ((2 : ℕ) : ResidueField V) ≠ 0 := by
    rw [Ne, natCast_residue_eq_zero_iff, ← map_natCast ι, hQ]
    exact_mod_cast h2
  have hp0 : ringChar (ResidueField V) ≠ 0 := fun h => hm (by
    have := (ringChar.spec (ResidueField V) m).mp hm'
    rwa [h, zero_dvd_iff] at this)
  have hp : (ringChar (ResidueField V)).Prime :=
    (CharP.char_is_prime_or_zero (ResidueField V) _).resolve_right hp0
  refine hp.odd_of_ne_two fun h => h2' ?_
  rw [ringChar.spec, h]

/-- For `x ∈ K̄`, the map `σ ↦ σ x` on `G_K` is locally constant. -/
private theorem isLocallyConstant_apply_Kbar (x : Kbar K F) :
    IsLocallyConstant fun σ : GK K F => σ x := by
  have : Algebra.IsIntegral K (Kbar K F) := Algebra.IsAlgebraic.isIntegral
  refine IsLocallyConstant.iff_isOpen_fiber.mpr fun y => isOpen_iff_forall_mem_open.mpr ?_
  intro σ hσ
  refine ⟨(σ⁻¹ * ·) ⁻¹' MulAction.stabilizer (GK K F) x, ?_,
    (stabilizer_isOpen_of_isIntegral x).preimage (continuous_const.mul continuous_id), ?_⟩
  · intro τ hτ
    have hτ' : (σ⁻¹ * τ) x = x := hτ
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hσ ⊢
    calc τ x = σ ((σ⁻¹ * τ) x) := by
          rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
      _ = y := by rw [hτ', hσ]
  · change σ⁻¹ * σ ∈ MulAction.stabilizer _ x
    rw [inv_mul_cancel]
    exact one_mem _

/-- **Odd primes of a finite Galois subextension have trivial decomposition groups.** Let
`E ⊆ K̄` be finite Galois over `K` such that `Gal(K̄/E)` contains the decomposition group of
every place of `K̄` of odd residue characteristic. Then an element of `Gal(E/K)` fixing a
nonzero prime `Q` of `𝓞 E` with `2 ∉ Q` is trivial. Extend `Q` to a place `V` of `K̄`, lift
the element to `G_K`, and correct the lift by `Gal(K̄/E)` so that it fixes the center of `V`
on the ring of elements integral at every place
(`Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`). It then fixes `V`
(`le_of_forall_valuation_lt_one_iff`), so it lies in `Gal(K̄/E)`. -/
private theorem eq_one_of_smul_eq [NumberField K] {E : IntermediateField K (Kbar K F)}
    [FiniteDimensional K E] [IsGalois K E]
    (hD : ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (ResidueField V)) →
      decompositionSubgroup K V ≤ E.fixingSubgroup)
    (Q : Ideal (𝓞 E)) [Q.IsPrime] (hQ0 : Q ≠ ⊥) (h2 : (2 : 𝓞 E) ∉ Q) (σ : Gal(E/K))
    (hσ : σ • Q = Q) : σ = 1 := by
  classical
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have : CharZero (Kbar K F) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : Algebra.IsAlgebraic ℚ (Kbar K F) := Algebra.IsAlgebraic.trans ℚ K (Kbar K F)
  have : NumberField E := NumberField.of_module_finite K E
  let ι : 𝓞 E →+* Kbar K F := E.val.toRingHom.comp (algebraMap (𝓞 E) E)
  have hι : Function.Injective ι := E.val.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 E) E)
  obtain ⟨V, -, hVQ⟩ := exists_valuationSubring_center ι hι Q
  have hodd := odd_ringChar_of_center ι V Q hVQ
    (fun h => hQ0 (Ideal.absNorm_eq_zero_iff.mp h)) (Ideal.absNorm_mem Q) h2
  set τ₀ : GK K F := σ.liftNormal (Kbar K F)
  have hτ₀ : ∀ e : E, τ₀ (e : Kbar K F) = (σ e : Kbar K F) := fun e =>
    AlgEquiv.liftNormal_commutes σ (Kbar K F) e
  have hτ₀' : ∀ e : E, τ₀⁻¹ (e : Kbar K F) = (σ⁻¹ e : Kbar K F) := fun e => by
    rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, hτ₀, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  -- the profinite group `Gal(K̄/E)` acting on the integral elements
  set H := E.fixingSubgroup
  set B := allIntegers (Kbar K F)
  let A : Subring B := E.toSubalgebra.toSubring.comap B.subtype
  have : CompactSpace H :=
    isCompact_iff_compactSpace.mp (InfiniteGalois.fixingSubgroup_isClosed E).isCompact
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul H B := ⟨continuous_prod_of_discrete_right.mpr fun b =>
    (IsLocallyConstant.desc (fun g : H => g • b) Subtype.val
      ((isLocallyConstant_apply_Kbar (b : Kbar K F)).comp_continuous continuous_subtype_val)
      Subtype.val_injective).continuous⟩
  have hfix : ∀ g : H, ∀ x ∈ E, (g : GK K F) x = x := fun g =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp g.2
  have : SMulCommClass H A B := ⟨fun g a b => Subtype.ext <| by
    change (g : GK K F) ((a : Kbar K F) * b) = (a : Kbar K F) * (g : GK K F) b
    rw [map_mul, hfix g ((a : B) : Kbar K F) a.2]⟩
  have : Algebra.IsInvariant A B H := ⟨fun b hb => by
    have hbE : (b : Kbar K F) ∈ E := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup E]
      exact fun g => congrArg Subtype.val (hb g)
    exact ⟨⟨b, hbE⟩, rfl⟩⟩
  -- the centers of `V` and `τ₀ • V` on `B` lie over the same prime of `A`
  have hunder : (centerIdeal (τ₀ • V)).under A = (centerIdeal V).under A := by
    ext a
    rw [Ideal.under_def, Ideal.mem_comap, Ideal.under_def, Ideal.mem_comap, mem_centerIdeal,
      mem_centerIdeal, smul_valuation_lt_one_iff]
    have haE : ((a : B) : Kbar K F) ∈ E := a.2
    let y : 𝓞 E := ⟨⟨_, haE⟩, (isIntegral_algHom_iff E.val.toRingHom.toIntAlgHom E.val.injective).mp
      (isIntegral_of_mem_allIntegers (a : B).2)⟩
    have hy : ι y = ((a : B) : Kbar K F) := rfl
    have hy' : τ₀⁻¹ • ((a : B) : Kbar K F) = ι (σ⁻¹ • y) := hτ₀' ⟨_, haE⟩
    change V.valuation (τ₀⁻¹ • ((a : B) : Kbar K F)) < 1 ↔ V.valuation ((a : B) : Kbar K F) < 1
    rw [hy', ← hy, hVQ, hVQ, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hσ]
  obtain ⟨h, hh⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A)
    (G := H) (centerIdeal (τ₀ • V)) (centerIdeal V) hunder
  set τ : GK K F := (h : GK K F) * τ₀
  have hc : ∀ b : Kbar K F, (∀ U : ValuationSubring (Kbar K F), b ∈ U) →
      (V.valuation b < 1 ↔ (τ • V).valuation b < 1) := by
    intro b hb
    rw [mul_smul, smul_valuation_lt_one_iff]
    have h1 := mem_centerIdeal V ⟨b, hb⟩
    have h2 := mem_centerIdeal (τ₀ • V) (h⁻¹ • ⟨b, hb⟩)
    rw [hh, Ideal.mem_pointwise_smul_iff_inv_smul_mem] at h1
    rw [← h1, h2]
    rfl
  have hτV : τ • V = V := le_antisymm
    (le_of_forall_valuation_lt_one_iff fun b hb => (hc b hb).symm)
    (le_of_forall_valuation_lt_one_iff hc)
  have hτH : τ ∈ H := hD V hodd hτV
  refine AlgEquiv.ext fun e => Subtype.ext ?_
  have h1 := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτH e e.2
  change (h : GK K F) (τ₀ e) = e at h1
  rw [hτ₀, hfix h _ (σ e).2] at h1
  exact h1

/-- Decomposition groups of the odd places lie in the normal core: the conjugate of `D_V` by
`b` is `D_{b V}`, and `b V` again has odd residue characteristic. -/
private theorem decompositionSubgroup_le_normalCore {S : Subgroup (GK K F)}
    (h : ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
      decompositionSubgroup K V ≤ S)
    (V : ValuationSubring (Kbar K F)) (hV : Odd (ringChar (IsLocalRing.ResidueField V))) :
    decompositionSubgroup K V ≤ S.normalCore := fun g hg b => by
  refine h (b • V) (by rwa [ringChar_residueField_smul]) ?_
  change (b * g * b⁻¹) • (b • V) = b • V
  rw [smul_smul, inv_mul_cancel_right, mul_smul, MulAction.mem_stabilizer_iff.mp hg]

end OddPlaces

/-- **Decomposition groups at the odd places generate `G_K`.** An open subgroup of `G_K`
containing the decomposition group of every place of `K̄` of odd residue characteristic is
everything. Its fixed field `M` is finite over `K`, and the Galois closure of `M` is split
completely at every odd place of `K`; by the Chebotarev density theorem it is `K`. This
replaces the descent in the last two sentences of the proof of Lemma 9.3 (`lem:fibre`); the
draft uses the Chebotarev theorem in the proof of Lemma 8.1 (`lem:avoid`). -/
theorem eq_top_of_decompositionSubgroup_le [NumberField K] {S : Subgroup (GK K F)}
    (hS : IsOpen (S : Set (GK K F)))
    (h : ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
      decompositionSubgroup K V ≤ S) : S = ⊤ := by
  classical
  -- the normal core `N` of `S` is open; its fixed field `E` is finite Galois over `K`
  have : Finite (GK K F ⧸ S) := Subgroup.quotient_finite_of_isOpen S hS
  have : S.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  set N := S.normalCore
  have hNc : IsClosed (N : Set (GK K F)) :=
    S.normalCore_isClosed (Subgroup.isClosed_of_isOpen S hS)
  have hNo : IsOpen (N : Set (GK K F)) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ hNc
  set E := IntermediateField.fixedField N
  have hEN : E.fixingSubgroup = N := InfiniteGalois.fixingSubgroup_fixedField ⟨N, hNc⟩
  have : FiniteDimensional K E :=
    (InfiniteGalois.isOpen_iff_finite E).mp (by rw [hEN]; exact hNo)
  have : IsGalois K E :=
    (InfiniteGalois.normal_iff_isGalois E).mp (by rw [hEN]; infer_instance)
  have : NumberField E := NumberField.of_module_finite K E
  have hD : ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
      decompositionSubgroup K V ≤ E.fixingSubgroup := fun V hV =>
    hEN ▸ decompositionSubgroup_le_normalCore h V hV
  -- every odd prime of `E` splits completely, so `E = K`
  have h1 : Module.finrank K E = 1 :=
    NumberField.finrank_eq_one_of_stabilizer_trivial fun Q hQ hQ0 h2 σ hσ =>
      eq_one_of_smul_eq hD Q hQ0 h2 σ hσ
  have hE : E = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1
  rw [_root_.eq_top_iff]
  calc ⊤ = E.fixingSubgroup := by rw [hE, IntermediateField.fixingSubgroup_bot]
    _ = N := hEN
    _ ≤ S := S.normalCore_le

/-- **A fixed sheet on one pointed cover.** Draft Cor 9.4 (`cor:full`), full group case.
For `H = s.pointedSubgroup U`, a local conjugator `b` gives a fixed sheet `b⁻¹H` over the
point. Lifting the path identifies the local section on the cover. Apply Lemma 9.3
(`lem:fibre`) to the geometrically abelian section on that cover to obtain a rational
sheet `a⁻¹H`. This needs further decomposition. -/
theorem exists_fixedSheet_of_locallyConjugateAtOddPlaces [NumberField K] (ci : ClassicalInputs)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) {P : Place K F} (hP : P.IsRational)
    {s t : GaloisSection K F} (ht : IsPointSection K F P t)
    (hloc : s.LocallyConjugateAtOddPlaces t) (U : OpenNormalSubgroup (Pi1 K F)) :
    ∃ a ∈ (pi1Res K F).ker, ∀ g, a * t.toHom g * a⁻¹ ∈ s.pointedSubgroup U := by
  obtain ⟨a, ha, hV⟩ := exists_fixedSheet_at_oddPlaces ci hF hg hP ht hloc U
  let S : Subgroup (GK K F) := (s.pointedSubgroup U).comap
    ((MulAut.conj a).toMonoidHom.comp t.toHom.toMonoidHom)
  have hmem : ∀ g, g ∈ S ↔ a * t.toHom g * a⁻¹ ∈ s.pointedSubgroup U := fun _ => Iff.rfl
  let T : OpenSubgroup (GK K F) :=
    U.toOpenSubgroup.comap t.toHom.toMonoidHom t.toHom.continuous ⊓
      U.toOpenSubgroup.comap s.toHom.toMonoidHom s.toHom.continuous
  have hTS : (T : Subgroup (GK K F)) ≤ S := by
    intro g hg
    obtain ⟨htg, hsg⟩ := hg
    change t.toHom g ∈ U at htg
    change s.toHom g ∈ U at hsg
    rw [hmem]
    have hx : a * t.toHom g * a⁻¹ * (s.toHom g)⁻¹ ∈ (pi1Res K F).ker ⊓ U.toSubgroup := by
      refine Subgroup.mem_inf.mpr ⟨?_,
        Subgroup.mul_mem _ (U.isNormal'.conj_mem _ htg a) (Subgroup.inv_mem _ hsg)⟩
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
        MonoidHom.mem_ker.mp ha, t.pi1Res_apply, s.pi1Res_apply]
      group
    have hs : s.toHom g ∈ s.pointedSubgroup U :=
      le_sup_right (a := (pi1Res K F).ker ⊓ U.toSubgroup) ⟨g, rfl⟩
    have := mul_mem (le_sup_left (b := s.toHom.toMonoidHom.range) hx) hs
    rwa [inv_mul_cancel_right] at this
  have hStop : S = ⊤ := eq_top_of_decompositionSubgroup_le
    (Subgroup.isOpen_mono hTS T.isOpen) fun V hodd g hg => (hmem g).mpr (hV V hodd g hg)
  exact ⟨a, ha, fun g => (hmem g).mp (hStop ▸ Subgroup.mem_top g)⟩

private theorem eq_one_of_mem_openNormalSubgroups_quotient {A : Type} [Group A]
    [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [TotallyDisconnectedSpace A]
    {N : Subgroup A} [N.Normal] (hN : IsClosed (N : Set A)) {x : A ⧸ N}
    (hx : ∀ U : OpenNormalSubgroup (A ⧸ N), x ∈ U) : x = 1 := by
  by_contra h
  have : T1Space (A ⧸ N) := QuotientGroup.t1Space_iff.mpr hN
  let q := QuotientGroup.mk' N
  have hq : Continuous q := QuotientGroup.continuous_mk
  have hopen : IsOpen (q ⁻¹' {x}ᶜ) := isClosed_singleton.isOpen_compl.preimage hq
  have hone : 1 ∈ q ⁻¹' {x}ᶜ := by
    rw [Set.mem_preimage, map_one]
    exact Ne.symm h
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen hone
  let U : OpenNormalSubgroup (A ⧸ N) :=
    { toSubgroup := V.toSubgroup.map q
      isOpen' := QuotientGroup.isOpenMap_coe _ V.toOpenSubgroup.isOpen
      isNormal' := V.isNormal'.map q (QuotientGroup.mk'_surjective N) }
  obtain ⟨y, hy, he⟩ := hx U
  exact hV hy he

/-- **Compactness in draft Cor 9.4** (`cor:full`). Simultaneous conjugacy modulo each
open normal subgroup gives one geometric conjugator for the two sections. -/
theorem GaloisSection.exists_conjugator_of_forall_openNormalSubgroup [NumberField K]
    {s t : GaloisSection K F} (h : ∀ U : OpenNormalSubgroup (Pi1 K F),
      ∃ a ∈ (pi1Res K F).ker, ∀ g, a * t.toHom g * a⁻¹ * (s.toHom g)⁻¹ ∈ U) :
    ∃ a ∈ (pi1Res K F).ker, ∀ g, a * t.toHom g * a⁻¹ = s.toHom g := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : T2Space (GK K F) := krullTopology_t2
  have : T1Space (GK K F) := T2Space.t1Space
  have hr : Continuous (pi1Res K F) :=
    (QuotientGroup.isQuotientMap_mk (inertiaKernel K F)).continuous_iff.mpr (continuous_res K F)
  let C (U : OpenNormalSubgroup (Pi1 K F)) : Set (Pi1 K F) :=
    {a | a ∈ (pi1Res K F).ker ∧ ∀ g, a * t.toHom g * a⁻¹ * (s.toHom g)⁻¹ ∈ U}
  have hclosed (U) : IsClosed (C U) := by
    simp only [C, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ((isClosed_singleton (x := 1)).preimage hr) (isClosed_iInter fun g => ?_)
    have hc : Continuous fun a : Pi1 K F => a * t.toHom g * a⁻¹ * (s.toHom g)⁻¹ :=
      ((continuous_id.mul continuous_const).mul continuous_id.inv).mul continuous_const
    exact U.toOpenSubgroup.isClosed.preimage hc
  have hdir : Directed (· ⊇ ·) C := fun U V =>
    ⟨U ⊓ V, fun _ ha => ⟨ha.1, fun g => (ha.2 g).1⟩, fun _ ha => ⟨ha.1, fun g => (ha.2 g).2⟩⟩
  let top : OpenNormalSubgroup (Pi1 K F) := { toSubgroup := ⊤, isOpen' := isOpen_univ }
  have : Nonempty (OpenNormalSubgroup (Pi1 K F)) := ⟨top⟩
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hdir h (fun U => (hclosed U).isCompact) hclosed
  refine ⟨a, (Set.mem_iInter.mp ha top).1, fun g => mul_inv_eq_one.mp ?_⟩
  exact eq_one_of_mem_openNormalSubgroups_quotient (N := inertiaKernel K F)
    (Subgroup.isClosed_topologicalClosure _) fun U => (Set.mem_iInter.mp ha U).2 g

end Surjectivity

/-- **Surjectivity of the point map** (the heart of Part I). Every Galois section is a point
section of some rational place. Draft Cor 9.4 (`cor:full`) for the full group: the local
section theorem (`OpenAIInputs.pAdicSection`) shows that the section is induced by local points
at the places away from `S₀ = {2}`; Prop 9.1 (`prop:pairtest`), through Criterion 6.1
(`crit:sc`) and hence (L), shows that this family of local points is the diagonal family of a
rational point `x`; Lemma 9.3 (`lem:fibre`) on characteristic covers and compactness give that
the section is the point section of `x`. -/
theorem exists_isRational_pointSection (oai : OpenAIInputs) (ci : ClassicalInputs)
    (hL : LogBound) (K : Type) [Field K] [NumberField K] (F : Type) [Field F] [Algebra K F]
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (s : GaloisSection K F) :
    ∃ P : Place K F, P.IsRational ∧ IsPointSection K F P s := by
  obtain ⟨P, hP, hlocal⟩ := exists_isRational_locallyConjugateAtOddPlaces oai ci hL hF hg s
  obtain ⟨t, ht⟩ := exists_pointSection K F hP
  have hsheet := exists_fixedSheet_of_locallyConjugateAtOddPlaces ci hF hg hP ht (hlocal t ht)
  refine ⟨P, hP, ?_⟩
  obtain ⟨a, _, ha⟩ := GaloisSection.exists_conjugator_of_forall_openNormalSubgroup
      (s := s) (t := t) fun U => by
    obtain ⟨b, hb, hbg⟩ := hsheet U
    exact ⟨b, hb, fun g => GaloisSection.conj_mul_inv_mem_of_mem_pointedSubgroup hb (hbg g)⟩
  exact ht.of_conjugate ha

/-- Part I of the draft: the section conjecture over number fields follows from (L) and the
openai/math and standard inputs. -/
theorem section_conjecture_of_logBound (oai : OpenAIInputs) (ci : ClassicalInputs) (hL : LogBound)
    (K : Type) [Field K] [NumberField K] (F : Type) [Field F] [Algebra K F]
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) : SectionConjectureFor K F := by
  refine ⟨fun s => ?_, fun P hP => exists_pointSection_of_isRational K F hF P hP⟩
  obtain ⟨P, hP, hsP⟩ := exists_isRational_pointSection oai ci hL K F hF hg s
  exact ⟨P, ⟨hP, hsP⟩, fun Q ⟨hQ, hsQ⟩ =>
    (pointSection_injective ci K F hF hg s P Q hP hQ hsP hsQ).symm⟩

end SectionConjecture
