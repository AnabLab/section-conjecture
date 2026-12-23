import SectionConjecture.Inputs.OpenAI
import SectionConjecture.Inputs.Classical
import SectionConjecture.LogBound.Statement
import SectionConjecture.PartI.PointKummer
import SectionConjecture.PartI.PointSection
import SectionConjecture.Standard.MordellWeil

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
(`exists_sub_nsmul_mem_principals_of_isPointSection`), which is finitely generated
(`Divisor.fg_pic0`), so `P - Q` is principal. In positive genus this forces `P = Q`
(`Place.eq_of_ord_eq_single_sub_single`). -/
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
    (Divisor.fg_pic0 K F hF) hD fun N hN =>
      exists_sub_nsmul_mem_principals_of_isPointSection hF s hP hQ hsP hsQ N hN
  -- A function with divisor `P - Q` forces `P = Q` in positive genus.
  refine Place.eq_of_ord_eq_single_sub_single hF (by omega) hQ (u := u) fun R => ?_
  rw [← hu, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [eq_comm]

section Surjectivity

open ValuationSubring
open scoped Pointwise

variable (K F : Type) [Field K] [Field F] [Algebra K F]

/-- Restriction to the constants on the arithmetic fundamental group. Its kernel is the
geometric fundamental group. -/
noncomputable def pi1Res : Pi1 K F →* GK K F :=
  QuotientGroup.lift (inertiaKernel K F) (res K F) inertiaKernel_le_ker_res

variable {K F}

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
theorem exists_smul_eq_of_liesOver [NumberField K] {P : Place K F}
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

/-- **Point sections of a rational place form one `Δ_X`-conjugacy class.** The places of `Ω`
over `P` are conjugate, the conjugating element can be taken to act trivially on `K̄`
(`exists_mem_decompositionSubgroup_res_eq`), and a section with values in the image of a
decomposition group is unique, since its kernel on `K̄` lies in the inertia kernel
(`mem_inertiaKernel_of_res_eq_one`). Draft §1, definition of the point map. -/
theorem IsPointSection.exists_conj [NumberField K] {P : Place K F} (hP : P.IsRational)
    {t t' : GaloisSection K F} (ht : IsPointSection K F P t) (ht' : IsPointSection K F P t') :
    ∃ c ∈ (pi1Res K F).ker, ∀ g, c * t.toHom g * c⁻¹ = t'.toHom g := by
  obtain ⟨W, hW, htW⟩ := ht
  obtain ⟨W', hW', htW'⟩ := ht'
  obtain ⟨ρ, hρ⟩ := exists_smul_eq_of_liesOver hW hW'
  obtain ⟨ρ', hρW, hres⟩ : ∃ ρ' : Gal(Ω F / F), ρ' • W = W' ∧ res K F ρ' = 1 := by
    obtain ⟨τ, hτ, hτres⟩ := exists_mem_decompositionSubgroup_res_eq hP hW (res K F ρ)⁻¹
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

/-! ### Diagonal local marks: the abelian marks and the local section theorem -/

/-- **The local marks are diagonal at the abelian level.** Draft Cor 9.4 (`cor:full`), first
paragraph: "Use Proposition 9.1 … Thus the family of local marks equals `x ∈ X(K)`". The local
section theorem (`OpenAIInputs.pAdicSection`, with `S₀ = {2}`) gives at each odd place `v` a
local point `x_v` inducing the restriction of `s`. Prop 9.1 (`prop:pairtest`), applied to the
projections of `s`, through Criterion 6.1 (`crit:sc`) under (L) and `T_ℓ Sha = 0`
(eq. `eq:twosha`), shows that `x_v = x` for a rational point `x`. We keep only the consequence
for the geometric abelianization, which is the first test of §6 (`sec:solv`) for `x`: at each
odd place the geometrically abelian section of `s` is that of `x`. That is, `s` and a point
section `t` of `x` agree on the decomposition group modulo the closed derived subgroup of
`Δ_X`, after a geometric conjugation. This needs further decomposition. -/
theorem exists_isRational_conj_mul_inv_mem_closure_commutator [NumberField K]
    (oai : OpenAIInputs) (ci : ClassicalInputs) (hL : LogBound) (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (s : GaloisSection K F) :
    ∃ P : Place K F, P.IsRational ∧ ∃ t : GaloisSection K F, IsPointSection K F P t ∧
      ∀ V : ValuationSubring (Kbar K F), Odd (ringChar (IsLocalRing.ResidueField V)) →
        ∃ a ∈ (pi1Res K F).ker, ∀ g ∈ decompositionSubgroup K V,
          a * t.toHom g * a⁻¹ * (s.toHom g)⁻¹ ∈
            (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  sorry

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
  sorry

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

/-! ### The abelian tests of Lemma 9.3 on the pointed cover

Let `H = s.pointedSubgroup U` be the group of the pointed cover `Y`, and `D = Δ_X ∩ U` its
geometric group, so that `D / D'` is `T̂ J_Y` for the closed derived subgroup `D'` of `D`.
Over an open subgroup `G'` of `G_K` fixing every sheet `a⁻¹ H` over `x`, the test `y' = y_a` of
draft Lemma 9.3 (`lem:fibre`) for the lift `y_a` of `x` with this sheet is the Abel embedding of
`Y` based at `y_a`. Its class in `H¹(G', D / D')` is the cocycle `g ↦ s(g) (a t(g) a⁻¹)⁻¹`. The
test holds at a place `V` when this class vanishes on `D_V ∩ G'`, that is when, for some
`d ∈ D`, every `s(g) (d a t(g) a⁻¹ d⁻¹)⁻¹` with `g ∈ D_V ∩ G'` lies in `D'`. -/

/-- **One abelian test holds at every odd place** (draft Lemma 9.3, `lem:fibre`: "If no test
held on all the local marks, the proof of Lemma 8.1 for one curve would give a split prime where
none holds"). If at every odd place one of the finitely many tests `y' = y_a` holds, then one of
them holds at every odd place.

Proof in the draft, by contraposition: if each test fails at some odd place, its class is
nonzero in `H¹(G', T_ℓ J_Y)` for some `ℓ`. A nonzero torsion class is the image of a nonzero
torsion point of `J_Y(L)`, and fails at every place, since the local Kummer map is injective
on torsion. A class of infinite order is nonzero on `G_{L(J_Y[ℓ^∞])}` by Bogomolov's homothety
theorem and Sah's lemma (`PartI/Avoid.lean`, `subsingleton_H1_of_central_scalar`). Choosing an
element outside the finitely many kernels (`exists_forall_ne_zero_of_ne_one`) and applying the
Chebotarev density theorem gives an odd place where every test fails (draft Lemma 8.1,
`lem:avoid`). The class of the test only depends on the sheet, and there are `[Δ_X : D]`
sheets. This needs further decomposition. -/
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
  sorry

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
  sorry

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
  sorry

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
