import Mathlib.FieldTheory.IsAlgClosed.Basic
import SectionConjecture.Standard.HenselianStabilizer
import SectionConjecture.Standard.ProPAbelianNormal
import SectionConjecture.Standard.TwoGeneratorValuation

/-!
# A valuation ring stable under the Galois group, from a Sylow subgroup

Let `M` be an algebraic closure of `K`, and `P` a torsion-free Sylow pro-`q` subgroup of `Gal(M/K)`
that is not isomorphic to `ℤ_q` and has a nontrivial closed abelian normal subgroup `A`. We show
(`exists_stab_of_sylow`) that there is a valuation ring `W` of `M` in which `q` is invertible, such
that `Gal(M/K)` preserves `W` and a nontrivial element of `P` acts trivially on the residue field.

`TwoGeneratorValuation.lean` gives a valuation ring `W` that is preserved by some `1 ≠ τ ∈ A`, with
an inert element of `P`. If no element of `A` is inert for any valuation ring in which `q` is
invertible, then F. K. Schmidt's theorem (`IndependentValuations.inert_sup`) shows that `A`, then
`P`, then `Gal(M/K)` preserve `W`. Otherwise we take the largest valuation ring for which a given
element of `A` is inert.
-/

namespace SectionConjecture.Standard.SylowValuation

open IndependentValuations TauCeti TwoGeneratorKummer

variable {K M : Type*} [Field K] [Field M] [Algebra K M] [IsAlgClosed M]

/-- The residue field of a valuation ring of an algebraically closed field is algebraically
closed. -/
theorem isAlgClosed_residueField (U : ValuationSubring M) :
    IsAlgClosed (IsLocalRing.ResidueField U) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hpi => ?_
  obtain ⟨P, hP, hPd, hPm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (f := IsLocalRing.residue U)
    ((Polynomial.mem_lifts p).mpr (Polynomial.map_surjective _ IsLocalRing.residue_surjective p)) hp
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (P.map (algebraMap U M)) (by
    rw [Polynomial.degree_map_eq_of_injective (IsFractionRing.injective U M),
      Polynomial.degree_eq_natDegree hPm.ne_zero, hPd,
      ← Polynomial.degree_eq_natDegree hp.ne_zero]
    exact hpi.degree_pos.ne')
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (show IsIntegral U x from ⟨P, hPm, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hx⟩)
  refine ⟨IsLocalRing.residue U y, ?_⟩
  rw [Polynomial.IsRoot, Polynomial.eval_map_apply] at hx
  rw [← hP, Polynomial.eval_map_apply, (map_eq_zero_iff _ (IsFractionRing.injective U M)).mp hx,
    map_zero]

/-- If `σ ^ q` acts trivially on the residue field of `U`, so does `σ`, by the theorem of Artin and
Schreier. -/
theorem inert_of_pow {q : ℕ} [Fact q.Prime] {U : ValuationSubring M} {σ : Gal(M/K)}
    (hU : Stab U σ) (hq : U.valuation (q : M) = 1) (hσ : Inert U (σ ^ q))
    (hi : q = 2 → ∃ i : M, i ^ 2 = -1 ∧ σ i = i) : Inert U σ := by
  have := isAlgClosed_residueField U
  let f : U →+* U :=
    { toFun := fun w => ⟨σ w, (hU w).mpr w.2⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun _ _ => Subtype.ext (map_mul σ _ _)
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun _ _ => Subtype.ext (map_add σ _ _) }
  have hmem : ∀ w : U, w ∈ IsLocalRing.maximalIdeal U ↔ U.valuation (w : M) < 1 := fun w => by
    rw [ValuationSubring.valuation_lt_one_iff]
  have hres : ∀ v w : U, IsLocalRing.residue U v = IsLocalRing.residue U w ↔
      U.valuation ((v : M) - w) < 1 := fun v w => by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, hmem]; rfl
  let s : IsLocalRing.ResidueField U →+* IsLocalRing.ResidueField U :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal U) ((IsLocalRing.residue U).comp f) fun w hw => by
      rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, hmem]
      exact (hU.lt_one_iff _).mpr ((hmem w).mp hw)
  have hs : ∀ w : U, s (IsLocalRing.residue U w) = IsLocalRing.residue U (f w) := fun _ => rfl
  have hsn : ∀ (n : ℕ) (w : U), s^[n] (IsLocalRing.residue U w) =
      IsLocalRing.residue U (f^[n] w) := by
    intro n
    induction n with
    | zero => intro w; rfl
    | succ n ih => intro w; rw [Function.iterate_succ_apply, hs, ih, Function.iterate_succ_apply]
  have hfn : ∀ (n : ℕ) (w : U), ((f^[n] w : U) : M) = (σ ^ n) w := by
    intro n
    induction n with
    | zero => intro w; rfl
    | succ n ih =>
      intro w
      rw [Function.iterate_succ_apply, ih, pow_succ, AlgEquiv.mul_apply]; rfl
  have hq' : (q : IsLocalRing.ResidueField U) ≠ 0 := by
    rw [← map_natCast (IsLocalRing.residue U), Ne, IsLocalRing.residue_eq_zero_iff, hmem]
    push_cast
    rw [hq]; exact lt_irrefl _
  have key := eq_self_of_iterate_eq hq' s (fun y => by
    obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective y
    rw [hsn, hres, hfn]
    exact hσ _ w.2) (fun h2 => by
    obtain ⟨i, hi1, hi2⟩ := hi h2
    have hiU : i ∈ U := by
      refine U.mem_of_valuation_le_one _ (le_of_eq ?_)
      have : U.valuation i ^ 2 = 1 := by rw [← map_pow, hi1, Valuation.map_neg, map_one]
      exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).mp this
    refine ⟨IsLocalRing.residue U ⟨i, hiU⟩, ?_, ?_⟩
    · rw [← map_pow, show (⟨i, hiU⟩ : U) ^ 2 = -1 from Subtype.ext hi1, map_neg, map_one]
    · rw [hs]
      exact congrArg _ (Subtype.ext hi2))
  intro x hx
  exact (hres (f ⟨x, hx⟩) ⟨x, hx⟩).mp ((hs _).symm.trans (key _))

variable [Algebra.IsAlgebraic K M]

/-- `Gal(M/K)` is compact, also if `M / K` is not separable. -/
theorem compactSpace_gal : CompactSpace Gal(M/K) := by
  let L := IntermediateField.fixedField (⊤ : Subgroup Gal(M/K))
  have := isGalois_fixedField (⊤ : Subgroup Gal(M/K))
  have hsurj : Function.Surjective (AlgEquiv.restrictScalarsHom K : Gal(M/L) →* Gal(M/K)) := by
    intro σ
    refine ⟨AlgEquiv.ofRingEquiv (f := (σ : M ≃+* M)) fun z => ?_, AlgEquiv.ext fun _ => rfl⟩
    exact Fixed.mem_fixedField.mp z.2 σ (Subgroup.mem_top σ)
  refine hsurj.compactSpace (continuous_of_continuousAt_one _ (continuousAt_def.mpr fun U hU => ?_))
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨F, hF, hFU⟩ := hU
  let b := Module.finBasis K F
  have := Algebra.IsAlgebraic.tower_top (K := K) (A := M) L
  have h1 : (⋂ i, (MulAction.stabilizer Gal(M/L) (b i : M) : Set Gal(M/L))) ∈ nhds 1 :=
    (isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral (b i : M)).mem_nhds
      (Set.mem_iInter.mpr fun i => one_mem _)
  refine Filter.mem_of_superset h1 fun σ hσ => hFU ?_
  have h2 : (AlgEquiv.restrictScalarsHom K σ : Gal(M/K)).toLinearMap ∘ₗ F.val.toLinearMap =
      F.val.toLinearMap := b.ext fun i => Set.mem_iInter.mp hσ i
  exact (IntermediateField.mem_fixingSubgroup_iff ..).mpr fun x hx =>
    LinearMap.congr_fun h2 ⟨x, hx⟩

/-- The two-generated subgroup `H` of `P`. -/
theorem exists_twoGen {q : ℕ} [Fact q.Prime] {P A : Subgroup Gal(M/K)}
    (hPc : IsClosed (P : Set Gal(M/K))) (hPq : IsProP q P)
    (hPt : ∀ g ∈ P, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    (hPZ : IsEmpty (P ≃ₜ* Multiplicative ℤ_[q])) (hAP : A ≤ P)
    (hAc : IsClosed (A : Set Gal(M/K))) (hAn : ∀ g ∈ P, ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (hAa : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hA : A ≠ ⊥) :
    ∃ H ≤ P, TwoGen q H ∧ (∃ e : M, Fixed H e ∧ e ^ q = -1) ∧ ∃ τ ∈ A, τ ∈ H ∧ τ ≠ 1 := by
  have := compactSpace_gal (K := K) (M := M)
  have : CompactSpace P := isCompact_iff_compactSpace.mp hPc.isCompact
  have : Normal K M := TwoGen.normal
  obtain ⟨H, hH, ⟨τ, hτA, hτH, hτ1⟩, hlt, hgen, x, y, hxy⟩ :=
    ProPAbelianNormal.exists_subgroup (P := P) (q := q) (A := A.subgroupOf P)
      (fun g n hn hg => Subtype.ext (hPt g g.2 n hn (congrArg Subtype.val hg))) hPq hPZ
      (hAc.preimage continuous_subtype_val) (fun g a ha => hAn g g.2 a ha)
      (fun a ha b hb => Subtype.ext (hAa a ha b hb))
      (fun h => hA (by rw [← bot_unique (Subgroup.subgroupOf_eq_bot.mp h).le_bot,
        inf_eq_left.mpr hAP]))
  have hcl : ∀ {C : Subgroup P}, IsClosed (C : Set P) →
      IsClosed (C.map P.subtype : Set Gal(M/K)) := fun {C} hC => by
    rw [Subgroup.coe_map]
    exact (hC.isCompact.image continuous_subtype_val).isClosed
  have hcl' : ∀ {C : Subgroup Gal(M/K)}, IsClosed (C : Set Gal(M/K)) →
      IsClosed (C.subgroupOf P : Set P) := fun hC => hC.preimage continuous_subtype_val
  have hmap : ∀ {C : Subgroup P} {g : Gal(M/K)}, g ∈ C.map P.subtype → ∃ h : g ∈ P,
      (⟨g, h⟩ : P) ∈ C := by
    rintro C _ ⟨g, hg, rfl⟩
    exact ⟨g.2, hg⟩
  have hHP : H.map P.subtype ≤ P := fun g hg => (hmap hg).1
  refine ⟨H.map P.subtype, hHP, ⟨hcl hH, hPq.mono hHP, ?_, ?_⟩, ?_, τ, hτA, ⟨τ, hτH, rfl⟩,
    fun h => hτ1 (Subtype.ext h)⟩
  · intro g hg
    obtain ⟨hgP, hgH⟩ := hmap hg
    obtain ⟨C, hC, hgC, hCH⟩ := hlt _ hgH
    exact ⟨C.map P.subtype, hcl hC, ⟨_, hgC, rfl⟩,
      (Subgroup.map_lt_map_iff_of_injective P.subtype_injective).mpr hCH⟩
  · intro H₁ hH₁ hc
    obtain ⟨x, hx, y, hy, h⟩ := hgen (H₁.subgroupOf P)
      (fun g hg => (hmap (hH₁ hg)).2) (hcl' hc)
    refine ⟨x, hx, y, hy, fun C hC hxC hyC g hg => ?_⟩
    exact h (C.subgroupOf P) (hcl' hC) hxC hyC (x := ⟨g, hHP (hH₁ hg)⟩) hg
  · rcases (Fact.out : q.Prime).eq_two_or_odd' with rfl | hodd
    · obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : M) two_pos
      have hsq : ∀ g : Gal(M/K), (g ^ 2) i = i := by
        intro g
        have h1 : (g i) ^ 2 = i ^ 2 := by rw [← map_pow, hi, map_neg, map_one]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;>
          simp only [pow_two, AlgEquiv.mul_apply, h, map_neg, neg_neg]
      refine ⟨i, fun g hg => ?_, hi⟩
      exact hxy ((MulAction.stabilizer Gal(M/K) i).subgroupOf P) (hcl' (isClosed_stabilizer i))
        (hsq x) (hsq y) (hmap hg).2
    · exact ⟨-1, fun g _ => by rw [map_neg, map_one], by rw [hodd.neg_one_pow]⟩

/-- **The valuation ring that comes from a Sylow subgroup.** -/
theorem exists_stab_of_sylow {q : ℕ} [Fact q.Prime] {P A : Subgroup Gal(M/K)}
    (hP : IsProPSylow q P)
    (hPt : ∀ g ∈ P, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1)
    (hPZ : IsEmpty (P ≃ₜ* Multiplicative ℤ_[q])) (hAP : A ≤ P)
    (hAc : IsClosed (A : Set Gal(M/K))) (hAn : ∀ g ∈ P, ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (hAa : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hA : A ≠ ⊥) :
    ∃ W : ValuationSubring M, W.valuation (q : M) = 1 ∧ (∀ g : Gal(M/K), Stab W g) ∧
      ∃ ρ ∈ P, ρ ≠ 1 ∧ Inert W ρ := by
  have hcomp := compactSpace_gal (K := K) (M := M)
  have hqp := (Fact.out : q.Prime)
  have hpow : ∀ (N : OpenNormalSubgroup Gal(M/K)), ∀ g ∈ P, ∃ k : ℕ, g ^ q ^ k ∈ N.toSubgroup := by
    intro N g hg
    have hNn : N.toSubgroup.Normal := N.isNormal'
    obtain ⟨k, hk⟩ := hP.isProP.isPGroup_map_mk' N ⟨_, Subgroup.mem_map_of_mem _ hg⟩
    exact ⟨k, (QuotientGroup.eq_one_iff (N := N.toSubgroup) _).mp (congrArg Subtype.val hk)⟩
  have hne : ∀ g ∈ P, g ≠ 1 → ∀ k : ℕ, g ^ q ^ k ≠ 1 := fun g hg hg1 k h =>
    hg1 (hPt g hg _ (pow_ne_zero _ hqp.ne_zero) h)
  by_cases hex : ∃ (W : ValuationSubring M) (a : Gal(M/K)), W.valuation (q : M) = 1 ∧ a ∈ A ∧
      a ≠ 1 ∧ Inert W a
  · obtain ⟨W, a, hW, ha, ha1, hWa⟩ := hex
    have hτ : a ^ q ∈ A := A.pow_mem ha q
    obtain ⟨U, hU, hUq, hmax⟩ := exists_coarsest (hWa.pow q) hW
    have hτ1 : a ^ q ≠ 1 := by simpa using hne a (hAP ha) ha1 1
    refine ⟨U, hUq, ?_, a ^ q, hAP hτ, hτ1, hU⟩
    have hUP : ∀ g ∈ P, Stab U g := fun g hg =>
      stab_of_commute hU hUq hmax (hAa _ hτ _ (hAn g hg _ hτ))
    by_contra! hcon
    obtain ⟨g, hg⟩ := hcon
    obtain ⟨U', hle, hnle, N, hN⟩ := exists_inert_of_not_stab hP hUP hg
    obtain ⟨k, hk⟩ := hpow N _ (hAP hτ)
    have hU'q := valuation_eq_one_of_le hle hUq
    refine hnle (hmax U' ?_ hU'q)
    -- descend from `τ ^ q ^ k` to `τ`
    have key : ∀ k : ℕ, Inert U' ((a ^ q) ^ q ^ k) → Inert U' (a ^ q) := by
      intro k
      induction k with
      | zero => intro h; simpa using h
      | succ k ih =>
        intro h
        refine ih (inert_of_pow ((stab_of_le hle hU.stab).pow _) hU'q ?_ ?_)
        · rwa [← pow_mul, ← pow_succ]
        · rintro rfl
          obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : M) two_pos
          refine ⟨i, hi, ?_⟩
          rw [← pow_mul, mul_comm, pow_mul]
          set b := a ^ 2 ^ k
          have h1 : (b i) ^ 2 = i ^ 2 := by rw [← map_pow, hi, map_neg, map_one]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h | h <;>
            simp only [pow_two, AlgEquiv.mul_apply, h, map_neg, neg_neg]
    exact key k (hN _ (P.pow_mem (hAP hτ) _) hk)
  · push Not at hex
    obtain ⟨H, hHP, hH, hneg, τ, hτA, hτH, hτ1⟩ := exists_twoGen hP.isClosed hP.isProP hPt hPZ hAP
      hAc hAn hAa hA
    obtain ⟨W, hq, hWH, ρ, hρ, hρ1, hWρ⟩ := hH.exists_stab_inert hneg
    refine ⟨W, hq, ?_, ρ, hHP hρ, hρ1, hWρ⟩
    have hWτ := hWH τ hτH
    have step : ∀ g : Gal(M/K), Stab W (g * τ * g⁻¹) → Stab W g := by
      intro g hg
      refine stab_of_comparable ?_
      by_contra! hcon
      exact hex _ τ (valuation_eq_one_of_le le_sup_left hq) hτA hτ1
        (inert_sup hWτ (stab_comap hg) hcon.1 hcon.2)
    have hWA : ∀ a ∈ A, Stab W a := fun a ha => step a (by
      rwa [hAa a ha τ hτA, mul_inv_cancel_right])
    have hWP : ∀ g ∈ P, Stab W g := fun g hg => step g (hWA _ (hAn g hg τ hτA))
    by_contra! hcon
    obtain ⟨g, hg⟩ := hcon
    obtain ⟨U, hle, -, N, hN⟩ := exists_inert_of_not_stab hP hWP hg
    obtain ⟨k, hk⟩ := hpow N τ (hAP hτA)
    exact hex U _ (valuation_eq_one_of_le hle hq) (A.pow_mem hτA _) (hne τ (hAP hτA) hτ1 k)
      (hN _ (P.pow_mem (hAP hτA) _) hk)

end SectionConjecture.Standard.SylowValuation
