import Mathlib.NumberTheory.Padics.Complex
import Mathlib.FieldTheory.AlgebraicClosure
import SectionConjecture.Standard.MultiplicativeTate
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Invariant.Profinite

/-!
# Frobenius lifts in `Aut(ℂ_p)`

For a finite extension `K₀` of `ℚ_p` inside `ℂ_p` with residue field `𝔽_q`, there is an
automorphism of `ℂ_p` over `K₀` preserving the norm that acts on the residue field `𝔽̄_p` of
`O_{ℂ_p}` as `x ↦ x^q` (`exists_padicComplex_frobeniusLift`). It is used for Lemma 4.2
(`lem:splitcount`, draft §4, `splitlocal.tex` l.294–300): the Frobenius of the residual abelian
variety acts on `U = T_p 𝒜₀(𝔽̄_p)` through such an automorphism.

* `exists_padicAlgCl_frobeniusLift` (standard result): the same over `ℚ̄_p = PadicAlgCl p`. For
  `K₁ ⊆ ℚ̄_p` finite over `ℚ_p`, the elements of `K₁` of norm at most `1` have finitely many
  residues (`exists_finite_padicAlgCl_norm_sub_lt_one`), which form a finite field `𝔽_q`, and
  `x ↦ x^q` lifts to `Gal(ℚ̄_p/K₁)` (Serre, *Local Fields*, Ch. I, §7, Proposition 20);
* `exists_padicComplex_algEquiv_extend`: an automorphism of `ℚ̄_p` over `ℚ_p` is an isometry, so
  it extends by continuity to an automorphism of the completion `ℂ_p`;
* `exists_padicComplex_frobeniusLift`: every element of `O_{ℂ_p}` is congruent to an element of
  `ℚ̄_p` modulo the maximal ideal, so the extension of a Frobenius lift over `ℚ̄_p` is one over
  `ℂ_p`.
-/

open scoped Valued

namespace SectionConjecture.Standard

variable (p : ℕ) [Fact p.Prime]

/-- The elements of norm at most `1` of a finite extension `K₁ ⊆ ℚ̄_p` of `ℚ_p` have finitely many
residues modulo the maximal ideal of `𝒪_{ℚ̄_p}`: they all lie at distance `< 1` from a finite set
`T ⊆ 𝒪_{ℚ̄_p}`. The closed unit ball of `K₁` is compact, as `K₁` is a finite-dimensional normed
space over the locally compact field `ℚ_p` (`FiniteDimensional.proper`), so finitely many open
balls of radius `1` cover it. -/
theorem exists_finite_padicAlgCl_norm_sub_lt_one (K₁ : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K₁] :
    ∃ T : Set 𝒪[PadicAlgCl p], T.Finite ∧ ∀ x ∈ K₁, ‖x‖ ≤ 1 → ∃ t ∈ T, ‖x - t‖ < 1 := by
  have : ProperSpace K₁ := FiniteDimensional.proper ℚ_[p] K₁
  obtain ⟨t, hts, htf, hcover⟩ := (isCompact_closedBall (0 : K₁) 1).finite_cover_balls one_pos
  have : Finite t := htf.to_subtype
  refine ⟨Set.range fun s : t => ⟨((s : K₁) : PadicAlgCl p), Valued.integer.mem_iff.mpr ?_⟩,
    Set.finite_range _, fun x hx hx1 => ?_⟩
  · simpa using hts s.2
  · have hmem : (⟨x, hx⟩ : K₁) ∈ Metric.closedBall (0 : K₁) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx1
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.mp (hcover hmem)
    refine ⟨_, ⟨⟨s, hs⟩, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hxs
    exact hxs

private theorem exists_padicAlgCl_frobeniusLift_aux (K₁ : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K₁] :
    ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, (∀ x ∈ K₁, σ x = x) ∧
      ∃ q : ℕ, 2 ≤ q ∧ (K₁ = ⊥ → q = p) ∧
        ∀ y : PadicAlgCl p, ‖y‖ ≤ 1 → ‖σ y - y ^ q‖ < 1 := by
  -- `G = Gal(ℚ̄_p/K₁)` is profinite and acts on `B = 𝒪_{ℚ̄_p}` with open stabilizers, so
  -- continuously for the discrete topology on `B`. Let `A = B^G`, let `Q` be the maximal ideal
  -- of `B` and `P = Q ∩ A`.
  let G := PadicAlgCl p ≃ₐ[K₁] PadicAlgCl p
  let B := 𝒪[PadicAlgCl p]
  have hnorm (g : G) (x : PadicAlgCl p) : ‖g x‖ = ‖x‖ := by
    rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
    exact (spectralNorm_eq_of_equiv (g.restrictScalars ℚ_[p]) x).symm
  have : IsInvariantSubring G B := ⟨fun g x hx => by
    rw [Valued.integer.mem_iff] at hx ⊢
    rwa [AlgEquiv.smul_def, hnorm]⟩
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have : ContinuousSMul G B := continuousSMul_iff_stabilizer_isOpen.mpr fun x => by
    have : (MulAction.stabilizer G x : Set G) = MulAction.stabilizer G (x : PadicAlgCl p) := by
      ext g
      simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Subtype.ext_iff]
      rfl
    rw [this]
    exact stabilizer_isOpen_of_isIntegral _
  let A := FixedPoints.subring B G
  have : Algebra.IsInvariant A B G := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  let Q := IsLocalRing.maximalIdeal B
  let P := Q.under A
  have hQ (b : B) : b ∈ Q ↔ ‖(b : PadicAlgCl p)‖ < 1 := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Valued.integer.isUnit_iff_norm_eq_one]
    exact (Valued.integer.norm_le_one b).lt_iff_ne.symm
  have hp : p.Prime := Fact.out
  have hpQ : (p : B) ∈ Q := by
    rw [hQ, SubringClass.coe_natCast, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),
      PadicAlgCl.norm_extends, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.one_lt)
  have : CharP (B ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]
    exact hpQ)
  -- `A ⊆ K₁` by infinite Galois theory, so `A ⧸ P` is a finite field `𝔽_q`
  have hA (a : A) : ((a : B) : PadicAlgCl p) ∈ K₁ := by
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K₁)
      ((a : B) : PadicAlgCl p)).mpr fun f => congrArg Subtype.val (a.2 f)
    rw [← hy]
    exact y.2
  obtain ⟨T, hTf, hT⟩ := exists_finite_padicAlgCl_norm_sub_lt_one p K₁
  have : Finite (A ⧸ P) := by
    have : Finite (Ideal.Quotient.mk Q '' T) := (hTf.image _).to_subtype
    refine Finite.of_injective (β := Ideal.Quotient.mk Q '' T)
      (fun x => ⟨algebraMap (A ⧸ P) (B ⧸ Q) x, ?_⟩) fun x y h =>
        FaithfulSMul.algebraMap_injective (A ⧸ P) (B ⧸ Q) (congrArg Subtype.val h)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨t, ht, hat⟩ := hT _ (hA a) (Valued.integer.norm_le_one (a : B))
    refine ⟨t, ht, ?_⟩
    rw [Ideal.Quotient.algebraMap_mk_of_liesOver, Ideal.Quotient.eq, hQ, AddSubgroupClass.coe_sub,
      norm_sub_rev]
    exact hat
  have : P.IsMaximal := Ideal.Quotient.maximal_of_isField P (Finite.isField_of_domain (A ⧸ P))
  let : Field (A ⧸ P) := Ideal.Quotient.field P
  let : Fintype (A ⧸ P) := Fintype.ofFinite _
  have : CharP (A ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.mem_under A Q).mpr (by rwa [map_natCast]))
  -- Over the base field every residue is represented by a natural number.
  obtain ⟨n, hn0, hn₁, hfix⟩ : ∃ n : ℕ, n ≠ 0 ∧ (K₁ = ⊥ → n = 1) ∧
      ∀ x : A ⧸ P, x ^ (p ^ n) = x := by
    by_cases hbot : K₁ = ⊥
    · refine ⟨1, one_ne_zero, fun _ => rfl, ?_⟩
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      have ha := hA a
      rw [hbot, IntermediateField.mem_bot] at ha
      obtain ⟨z, hz⟩ := ha
      have hz1 : ‖z‖ ≤ 1 := by
        rw [← PadicAlgCl.norm_extends, hz]
        exact Valued.integer.norm_le_one (a : B)
      let zi : ℤ_[p] := ⟨z, hz1⟩
      let m := zi.zmodRepr
      have hzm : ‖zi - (m : ℤ_[p])‖ < 1 := by
        have hm := PadicInt.sub_zmodRepr_mem zi
        rwa [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at hm
      have hres : Ideal.Quotient.mk Q (a : B) = (m : B ⧸ Q) := by
        rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq, hQ, AddSubgroupClass.coe_sub,
          SubringClass.coe_natCast, ← hz, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),
          ← map_sub, PadicAlgCl.norm_extends]
        exact hzm
      have hres' : Ideal.Quotient.mk P a = (m : A ⧸ P) := by
        apply FaithfulSMul.algebraMap_injective (A ⧸ P) (B ⧸ Q)
        rw [Ideal.Quotient.algebraMap_mk_of_liesOver, map_natCast]
        exact hres
      rw [pow_one, hres', ← frobenius_def, map_natCast]
    · obtain ⟨n, -, hn⟩ := FiniteField.card (A ⧸ P) p
      refine ⟨n, n.ne_zero, fun h => (hbot h).elim, fun x => ?_⟩
      rw [← hn, FiniteField.pow_card]
  -- `x ↦ x ^ q` is an automorphism of `B ⧸ Q` over `A ⧸ P`: `q`-th roots exist in `ℚ̄_p`
  have hq0 : p ^ (n : ℕ) ≠ 0 := pow_ne_zero _ hp.ne_zero
  let F : (B ⧸ Q) →ₐ[A ⧸ P] (B ⧸ Q) :=
    { iterateFrobenius (B ⧸ Q) p n with
      commutes' := fun x => by
        change iterateFrobenius (B ⧸ Q) p n _ = _
        rw [iterateFrobenius_def, ← map_pow, hfix] }
  have hFsurj : Function.Surjective F := by
    intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (b : PadicAlgCl p) (Nat.pos_of_ne_zero hq0)
    have hw1 : ‖w‖ ≤ 1 := by
      have : ‖(b : PadicAlgCl p)‖ ≤ 1 := Valued.integer.norm_le_one b
      rw [← hw, norm_pow] at this
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hq0).mp this
    refine ⟨Ideal.Quotient.mk Q ⟨w, Valued.integer.mem_iff.mpr hw1⟩, ?_⟩
    change iterateFrobenius (B ⧸ Q) p n _ = _
    rw [iterateFrobenius_def, ← map_pow]
    congr 1
    exact Subtype.ext (by simpa using hw)
  let φ : (B ⧸ Q) ≃ₐ[A ⧸ P] (B ⧸ Q) :=
    AlgEquiv.ofBijective F ⟨iterateFrobenius_inj (B ⧸ Q) p n, hFsurj⟩
  -- the stabilizer of `Q` in `G` surjects onto `Aut((B ⧸ Q)/(A ⧸ P))` (J.-P. Serre, *Local
  -- Fields*, Springer 1979, Ch. I, §7, Proposition 20, for the profinite group `G`)
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) P Q φ
  refine ⟨(σ : G).restrictScalars ℚ_[p], fun x hx => (σ : G).commutes ⟨x, hx⟩, p ^ (n : ℕ),
    hp.two_le.trans (Nat.le_self_pow hn0 p), fun h => by rw [hn₁ h, pow_one], fun y hy => ?_⟩
  have h := DFunLike.congr_fun hσ (Ideal.Quotient.mk Q ⟨y, Valued.integer.mem_iff.mpr hy⟩)
  rw [Ideal.Quotient.stabilizerHom_apply] at h
  change _ = iterateFrobenius (B ⧸ Q) p n _ at h
  rw [iterateFrobenius_def, ← map_pow, Ideal.Quotient.eq, hQ] at h
  exact h

/-- **Standard result.** Let `K₁ ⊆ ℚ̄_p` be a finite extension of `ℚ_p`. There are an automorphism
`σ` of `ℚ̄_p` over `K₁` and an integer `q ≥ 2` (the cardinality of the residue field of `K₁`)
such that `σ y ≡ y^q` modulo the maximal ideal of the valuation ring of `ℚ̄_p`, for all `y` with
`‖y‖ ≤ 1`.

Take an element of `Gal(ℚ̄_p/K₁)` restricting to the arithmetic Frobenius of the maximal
unramified extension of `K₁` (J.-P. Serre, *Local Fields*, Springer 1979, Ch. III, §5; J.
Neukirch, *Algebraic Number Theory*, Springer 1999, Ch. II, §9). The action of `Gal(ℚ̄_p/K₁)` on
the residue field `𝔽̄_p` of `ℚ̄_p` factors through `Gal(K₁^{ur}/K₁) ≅ Gal(𝔽̄_p/𝔽_q)` (Serre,
Ch. I, §7, Proposition 20), so `σ` acts there as `x ↦ x^q`.

Searched Mathlib, TauCeti, openai/math and this project. TauCeti has arithmetic Frobenius lifts
(`TauCeti.exists_isArithFrobeniusLift`) for the algebraic closure of a nonarchimedean local field
in its `ValuativeRel` framework, characterised by their action on the roots of unity of order
prime to `p` (`TauCeti.isArithFrobeniusLift_iff`). Missing are the comparison of that framework,
for a finite extension of `ℚ_p` in `PadicAlgCl p`, with the spectral norm of `PadicAlgCl p`, and
the congruence of every element of norm at most `1` to such a root of unity. -/
theorem exists_padicAlgCl_frobeniusLift (K₁ : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K₁] :
    ∃ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p, (∀ x ∈ K₁, σ x = x) ∧
      ∃ q : ℕ, 2 ≤ q ∧ ∀ y : PadicAlgCl p, ‖y‖ ≤ 1 → ‖σ y - y ^ q‖ < 1 := by
  obtain ⟨σ, hσ, q, hq, -, hpow⟩ := exists_padicAlgCl_frobeniusLift_aux p K₁
  exact ⟨σ, hσ, q, hq, hpow⟩

variable {p}

/-- An automorphism of `ℚ̄_p` over `ℚ_p` preserves the norm: the spectral norm is invariant
under automorphisms (`spectralNorm_eq_of_equiv`). -/
theorem norm_padicAlgCl_algEquiv (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : PadicAlgCl p) :
    ‖σ x‖ = ‖x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq, ← spectralNorm_eq_of_equiv]

/-- **Automorphisms of `ℚ̄_p` extend to `ℂ_p`.** An automorphism `σ` of `ℚ̄_p` over `ℚ_p` is an
isometry (`norm_padicAlgCl_algEquiv`), so it extends by continuity to an automorphism `τ` of the
completion `ℂ_p`, and `τ` preserves the norm. -/
theorem exists_padicComplex_algEquiv_extend (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    ∃ τ : ℂ_[p] ≃ₐ[ℚ_[p]] ℂ_[p], (∀ x : PadicAlgCl p, τ x = σ x) ∧ ∀ x, ‖τ x‖ = ‖x‖ := by
  have hcont (e : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) : Continuous e :=
    (AddMonoidHomClass.isometry_of_norm e (norm_padicAlgCl_algEquiv e)).continuous
  let τ₀ : ℂ_[p] ≃+* ℂ_[p] :=
    UniformSpace.Completion.mapRingEquiv σ.toRingEquiv (hcont σ) (hcont σ.symm)
  have hτ₀ (x : PadicAlgCl p) : τ₀ x = σ x :=
    UniformSpace.Completion.mapRingHom_coe (f := σ.toRingEquiv.toRingHom) (hcont σ) x
  refine ⟨AlgEquiv.ofRingEquiv (f := τ₀) fun r => ?_, hτ₀, fun x => ?_⟩
  · rw [IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p], ← PadicComplex.coe_eq, hτ₀,
      AlgEquiv.commutes]
  · change ‖τ₀ x‖ = ‖x‖
    induction x using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq (continuous_norm.comp UniformSpace.Completion.continuous_map)
        continuous_norm
    | ih a => rw [hτ₀, PadicComplex.norm_extends, PadicComplex.norm_extends,
        norm_padicAlgCl_algEquiv]

/-- In `ℂ_p`, `‖x^q − y^q‖ ≤ ‖x − y‖` for `‖x‖, ‖y‖ ≤ 1`. -/
theorem norm_pow_sub_pow_le {x y : ℂ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (q : ℕ) :
    ‖x ^ q - y ^ q‖ ≤ ‖x - y‖ := by
  rw [← (Commute.all x y).geom_sum₂_mul q, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _)
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_)
  rw [norm_mul, norm_pow, norm_pow, ← mul_one (1 : ℝ)]
  exact mul_le_mul (pow_le_one₀ (norm_nonneg _) hx) (pow_le_one₀ (norm_nonneg _) hy)
    (pow_nonneg (norm_nonneg _) _) zero_le_one

private theorem exists_padicComplex_frobeniusLift_of_algCl
    (σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (q : ℕ)
    (hq : ∀ y : PadicAlgCl p, ‖y‖ ≤ 1 → ‖σ y - y ^ q‖ < 1) :
    ∃ τ : ℂ_[p] ≃ₐ[ℚ_[p]] ℂ_[p], (∀ x : PadicAlgCl p, τ x = σ x) ∧
      (∀ x, ‖τ x‖ = ‖x‖) ∧ ∀ x : ℂ_[p], ‖x‖ ≤ 1 → ‖τ x - x ^ q‖ < 1 := by
  obtain ⟨τ, hτσ, hτn⟩ := exists_padicComplex_algEquiv_extend σ
  refine ⟨τ, hτσ, hτn, fun x hx => ?_⟩
  -- approximate `x` by `y ∈ ℚ̄_p`
  obtain ⟨y, hy⟩ : ∃ y : PadicAlgCl p, ‖x - y‖ < 1 := by
    obtain ⟨y, hy⟩ :=
      Metric.denseRange_iff.mp UniformSpace.Completion.denseRange_coe x 1 one_pos
    exact ⟨y, by rwa [dist_eq_norm] at hy⟩
  have hy1 : ‖(y : ℂ_[p])‖ ≤ 1 := by
    calc ‖(y : ℂ_[p])‖ = ‖x + -(x - y)‖ := by rw [neg_sub, add_sub_cancel]
      _ ≤ max ‖x‖ ‖-(x - y)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le hx (by rw [norm_neg]; exact hy.le)
  have h1 : ‖τ (x - y)‖ < 1 := by rwa [hτn]
  have h2 : ‖τ y - (y : ℂ_[p]) ^ q‖ < 1 := by
    rw [hτσ, PadicComplex.coe_eq, PadicComplex.coe_eq, ← map_pow, ← map_sub,
      ← PadicComplex.coe_eq, PadicComplex.norm_extends]
    exact hq y (by rwa [← PadicComplex.norm_extends])
  have h3 : ‖(y : ℂ_[p]) ^ q - x ^ q‖ < 1 := by
    rw [norm_sub_rev]
    exact (norm_pow_sub_pow_le hx hy1 q).trans_lt hy
  have hsplit : τ x - x ^ q = τ (x - y) + (τ y - (y : ℂ_[p]) ^ q) + ((y : ℂ_[p]) ^ q - x ^ q) := by
    rw [map_sub]
    abel
  rw [hsplit]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ h3)
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)

variable (p) in
/-- **Frobenius lifts in `Aut(ℂ_p)`.** Let `K₀ ⊆ ℂ_p` be a finite extension of `ℚ_p`. There are
an automorphism `σ` of `ℂ_p` over `K₀`, isometric for the norm of `ℂ_p`, and an integer `q ≥ 2`
(the cardinality of the residue field of `K₀`) such that `σ x ≡ x^q` modulo the maximal ideal of
`O_{ℂ_p}` for all `x ∈ O_{ℂ_p}`.

`K₀` consists of algebraic elements, so it lies in `ℚ̄_p`. Extend a Frobenius lift over `ℚ̄_p`
(`exists_padicAlgCl_frobeniusLift`) to `ℂ_p` (`exists_padicComplex_algEquiv_extend`). An element
of `O_{ℂ_p}` is congruent to an element of `ℚ̄_p` modulo the maximal ideal, since `ℚ̄_p` is
dense. -/
theorem exists_padicComplex_frobeniusLift (K₀ : IntermediateField ℚ_[p] ℂ_[p])
    [FiniteDimensional ℚ_[p] K₀] :
    ∃ σ : ℂ_[p] ≃ₐ[ℚ_[p]] ℂ_[p], (∀ x ∈ K₀, σ x = x) ∧ (∀ x, ‖σ x‖ = ‖x‖) ∧
      ∃ q : ℕ, 2 ≤ q ∧ ∀ x : ℂ_[p], ‖x‖ ≤ 1 → ‖σ x - x ^ q‖ < 1 := by
  let ι : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p] := IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]
  let K₁ : IntermediateField ℚ_[p] (PadicAlgCl p) := K₀.comap ι
  -- `K₀` lies in `ℚ̄_p`
  have hK₀ (x : ℂ_[p]) (hx : x ∈ K₀) : ∃ y : PadicAlgCl p, (y : ℂ_[p]) = x :=
    exists_algebraMap_eq_of_isAlgebraic p
      ((IsIntegral.of_finite ℚ_[p] (⟨x, hx⟩ : K₀)).map K₀.val).isAlgebraic
  have : FiniteDimensional ℚ_[p] K₁ := by
    let f : K₁ →ₗ[ℚ_[p]] K₀ :=
      { toFun := fun y => ⟨ι (y : PadicAlgCl p), y.2⟩
        map_add' := fun a b => Subtype.ext (map_add ι (a : PadicAlgCl p) b)
        map_smul' := fun c a => Subtype.ext (ι.toLinearMap.map_smul c (a : PadicAlgCl p)) }
    refine FiniteDimensional.of_injective f fun a b h => Subtype.ext (ι.injective ?_)
    exact congrArg Subtype.val h
  obtain ⟨σ, hσK, q, hq2, hq⟩ := exists_padicAlgCl_frobeniusLift p K₁
  obtain ⟨τ, hτσ, hτn, hτq⟩ := exists_padicComplex_frobeniusLift_of_algCl σ q hq
  refine ⟨τ, fun x hx => ?_, hτn, q, hq2, hτq⟩
  obtain ⟨y, rfl⟩ := hK₀ x hx
  rw [hτσ, hσK y hx]

variable (p) in
/-- Over `ℚ_p`, a Frobenius lift on `ℂ_p` can act on its residue field by the `p`-th power
(draft §2, proof of Lemma 2.5, `intnorms.tex` l.385–392). -/
theorem exists_padicComplex_p_frobeniusLift :
    ∃ σ : ℂ_[p] ≃ₐ[ℚ_[p]] ℂ_[p], (∀ x, ‖σ x‖ = ‖x‖) ∧
      ∀ x : ℂ_[p], ‖x‖ ≤ 1 → ‖σ x - x ^ p‖ < 1 := by
  obtain ⟨σ, -, q, -, hqp, hq⟩ :=
    exists_padicAlgCl_frobeniusLift_aux p (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p))
  rw [hqp rfl] at hq
  obtain ⟨τ, -, hτn, hτq⟩ := exists_padicComplex_frobeniusLift_of_algCl σ p hq
  exact ⟨τ, hτn, hτq⟩

end SectionConjecture.Standard
