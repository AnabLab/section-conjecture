import Mathlib.RingTheory.Norm.Transitivity
import SectionConjecture.PartI.DifferentTower
import SectionConjecture.PartI.FrobeniusBoundPRank
import SectionConjecture.AbelianVarieties.PointTrace
import SectionConjecture.Foundations.AbVarProduct
import SectionConjecture.AbelianVarieties.PointTraceTower
import SectionConjecture.AbelianVarieties.SpecialResidue
import SectionConjecture.PartI.SplitNear
import SectionConjecture.PartI.SplitNormFrobenius
import SectionConjecture.PartI.FormalTrace
import SectionConjecture.Foundations.IntSubringDVR

/-!
# Uniform divisibility of the group trace

Lemma 4.1 (`splitlocal.tex`, lines 193–202) uses the proof of Lemma 2.2 over a field of
good reduction for a family of varying dimension. We state the group estimate over that
field and transport it to points of a variety defined over a smaller field.

The group estimate `uniform_good_trace` follows the proof of Lemma 2.2 (`intnorms.tex`,
lines 103–199). The Frobenius bound gives `p`-rank zero, so a multiple prime to `p` of each
point lies in the formal group (`exists_coprime_nsmul_reduction_eq_zero`). For such points the
different bounds the depth of the trace from below (`uniform_formal_trace`). For odd `p`,
division in the formal group over the base (`exists_pow_smul_eq_of_reductionMod_eq_zero`) and
Bézout finish the proof.
-/

noncomputable section

namespace SectionConjecture.PartI

open CpExt

variable (p : ℕ) [Fact p.Prime]

/-- For a finite extension `E/ℚ_[p]` embedded in `ℂ_[p]`, the absolute ramification index
is at most `e` if every element of the maximal ideal has norm to the power `e` at most
`‖p‖`. Indeed, the least positive valuation with `v(p) = 1` is the reciprocal of the
absolute ramification index. We assume `0 < e` separately. -/
def AbsoluteRamificationIndexLE (E : Type) [Field E] [Algebra E ℂ_[p]] (e : ℕ) : Prop :=
  ∀ x : E, ‖algebraMap E ℂ_[p] x‖ < 1 → ‖algebraMap E ℂ_[p] x‖ ^ e ≤ ‖(p : ℚ_[p])‖

/-- For the fixed field of good reduction in Lemma 4.1 (`splitlocal.tex`, lines 193–202),
the absolute degree bounds the ramification index of `intnorms.tex`, lines 74–86.
The field norm sends every element of the maximal ideal into `p ℤ_[p]`. -/
theorem absoluteRamificationIndexLE_finrank (E : Type) [Field E] [Algebra ℚ_[p] E]
    [FiniteDimensional ℚ_[p] E] [Algebra E ℂ_[p]] [IsScalarTower ℚ_[p] E ℂ_[p]] :
    AbsoluteRamificationIndexLE p E (Module.finrank ℚ_[p] E) := by
  intro x hx
  have hnorm : ‖Algebra.norm ℚ_[p] x‖ = ‖algebraMap E ℂ_[p] x‖ ^ Module.finrank ℚ_[p] E := by
    rw [← norm_algebraMap' ℂ_[p], Algebra.norm_eq_prod_embeddings, norm_prod]
    simp only [norm_algHom_eq _ (IsScalarTower.toAlgHom ℚ_[p] E ℂ_[p]) x,
      IsScalarTower.toAlgHom_apply, Finset.prod_const, Finset.card_univ, AlgHom.card]
  rw [← hnorm, Padic.norm_p, ← zpow_neg_one, Padic.norm_le_pow_iff_norm_lt_pow_add_one,
    neg_add_cancel, zpow_zero, hnorm]
  exact pow_lt_one₀ (norm_nonneg _) hx Module.finrank_pos.ne'

/-! ### `p`-rank zero -/

open AlgebraicGeometry CategoryTheory in
open scoped MonObj in
/-- **A Frobenius bound forces `p`-rank zero** (`splitlocal.tex`, lines 197–199: "the dual
Frobenius bound implies `p`-rank zero"; the kernel criterion of Lemma 2.2, `intnorms.tex`,
lines 113–126). Let `X` be the fibre of the abelian scheme `G` at `j`, an abelian variety over an
algebraically closed field `k` of characteristic `p`, and let `D ≥ 1`. Suppose that on the points
over every `k`-algebra of characteristic `p`, the kernel of the `D`-th iterate of relative
Frobenius lies in `X[p^(D-1)]`. Then `X(k)` has no point of order `p`, that is, `X` has `p`-rank
zero. This is the converse of `exists_frobeniusBound_of_no_geometric_p_torsion`.

Proof sketch. Suppose that `X` has `p`-rank `f > 0`. The `p`-rank is invariant under isogeny, and
`Xᵛ` is isogenous to `X` (G. van der Geer and B. Moonen, *Abelian varieties*, (5.22)–(5.23)), so
`Xᵛ[p^D](k) ≅ (ℤ/p^D)^f`. Over the perfect field `k`, `Xᵛ[p^D]` is the product of its connected
part and its étale part `(ℤ/p^D)^f` (ibid., (4.45)). The Cartier dual of `Xᵛ[p^D]` is `X[p^D]`
(ibid., (7.17); D. Mumford, *Abelian varieties*, §15, Theorem 1), so `μ_{p^D}^f` is a closed
subgroup scheme of `X`. Relative Frobenius acts on `μ_{p^D}` by `ζ ↦ ζ^p`. So `F^D` kills the
point `1 + t` of `μ_{p^D}` over `k[t]/(t^{p^D})`, while its `p^(D-1)`-multiple is
`1 + t^{p^(D-1)} ≠ 1`, contradicting the hypothesis. openai/math identifies the Frobenius kernel
with `μ_p^g` only for ordinary abelian schemes (`UnbundledOrdinaryFiber.lean`).

Proof: from `eq_one_of_pow_eq_one_of_frobeniusBound`, applied to the fibre. -/
theorem eq_zero_of_nsmul_eq_zero_of_frobeniusBound {S : Type} [CommRing S]
    (G : Over (Spec (.of S))) [GrpObj G] [IsCommMonObj G] [IsProper G.hom]
    [GeometricallyConnected G.hom] [Smooth G.hom]
    {k : Type} [Field k] [IsAlgClosed k] [CharP k p] (j : S →+* k) {D : ℕ} (hD : 1 ≤ D)
    (h : ∀ (R : Type) [CommRing R] [CharP R p] (f : k →+* R) (x : GroupPoint G (f.comp j)),
      pointFrobenius G p D (f.comp j) x = 0 → p ^ (D - 1) • x = 0)
    (x : GroupPoint G j) (hx : p • x = 0) : x = 0 :=
  eq_zero_of_nsmul_eq_zero_of_fibre (eq_one_of_pow_eq_one_of_frobeniusBound p
    (fibreAbelianScheme G j) hD fun _ _ _ f y hy =>
      fibre_nsmul_eq_zero_of_pointFrobenius_eq_zero h f y hy) x hx

section PRank

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} {𝒜 : A.GoodModel O}
  {Ω : Type} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {W : ValuationSubring Ω}

/-- **`p`-rank zero.** Under the Frobenius bound of Lemma 2.2 (`intnorms.tex`, lines 113–126),
the special fibre has no point of order `p` over the residue field of an algebraically closed
field of residue characteristic `p` (`splitlocal.tex`, lines 197–199). -/
theorem _root_.SAV.AbVar.GoodModel.FrobeniusBound.eq_zero_of_nsmul_eq_zero {D : ℕ}
    (h𝒜 : 𝒜.FrobeniusBound p D) (hD : 1 ≤ D) (hW : W.comap (algebraMap k Ω) = O)
    [CharP (IsLocalRing.ResidueField W) p] {x : 𝒜.PointOf (residueMap hW)} (hx : p • x = 0) :
    x = 0 := by
  have := (OAI.NumberTheory.Transcendence.Deep.aic_val W).residueField
  obtain ⟨ι, hι⟩ := exists_residueMap_factor hW
  refine eq_zero_of_nsmul_eq_zero_of_frobeniusBound p 𝒜.sch (residueMap hW) hD
    (fun R _ _ f => ?_) x hx
  rw [← hι, ← RingHom.comp_assoc]
  exact h𝒜 R (f.comp ι)

end PRank

variable {D e : ℕ}

/-! ### The steps of Lemma 2.2 -/

section Steps

variable {E : Type} [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E] [Algebra E ℂ_[p]]
  [IsScalarTower ℚ_[p] E ℂ_[p]] {A : SAV.AbVar E}

/-- **A multiple prime to `p` lies in the formal group** (`intnorms.tex`, lines 107–110, and
`splitlocal.tex`, lines 197–199). Under the Frobenius bound, each point over a finite extension
`M/E` has a multiple prime to `p` whose reduction is zero. A Frobenius lift fixing `M` fixes the
point, so its reduction is a point over a finite residue field. That point has finite order,
prime to `p` by `p`-rank zero. -/
theorem exists_coprime_nsmul_reduction_eq_zero (hD : 1 ≤ D)
    (𝒜 : A.GoodModel (placeSubring p (algebraMap E ℂ_[p]))) (h𝒜 : 𝒜.FrobeniusBound p D)
    (M : IntermediateField E ℂ_[p]) [FiniteDimensional E M] (P : A.Point M) :
    ∃ N : ℕ, 0 < N ∧ N.Coprime p ∧
      𝒜.reduction (W := PadicComplexInt p) rfl (A.map M.val (N • P)) = 0 := by
  have : CharP (IsLocalRing.ResidueField (PadicComplexInt p)) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
      rw [← map_natCast (IsLocalRing.residue (PadicComplexInt p)),
        IsLocalRing.residue_eq_zero_iff]
      exact LocalCover.natCast_mem_maximalIdeal p)
  obtain ⟨σ, hσM, hσO, q, hq, hσq⟩ := SplitLocal.exists_frobeniusLift_padicComplex M inferInstance
  have hfrob (y : IsLocalRing.ResidueField (PadicComplexInt p)) : residueAut σ hσO y = y ^ q := by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    rw [IsLocalRing.ResidueField.map_residue, ← map_pow, ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
      Standard.valuation_padicComplexInt_lt_one_iff]
    exact hσq x x.2
  obtain ⟨a, ha⟩ := 𝒜.exists_pow_mul_nsmul_reduction_eq_zero_of_frobenius
    (W := PadicComplexInt p) rfl p σ hσO (by omega) hfrob 0
  have hfix : ((σ : ℂ_[p] →ₐ[E] ℂ_[p])).comp M.val = M.val :=
    AlgHom.ext fun x => hσM x x.2
  obtain ⟨N, hN, hNp, hNP⟩ := ha 1 one_pos (by simp) (A.map M.val P) (by
    rw [pow_one, ← SAV.AbVar.map_comp, hfix])
  refine ⟨N, hN, hNp, ?_⟩
  rw [map_nsmul, map_nsmul]
  rw [← smul_smul] at hNP
  generalize N • 𝒜.reduction (W := PadicComplexInt p) rfl (A.map M.val P) = z at hNP ⊢
  clear ha
  induction a generalizing z with
  | zero => simpa using hNP
  | succ a ih =>
    exact h𝒜.eq_zero_of_nsmul_eq_zero p hD rfl (ih (p • z) (by rwa [smul_smul, ← pow_succ]))

/-- **Division in the formal group over the base** (`intnorms.tex`, lines 219–228). For odd
`p`, a point of `A(E)` that is zero modulo `p^(m+1)` is `p^m` times a point of `A(E)`. -/
theorem exists_pow_smul_eq_of_reductionMod_eq_zero (hp : p ≠ 2)
    (𝒜 : A.GoodModel (placeSubring p (algebraMap E ℂ_[p]))) (m : ℕ) (Y : A.Point E)
    (hY : 𝒜.reductionMod (W := PadicComplexInt p) rfl
      (Ideal.span {(p : PadicComplexInt p) ^ (m + 1)}) (A.map (Algebra.ofId E ℂ_[p]) Y) = 0) :
    ∃ Z : A.Point E, p ^ m • Z = Y := by
  let F : IntermediateField E ℂ_[p] := ⊥
  obtain ⟨ℬ, hℬ⟩ := SplitLocal.exists_goodModel_baseChange_reductionMod_eq_zero_iff
    (F := F) (V := intSubring p F) 𝒜 rfl (W := PadicComplexInt p) rfl rfl
  obtain ⟨y, hy, hyv⟩ := SplitLocal.exists_eq_pow_smul_of_reductionMod_eq_zero p hp F
    inferInstance ℬ (s := m + 1) (by omega) ((hℬ _ _).mpr hY)
  rw [Nat.add_sub_cancel] at hyv
  have hy₀ : 𝒜.reductionMod (W := PadicComplexInt p) rfl (Ideal.span {(p : PadicComplexInt p)})
      (AV.baseChangePointEquiv (k := F) A ℂ_[p] y) = 0 := by
    apply (hℬ _ _).mp
    rwa [AddEquiv.symm_apply_apply]
  have hF : F.val.comp (Algebra.ofId E F) = Algebra.ofId E ℂ_[p] := Subsingleton.elim _ _
  have hyv' : p ^ (m + 0) • AV.baseChangePointEquiv (k := F) A ℂ_[p] y =
      A.map F.val (A.map (Algebra.ofId E F) Y) := by
    rw [add_zero, ← map_nsmul, hyv, AddEquiv.apply_symm_apply, ← SAV.AbVar.map_comp, hF]
  obtain ⟨w, hw, -⟩ := SplitLocal.exists_correction_of_division p hp 𝒜 F inferInstance m 0
    (A.map (Algebra.ofId E F) Y) _ hy₀ hyv'
  refine ⟨A.map (IntermediateField.botEquiv E ℂ_[p]).toAlgHom w, ?_⟩
  have hbot : (IntermediateField.botEquiv E ℂ_[p]).toAlgHom.comp (Algebra.ofId E F) =
      AlgHom.id E E := Subsingleton.elim _ _
  rw [← map_nsmul, hw, ← SAV.AbVar.map_comp, hbot, SAV.AbVar.map_id]

end Steps

/-- **The trace of a formal point** (Lemma 2.2, `intnorms.tex`, lines 107–198), uniformly as
in Lemma 4.1 (`splitlocal.tex`, lines 193–202). There is `C`, depending only on `p`, `D` and
the bound `e` on absolute ramification, with the following property. Let `𝒜` be a good model
over `O_E` whose special fibre satisfies the Frobenius bound with exponent `D`, and let
`P ∈ A(M)` reduce to zero. If `∂(M/E) ≥ D(n + C)`, the group trace `Tr_{M/E} P` is zero modulo
`p^n`. Every prime `p` is allowed.

Proof in the manuscript. Let `w ∈ 𝔪_M^g` be the integral formal coordinates of `P` and
`ℓ(X) = ∑ c_I X^I` the logarithm of the formal group of `𝒜`. The factorization of
`[p^(r(D-1))]` through `F^(rD)` on the special fibre (lines 113–126) gives `eq:multival`,
`v_p(c_I) ≥ -(1 - 1/D) t(I) - C₁` (lines 128–147). With `eq:tracepower` (lines 149–158) and
`eq:diffmet` (lines 74–86), `v_p(c_I Tr_{M/E}(w^I)) ≥ ∂(M/E)/D - C₃` (lines 160–172). These
constants depend only on `p`, `D` and `e`, through `inf_{j ≥ 1} (j/e - v_p(j))`, and not on the
number of coordinates (`splitlocal.tex`, lines 193–202). The formal sum `S(T)` of the
conjugates of `T w` satisfies `ℓ(S(T)) = ∑ c_I Tr_{M/E}(w^I) T^|I|`. If
`r = ∂(M/E)/D - C₃ ≥ 1`, induction on the degree shows that every coefficient of `S` has
valuation at least `r`, since `v_p(c_I) ≥ -v_p(|I|)` (lines 174–198). So the coordinates `S(1)`
of the trace have valuation at least `r`, and `C = C₃ + 1` works.

Proof: formal coordinates of `𝒜` (`nonempty_formalCoordinates`) with the Frobenius congruence
(`FormalCoordinates.frobeniusCongruence`) bound the coefficients of `S(T)`
(`exists_norm_coeff_traceSeries_le` at `r = n + 1`), and these bound the depth of the trace
(`exists_coord_reductionMod_pointTrace_eq_zero`). -/
theorem uniform_formal_trace (hD : 2 ≤ D) (he : 0 < e) :
    ∃ C : ℝ, ∀ (E : Type) [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
      [Algebra E ℂ_[p]] [IsScalarTower ℚ_[p] E ℂ_[p]], AbsoluteRamificationIndexLE p E e →
      ∀ (A : SAV.AbVar E) (𝒜 : A.GoodModel (placeSubring p (algebraMap E ℂ_[p]))),
        𝒜.FrobeniusBound p D →
        ∀ (M : IntermediateField E ℂ_[p]) [FiniteDimensional E M] (P : A.Point M),
          𝒜.reduction (W := PadicComplexInt p) rfl (A.map M.val P) = 0 →
          ∀ n : ℕ, D * (n + C) ≤ different p E M →
            𝒜.reductionMod (W := PadicComplexInt p) rfl
              (Ideal.span {(p : PadicComplexInt p) ^ n}) (pointTrace p A M P) = 0 := by
  obtain ⟨C, hC⟩ := exists_norm_coeff_traceSeries_le p hD he
  refine ⟨C + 1, fun E _ _ _ _ _ hE A 𝒜 h𝒜 M _ P hP n hn => ?_⟩
  obtain ⟨χ⟩ := nonempty_formalCoordinates p 𝒜
  obtain ⟨w, hw, hred⟩ := exists_coord_reductionMod_pointTrace_eq_zero p 𝒜 χ M P hP
  refine hred n fun i m => ?_
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hn' : (D : ℝ) * ((n : ℝ) + 1 + C) ≤ different p E M := by
    rw [show (n : ℝ) + 1 + C = n + (C + 1) by ring]
    exact hn
  calc ‖PowerSeries.coeff m (traceSeries p χ.law M w i)‖ ≤ (p : ℝ) ^ (-((n : ℝ) + 1)) :=
        hC E hE χ.dim χ.law χ.law_comm (χ.frobeniusCongruence p h𝒜) M w hw ((n : ℝ) + 1)
          (by linarith [n.cast_nonneg (α := ℝ)]) hn' i m
    _ ≤ (p : ℝ) ^ (-(n : ℝ)) := Real.rpow_le_rpow_of_exponent_le hp.le (by linarith)
    _ = ‖(p : ℂ_[p])‖ ^ n := by
      rw [CpExt.norm_natCast_p, Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]

/-- The group trace in Lemma 2.2 (`intnorms.tex`, lines 74–199), uniformly as in Lemma 4.1
(`splitlocal.tex`, lines 87–98 and 179–203, `eq:splittrace`). The constant depends only on
`p`, the Frobenius exponent `D` and the bound `e` on absolute ramification.

The kernel criterion gives a factorization of `[p^(D-1)]` through `F^D`. Thus `V^D` is
divisible by `[p]` and duality gives `p`-rank zero. A prime-to-`p` multiple of the point
then lies in the formal group. In integral formal parameters of each model, iterating the
factorization gives `eq:multival`. This and `eq:tracepower` use only the ramification bound
and `D` for fixed `p`. The minimum valuation bounds sums from below in every dimension.
The one-variable formal sum recovers the depth of the group trace without losing torsion.
For odd `p`, the formal logarithm and exponential on `p O_E` give exact division by `p^m`
at depth `m + 1`, and Bézout removes the prime-to-`p` multiplier.

Proof: from `exists_coprime_nsmul_reduction_eq_zero`, `uniform_formal_trace` at depth `m + 1`,
`exists_pow_smul_eq_of_reductionMod_eq_zero` and Bézout. -/
theorem uniform_good_trace (hp : p ≠ 2) (hD : 2 ≤ D) (he : 0 < e) :
    ∃ C : ℝ, ∀ (E : Type) [Field E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
      [Algebra E ℂ_[p]] [IsScalarTower ℚ_[p] E ℂ_[p]], AbsoluteRamificationIndexLE p E e →
      ∀ (A : SAV.AbVar E) (𝒜 : A.GoodModel (placeSubring p (algebraMap E ℂ_[p]))),
        𝒜.FrobeniusBound p D →
        ∀ (m : ℕ) (M : IntermediateField E ℂ_[p]) [FiniteDimensional E M],
          D * (m + C) ≤ different p E M → ∀ P : A.Point M,
            ∃ Q : A.Point E, pointTrace p A M P = A.map (Algebra.ofId E ℂ_[p]) ((p ^ m) • Q) := by
  obtain ⟨C, hC⟩ := uniform_formal_trace p hD he
  refine ⟨C + 1, fun E _ _ _ _ _ hE A 𝒜 h𝒜 m M _ hM P => ?_⟩
  obtain ⟨N, hN, hNp, hNP⟩ := exists_coprime_nsmul_reduction_eq_zero p (by omega) 𝒜 h𝒜 M P
  obtain ⟨T, hT⟩ := exists_pointTrace_eq_map p A M P
  have htr := hC E hE A 𝒜 h𝒜 M (N • P) hNP (m + 1) (by convert hM using 2; push_cast; ring)
  rw [map_nsmul, hT, ← map_nsmul] at htr
  obtain ⟨Z, hZ⟩ := exists_pow_smul_eq_of_reductionMod_eq_zero p hp 𝒜 m (N • T) htr
  -- Bézout: `a N + b p^m = 1` removes the multiplier `N`.
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr (hNp.pow_right m)
  refine ⟨a • Z + b • T, hT.trans (congrArg (A.map (Algebra.ofId E ℂ_[p])) ?_)⟩
  rw [nsmul_add, smul_comm (p ^ m) a, smul_comm (p ^ m) b, hZ]
  simpa only [add_zsmul, mul_zsmul, natCast_zsmul, one_zsmul] using
    congrArg (fun z : ℤ ↦ z • T) hab.symm

/-- The trace over `E` on the underlying points of `B/k`. This is the contribution of one
orbit in the descent of Lemma 2.2 (`intnorms.tex`, lines 200–217), with the same constant
for all `B` as required in Lemma 4.1 (`splitlocal.tex`, lines 193–202). -/
theorem uniform_good_trace_baseChange (hp : p ≠ 2) (hD : 2 ≤ D)
    {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
    (E : IntermediateField k ℂ_[p]) [FiniteDimensional k E] :
    ∃ C : ℝ, ∀ (B : SAV.AbVar k) (𝒜 : (B.baseChange E).GoodModel (intSubring p E)),
      𝒜.FrobeniusBound p D →
      ∀ (m : ℕ) (M : IntermediateField E ℂ_[p]) [FiniteDimensional E M],
        D * (m + C) ≤ different p E M → ∀ P : B.Point M, ∃ Q : B.Point E,
          (∑ τ : M →ₐ[E] ℂ_[p], B.map (τ.restrictScalars k) P) = B.map E.val ((p ^ m) • Q) := by
  have : FiniteDimensional ℚ_[p] E := Module.Finite.trans k E
  have : IsScalarTower ℚ_[p] E ℂ_[p] := IsScalarTower.to₁₃₄ ℚ_[p] k E ℂ_[p]
  obtain ⟨C, hC⟩ := uniform_good_trace p hp hD (Module.finrank_pos (R := ℚ_[p]) (M := E))
  refine ⟨C, ?_⟩
  intro B 𝒜 h𝒜 m M _ hm P
  obtain ⟨Q, hQ⟩ := hC E (absoluteRamificationIndexLE_finrank p E) (B.baseChange E) 𝒜 h𝒜 m M hm
    ((AV.baseChangePointEquiv (k := E) B M).symm P)
  refine ⟨AV.baseChangePointEquiv (k := E) B E Q, ?_⟩
  rw [pointTrace, finsum_eq_sum_of_fintype, AddMonoidHom.finsetSum_apply] at hQ
  have h := congrArg (AV.baseChangePointEquiv (k := E) B ℂ_[p]) hQ
  have hval : (Algebra.ofId E ℂ_[p]).restrictScalars k = E.val := rfl
  rw [map_sum, AV.baseChangePointEquiv_map, hval, map_nsmul] at h
  simpa only [AV.baseChangePointEquiv_map, AddEquiv.apply_symm_apply] using h

end SectionConjecture.PartI
