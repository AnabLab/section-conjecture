import SectionConjecture.LogBound.JointPlan.Centres.Minors
import SectionConjecture.LogBound.JointPlan.Centres.UniformOutputs

/-!
# Bounded right inverses of the rescaled effects of the restrictions

Lemma 17.1, the upper rows `I`, `P_c`, `C` and `CX` (trrank 200–207). At every active step,
`Extension.outputSections'` takes a right inverse of the rescaled effect `weff₀ ∘ keep` of the
restriction on its range, bounded by the conversion bound. This file supplies it for the four
restrictions on which it is used.

* `.constant` (`P_c`) and `.scalar` with `C` only: the range is the line of the constant column,
  and reading the constant coefficient gives a right inverse with bound one. Every conversion
  bound is at least one (`Conversion.one_le`).
* `.zero` with `I`: the effect is the combination of the Taylor images of the equation columns,
  whose coefficients are given by the transposed ordinary Taylor matrix. Its right inverse at a
  retained embedding (`OrdinaryAt.inverse`) is a right inverse of the effect, with a bound that
  depends on the Hodge data only through the scale.
* `.scalar` with `C` and `X`: the effect is onto the joint jets. The inverse Taylor shift writes
  each point monomial through the constant and the Taylor images of the nonconstant monomials of
  degree below `R`, and the inverse binomial shift writes each time coefficient through the
  powers of `X + 1`. The bound is polynomial in the size of the common centre.

Where the natural bound `K` is not the conversion bound, the `_of_le` and `_of_ordinaryAt` forms
give the hypothesis for every bound `B ≥ K`, and `Conversion.mono` enlarges a conversion bound
to such a `B`.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds Groups

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}

/-- A conversion bound is at least one, since it bounds the time centre and its inverse. -/
theorem Conversion.one_le {A : HodgeData S H} {b : Location A false} {E : Extension b} {B : ℝ}
    (hconv : Conversion E B) : 1 ≤ B := by
  have h0 : 0 ≤ B := (norm_nonneg _).trans hconv.time.1
  have h1 : ‖b.theta‖ * ‖b.theta⁻¹‖ = 1 := by
    rw [← norm_mul, mul_inv_cancel₀ b.theta_ne, norm_one]
  have h2 := mul_le_mul hconv.time.1 hconv.time.2 (norm_nonneg _) h0
  nlinarith

/-- A coefficient bound can be enlarged. -/
theorem JetBound.mono {σ : Type} {n : ℕ} {B B' : ℝ} {x : Ambient.Space ℂ σ n}
    (h : JetBound B x) (hB : B ≤ B') : JetBound B' x := by
  obtain ⟨p, hp, hb⟩ := h
  exact ⟨p, hp, fun j hj => (hb j hj).trans hB⟩

/-- A conversion bound can be enlarged. -/
theorem Conversion.mono {A : HodgeData S H} {b : Location A false} {E : Extension b}
    {B B' : ℝ} (hconv : Conversion E B) (hB : B ≤ B') : Conversion E B' where
  input j := ⟨(hconv.input j).1.trans hB, (hconv.input j).2.trans hB⟩
  time := ⟨hconv.time.1.trans hB, hconv.time.2.trans hB⟩
  output j := (hconv.output j).trans hB
  ramp i := ⟨(hconv.ramp i).1.mono hB, (hconv.ramp i).2.mono hB⟩
  change i x hx := ⟨(hconv.change i x hx).1.mono hB, (hconv.change i x hx).2.mono hB⟩

namespace Outputs

/-! ### The constant coefficient -/

/-- The constant coefficient of the point part of a joint jet. -/
def constCoeff (σ : Type) [Finite σ] (n : ℕ) : Ambient.Joint σ n →ₗ[ℂ] ℂ :=
  LinearMap.proj (⟨0, by simp⟩ : Low σ (n + 1)) ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ jointCoeff σ n

/-- The constant coefficient of the constant column `t` is `t`. -/
theorem constCoeff_constantColumn (σ : Type) [Finite σ] (n : ℕ) (t : ℂ) :
    constCoeff σ n (JetArc.constantColumn σ n t) = t := by
  change jetCoeff σ (n + 1) (algebraMap ℂ (Ambient.Space ℂ σ (n + 1)) t) ⟨0, by simp⟩ = t
  rw [← (Ambient.proj ℂ σ (n + 1)).commutes t, jetCoeff_proj]
  simp

/-- The constant coefficient is bounded by the coefficients of the joint jet. -/
theorem norm_constCoeff_le {σ : Type} [Finite σ] {n : ℕ} (y : Ambient.Joint σ n) :
    ‖constCoeff σ n y‖ ≤ ‖jointCoeff σ n y‖ :=
  (norm_le_pi_norm (jointCoeff σ n y).1 _).trans (norm_fst_le _)

/-! ### The rescaled effect of a restriction -/

/-- The rescaled effect of a restriction, block by block. -/
theorem weff₀_keep_eq (A : HodgeData S H) (i : Fin R) (mode : Preliminary)
    (keepI keepC keepX : Bool) (q : Param S h d R → ℂ) :
    weff₀ A i (keep mode keepI keepC keepX q) =
      (keepP mode * Param.P q (DigitBlocks.origin h d) + flag keepC * Param.c q) •
        JetArc.constantColumn A.jets.pointVariables.α i.val 1 +
      ∑ j, (keepE mode keepI * Param.I q j) •
        JetArc.polynomialColumn A.jets.common (A.jets.equationColumn j) +
      ∑ j, (flag keepX * Param.x q j) • col₀ A i j := by
  change (Param.P (keep mode keepI keepC keepX q) (DigitBlocks.origin h d) +
      Param.c (keep mode keepI keepC keepX q)) •
        JetArc.constantColumn A.jets.pointVariables.α i.val 1 +
    ∑ j, Param.I (keep mode keepI keepC keepX q) j •
      JetArc.polynomialColumn A.jets.common (A.jets.equationColumn j) +
    ∑ j, Param.x (keep mode keepI keepC keepX q) j • col₀ A i j = _
  rw [P_keep, I_keep, c_keep, x_keep, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
  rfl

/-- A restriction whose rescaled effect is a multiple of the constant column has a right
inverse with bound one: read the constant coefficient. -/
theorem exists_inverse_of_constantColumn (A : HodgeData S H) (i : Fin R) {mode : Preliminary}
    {keepI keepC keepX : Bool}
    (hW : ∀ q, ∃ s : ℂ, weff₀ A i (keep mode keepI keepC keepX q) =
      s • JetArc.constantColumn A.jets.pointVariables.α i.val 1)
    (u : Param S h d R → ℂ) (hu : weff₀ A i (keep mode keepI keepC keepX u) =
      JetArc.constantColumn A.jets.pointVariables.α i.val 1) (hu1 : ‖u‖ ≤ 1)
    {B : ℝ} (hB : 1 ≤ B) :
    ∃ G : Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ] (Param S h d R → ℂ),
      (∀ y ∈ LinearMap.range (weff₀ A i ∘ₗ keep mode keepI keepC keepX),
        weff₀ A i (keep mode keepI keepC keepX (G y)) = y) ∧
      ∀ y, ‖G y‖ ≤ B * ‖jointCoeff A.jets.pointVariables.α i.val y‖ := by
  refine ⟨(constCoeff _ _).smulRight u, ?_, fun y => ?_⟩
  · rintro _ ⟨q, rfl⟩
    obtain ⟨s, hs⟩ := hW q
    rw [LinearMap.comp_apply, hs, LinearMap.smulRight_apply, map_smul, map_smul, map_smul, hu,
      constCoeff_constantColumn, smul_eq_mul, mul_one]
  · rw [LinearMap.smulRight_apply, norm_smul]
    calc ‖constCoeff _ _ y‖ * ‖u‖ ≤ ‖jointCoeff A.jets.pointVariables.α i.val y‖ * 1 :=
          mul_le_mul (norm_constCoeff_le y) hu1 (norm_nonneg _) (norm_nonneg _)
      _ ≤ B * ‖jointCoeff A.jets.pointVariables.α i.val y‖ := by
          rw [mul_one]
          exact le_mul_of_one_le_left (norm_nonneg _) hB

/-- The restriction `P_c` (`.constant`, nothing else kept): its rescaled effect is the constant
column times `P(0)`, and the right inverse reads the constant coefficient. -/
theorem exists_inverse_constant (A : HodgeData S H) (i : Fin R) {B : ℝ} (hB : 1 ≤ B) :
    ∃ G : Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ] (Param S h d R → ℂ),
      (∀ y ∈ LinearMap.range (weff₀ A i ∘ₗ keep .constant false false false),
        weff₀ A i (keep .constant false false false (G y)) = y) ∧
      ∀ y, ‖G y‖ ≤ B * ‖jointCoeff A.jets.pointVariables.α i.val y‖ := by
  classical
  refine exists_inverse_of_constantColumn A i (fun q => ⟨Param.P q (DigitBlocks.origin h d), ?_⟩)
    (Pi.single (.inl (DigitBlocks.origin h d)) 1) ?_ (by rw [Pi.norm_single, norm_one]) hB
  · simp [weff₀_keep_eq, keepP, keepE, flag]
  · simp [weff₀_keep_eq, keepP, keepE, flag, Param.P]

/-- The restriction `C` (`.scalar`, only the extra constant kept): its rescaled effect is the
constant column times `c`, and the right inverse reads the constant coefficient. -/
theorem exists_inverse_c (A : HodgeData S H) (i : Fin R) {B : ℝ} (hB : 1 ≤ B) :
    ∃ G : Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ] (Param S h d R → ℂ),
      (∀ y ∈ LinearMap.range (weff₀ A i ∘ₗ keep .scalar false true false),
        weff₀ A i (keep .scalar false true false (G y)) = y) ∧
      ∀ y, ‖G y‖ ≤ B * ‖jointCoeff A.jets.pointVariables.α i.val y‖ := by
  classical
  refine exists_inverse_of_constantColumn A i (fun q => ⟨Param.c q, ?_⟩)
    (Pi.single (.inr (.inr (.inr (.inl ())))) 1) ?_ (by rw [Pi.norm_single, norm_one]) hB
  · simp [weff₀_keep_eq, keepP, keepE, flag]
  · simp [weff₀_keep_eq, keepP, keepE, flag, Param.c]

/-! ### Monotonicity in the bound -/

/-- A right inverse of the rescaled effect with bound `K` has every bound `B ≥ K`. -/
theorem exists_inverse_mono {A : HodgeData S H} {i : Fin R} {mode : Preliminary}
    {keepI keepC keepX : Bool} {K B : ℝ} (hKB : K ≤ B)
    (hG : ∃ G : Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ] (Param S h d R → ℂ),
      (∀ y ∈ LinearMap.range (weff₀ A i ∘ₗ keep mode keepI keepC keepX),
        weff₀ A i (keep mode keepI keepC keepX (G y)) = y) ∧
      ∀ y, ‖G y‖ ≤ K * ‖jointCoeff A.jets.pointVariables.α i.val y‖) :
    ∃ G : Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ] (Param S h d R → ℂ),
      (∀ y ∈ LinearMap.range (weff₀ A i ∘ₗ keep mode keepI keepC keepX),
        weff₀ A i (keep mode keepI keepC keepX (G y)) = y) ∧
      ∀ y, ‖G y‖ ≤ B * ‖jointCoeff A.jets.pointVariables.α i.val y‖ := by
  obtain ⟨G, hG1, hG2⟩ := hG
  exact ⟨G, hG1, fun y => (hG2 y).trans (mul_le_mul_of_nonneg_right hKB (norm_nonneg _))⟩

/-- The point jets of order at most `i` are the constant and nonconstant monomials of degree
below `R`, which are scalar inputs. -/
theorem card_low_le_inputs (A : HodgeData S H) (i : Fin R) :
    Fintype.card (Low A.jets.pointVariables.α (i.val + 1)) ≤ Fintype.card S.inputs.α + 1 := by
  classical
  rw [← Fintype.card_option]
  refine Fintype.card_le_of_injective (fun m => if hm : m.val = 0 then none else
    some (A.jets.inputColumns.symm (.inl ⟨m.val,
      Nat.pos_of_ne_zero fun h0 => hm ((Finsupp.degree_eq_zero_iff _).mp h0),
      by have := m.prop; have := i.isLt; omega⟩))) ?_
  intro m m' hmm
  by_cases hm : m.val = 0 <;> by_cases hm' : m'.val = 0
  · exact Subtype.ext (hm.trans hm'.symm)
  · simp [hm, hm'] at hmm
  · simp [hm, hm'] at hmm
  · simp only [hm, hm', dite_false, Option.some.injEq, EmbeddingLike.apply_eq_iff_eq,
      Sum.inl.injEq, Subtype.mk.injEq] at hmm
    exact Subtype.ext hmm

/-! ### The equation columns -/

/-- Point columns add up to the point column of the sum. -/
theorem sum_smul_pointColumn {σ : Type} {n : ℕ} {ι : Type} [Fintype ι] (a : ι → ℂ)
    (x : ι → Ambient.Space ℂ σ (n + 1)) :
    ∑ j, a j • JetArc.pointColumn (x j) = JetArc.pointColumn (n := n) (∑ j, a j • x j) := by
  refine Prod.ext ?_ ?_
  · simp [JetArc.pointColumn, Prod.fst_sum]
  · simp [JetArc.pointColumn, Prod.snd_sum]

/-- The rescaled effect of the restriction `I`: the Taylor images of the equation columns. -/
theorem weff₀_keep_zero (A : HodgeData S H) (i : Fin R) (q : Param S h d R → ℂ) :
    weff₀ A i (keep .zero true false false q) = JetArc.pointColumn (∑ j, Param.I q j •
      Ambient.taylor (i.val + 1) A.jets.common (A.jets.equationColumn j)) := by
  rw [weff₀_keep_eq, ← sum_smul_pointColumn]
  simp [keepP, keepE, flag, JetArc.polynomialColumn]

/-- The transposed ordinary Taylor matrix sends equation inputs to the coefficients of the
combination of the Taylor images of the equation columns. -/
theorem matrix_transpose_mulVecLin (A : HodgeData S H) (i : Fin R) (v : S.equations.α → ℂ) :
    (JetHeight.matrix (i.val + 1) A.jets.embedding A.jets.common
      A.jets.ordinaryEquationColumn).transpose.mulVecLin v =
      jetCoeff _ (i.val + 1) (∑ j, v j •
        Ambient.taylor (i.val + 1) A.jets.common (A.jets.equationColumn j)) := by
  funext m
  rw [Matrix.mulVecLin_apply, map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, Matrix.transpose_apply, JetHeight.matrix,
    Matrix.of_apply, ← JetHeight.proj_shift, jetCoeff_proj, A.jets.equationColumn_map]

/-- Parameters with only equation inputs are bounded by the equation inputs. -/
theorem norm_mk_I_le (v : S.equations.α → ℂ) :
    ‖(Param.mk 0 0 v 0 0 0 0 : Param S h d R → ℂ)‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun k => ?_
  rcases k with μ | z | j | ⟨⟩ | j | j | j
  · exact (norm_zero (E := ℂ)).trans_le (norm_nonneg v)
  · exact (norm_zero (E := ℂ)).trans_le (norm_nonneg v)
  · exact norm_le_pi_norm v j
  all_goals exact (norm_zero (E := ℂ)).trans_le (norm_nonneg v)

/-- The restriction `I` (`.zero`, only the equation inputs kept). A right inverse of the
transposed ordinary Taylor matrix at the order of the step gives a right inverse of the rescaled
effect with the same bound. -/
theorem exists_inverse_zero (A : HodgeData S H) (i : Fin R) {K : ℝ}
    (hK : MarkedPivots.RightInverse (JetHeight.matrix (i.val + 1) A.jets.embedding
      A.jets.common A.jets.ordinaryEquationColumn) K) :
    ∃ G : Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ] (Param S h d R → ℂ),
      (∀ y ∈ LinearMap.range (weff₀ A i ∘ₗ keep .zero true false false),
        weff₀ A i (keep .zero true false false (G y)) = y) ∧
      ∀ y, ‖G y‖ ≤ K * ‖jointCoeff A.jets.pointVariables.α i.val y‖ := by
  obtain ⟨L, hL, hLb⟩ := hK
  have hK0 : 0 ≤ K := by
    have : Nonempty (JetHeight.Column A.jets.pointVariables.α (i.val + 1)) := ⟨⟨0, by simp⟩⟩
    have h1 := hLb fun _ => 1
    rw [pi_norm_const, norm_one, mul_one] at h1
    exact (norm_nonneg _).trans h1
  let G : Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ] (Param S h d R → ℂ) :=
    { toFun := fun y => Param.mk 0 0 (L (jetCoeff _ _ y.1)) 0 0 0 0
      map_add' := fun y y' => by
        rw [Param.mk_add]
        simp only [Prod.fst_add, map_add, add_zero]
      map_smul' := fun t y => by
        rw [RingHom.id_apply, Param.mk_smul]
        simp only [Prod.smul_fst, map_smul, smul_zero, mul_zero] }
  refine ⟨G, ?_, fun y => ?_⟩
  · rintro _ ⟨q, rfl⟩
    rw [LinearMap.comp_apply, weff₀_keep_zero A i q]
    change weff₀ A i (keep .zero true false false (Param.mk 0 0 (L (jetCoeff _ _
      (∑ j, Param.I q j • Ambient.taylor (i.val + 1) A.jets.common
        (A.jets.equationColumn j)))) 0 0 0 0)) = _
    rw [weff₀_keep_zero, Param.I_mk]
    congr 1
    apply jetCoeff_injective
    rw [← matrix_transpose_mulVecLin, ← matrix_transpose_mulVecLin]
    exact hL _ ⟨Param.I q, rfl⟩
  · change ‖(Param.mk 0 0 (L (jetCoeff _ _ y.1)) 0 0 0 0 : Param S h d R → ℂ)‖ ≤ _
    refine (norm_mk_I_le _).trans ((hLb _).trans (mul_le_mul_of_nonneg_left ?_ hK0))
    exact norm_fst_le (jointCoeff A.jets.pointVariables.α i.val y)

/-- The restriction `I` at a retained embedding (`PairAt.ordinary`): `OrdinaryAt.inverse` gives
the right inverse, with the Cramer bound of the ordinary minors. The bound depends on the Hodge
data only through the scale. -/
theorem exists_inverse_zero_of_ordinaryAt (A : HodgeData S H) {Bd : Scales.Band} {k : ℝ}
    (hA : OrdinaryAt Bd k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding)
    (i : Fin R) {B : ℝ}
    (hB : (Fintype.card S.inputs.α + 1 : ℝ) * (Fintype.card S.equations.α : ℝ) ^ 2 *
      Real.exp (2 * k ^ (Bd.α + 10 * Bd.upper)) ≤ B) :
    ∃ G : Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ] (Param S h d R → ℂ),
      (∀ y ∈ LinearMap.range (weff₀ A i ∘ₗ keep .zero true false false),
        weff₀ A i (keep .zero true false false (G y)) = y) ∧
      ∀ y, ‖G y‖ ≤ B * ‖jointCoeff A.jets.pointVariables.α i.val y‖ := by
  refine exists_inverse_mono (le_trans ?_ hB) (exists_inverse_zero A i (hA.inverse i))
  have hc : (Nat.card (JetHeight.Column A.jets.pointVariables.α (i.val + 1)) : ℝ) ≤
      Fintype.card S.inputs.α + 1 := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast card_low_le_inputs A i
  rw [Nat.card_eq_fintype_card (α := S.equations.α)]
  gcongr

/-! ### The inverse Taylor shift -/

/-- Shifting the variables by `c` undoes the shift by `-c`. -/
theorem shift_shift_neg {σ : Type} (c : σ → ℂ) (p : MvPolynomial σ ℂ) :
    JetHeight.shift c (JetHeight.shift (-c) p) = p := by
  have h : (JetHeight.shift c).comp (JetHeight.shift (-c)) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [JetHeight.shift]
  exact DFunLike.congr_fun h p

/-- Shifting the variables does not raise the degree of a monomial. -/
theorem totalDegree_shift_monomial_le {σ : Type} (z : σ → ℂ) (s : σ →₀ ℕ) :
    (JetHeight.shift z (monomial s (1 : ℂ))).totalDegree ≤ s.degree := by
  classical
  rw [JetHeight.shift, aeval_monomial, map_one, one_mul, Finsupp.prod, Finsupp.degree_apply]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (totalDegree_pow _ _).trans ?_
  calc s j * (X j + C (z j) : MvPolynomial σ ℂ).totalDegree ≤ s j * 1 := by
        gcongr
        refine (totalDegree_add _ _).trans ?_
        rw [totalDegree_X, totalDegree_C]
        simp
    _ = s j := mul_one _

/-- A polynomial of degree below `n` is the sum of its low monomials. -/
theorem sum_low_coeff_smul_monomial {σ : Type} [Finite σ] {n : ℕ} (p : MvPolynomial σ ℂ)
    (hp : p.totalDegree < n) :
    ∑ m : Low σ n, p.coeff m.val • monomial m.val (1 : ℂ) = p := by
  classical
  refine MvPolynomial.ext _ _ fun m => ?_
  change MvPolynomial.coeff m (∑ m' : Low σ n, p.coeff m'.val • monomial m'.val (1 : ℂ)) =
    MvPolynomial.coeff m p
  rw [coeff_sum_apply]
  by_cases hm : m.degree < n
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · rw [coeff_smul_apply, coeff_monomial_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro m' _ hm'
      have hne : m'.val ≠ m := fun he => hm' (Subtype.ext he)
      rw [coeff_smul_apply, coeff_monomial_apply, ite_eq_right hne, smul_zero]
    · intro hm'
      exact absurd (Finset.mem_univ _) hm'
  · rw [Finset.sum_eq_zero fun m' _ => ?_]
    · symm
      apply coeff_eq_zero_of_totalDegree_lt
      rw [← Finsupp.degree_apply]
      omega
    · have hne : m'.val ≠ m := fun he => hm (he ▸ m'.prop)
      rw [coeff_smul_apply, coeff_monomial_apply, ite_eq_right hne, smul_zero]

/-- The inverse Taylor shift: a low monomial in the displacements is the combination of the
Taylor images of the low monomials with the coefficients of the shift by `-c`. -/
theorem sum_coeff_shift_neg_smul_taylor {σ : Type} [Finite σ] {n : ℕ} (c : σ → ℂ)
    (m : Low σ n) :
    ∑ m' : Low σ n, (JetHeight.shift (-c) (monomial m.val (1 : ℂ))).coeff m'.val •
      Ambient.taylor n c (monomial m'.val (1 : ℂ)) = Ambient.proj ℂ σ n (monomial m.val 1) := by
  have hdeg : (JetHeight.shift (-c) (monomial m.val (1 : ℂ))).totalDegree < n :=
    (totalDegree_shift_monomial_le _ _).trans_lt m.prop
  calc _ = Ambient.taylor n c (∑ m' : Low σ n,
        (JetHeight.shift (-c) (monomial m.val (1 : ℂ))).coeff m'.val •
          monomial m'.val (1 : ℂ)) := by
        rw [map_sum]
        simp only [map_smul]
    _ = _ := by
        rw [sum_low_coeff_smul_monomial _ hdeg, ← JetHeight.proj_shift, shift_shift_neg]

/-- The coefficients of the shift of a monomial by `-c`, at a centre of size below `β - 1`. -/
theorem norm_coeff_shift_neg_le {σ : Type} [Finite σ] {n : ℕ} (c : σ → ℂ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ : ∀ j, 1 + ‖c j‖ ≤ β) (m m' : Low σ n) :
    ‖(JetHeight.shift (-c) (monomial m.val (1 : ℂ))).coeff m'.val‖ ≤
      (Fintype.card (Low σ n) * β) ^ m.val.degree := by
  have h1 : (JetHeight.shift (-c) (monomial m.val (1 : ℂ))).coeff m'.val =
      jetCoeff σ n (Ambient.taylor n (-c) (monomial m.val 1)) m' := by
    rw [← JetHeight.proj_shift, jetCoeff_proj]
  rw [h1]
  refine (norm_le_pi_norm _ m').trans (norm_jetCoeff_taylor_monomial_le (-c) hβ0 (fun j => ?_)
    _ _ rfl)
  rw [Pi.neg_apply, norm_neg]
  exact hβ j

/-! ### The inverse binomial shift -/

/-- The joint jet of a time series. -/
def timeJoint (σ : Type) (n : ℕ) : PowerSeries ℂ →ₗ[ℂ] Ambient.Joint σ n :=
  TimeJet.inJoint σ n ∘ₗ (TimeJet.project n).toLinearMap

/-- A positive power of the time variable is a unit vector of the time coefficients. -/
theorem timeJoint_X_pow (σ : Type) {n : ℕ} (j : Fin n) :
    timeJoint σ n (PowerSeries.X ^ (j.val + 1)) = (0, Pi.single j 1) := by
  apply Prod.ext
  · change TimeJet.coeff n 0 (TimeJet.project n (PowerSeries.X ^ (j.val + 1))) •
      (1 : Ambient.Space ℂ σ (n + 1)) = 0
    rw [TimeJet.coeff_project, PowerSeries.coeff_X_pow]
    simp
  · funext j'
    change TimeJet.coeff n j'.succ (TimeJet.project n (PowerSeries.X ^ (j.val + 1))) =
      (Pi.single j 1 : Fin n → ℂ) j'
    rw [TimeJet.coeff_project, PowerSeries.coeff_X_pow, Pi.single_apply]
    simp [Fin.ext_iff]

/-- The inverse binomial shift: a positive power of the time variable is a combination of the
powers of the time variable shifted by one, with binomial coefficients up to sign. -/
theorem sum_choose_smul_timePower (σ : Type) {n : ℕ} {N : ℕ} (j : Fin n) (hN : j.val + 2 ≤ N) :
    ∑ l : Fin N, ((-1 : ℂ) ^ (j.val + 1 - l.val) * ((j.val + 1).choose l.val : ℂ)) •
      JetArc.timePower σ n 1 l.val = (0, Pi.single j 1) := by
  have hX : (PowerSeries.X : PowerSeries ℂ) ^ (j.val + 1) =
      ∑ l ∈ Finset.range (j.val + 1 + 1), (PowerSeries.X + PowerSeries.C 1) ^ l *
        (-PowerSeries.C 1) ^ (j.val + 1 - l) * ((j.val + 1).choose l : PowerSeries ℂ) := by
    rw [← add_pow]
    ring
  have hterm (l : ℕ) : ((-1 : ℂ) ^ (j.val + 1 - l) * ((j.val + 1).choose l : ℂ)) •
      (PowerSeries.X + PowerSeries.C 1) ^ l = (PowerSeries.X + PowerSeries.C (1 : ℂ)) ^ l *
        (-PowerSeries.C 1) ^ (j.val + 1 - l) * ((j.val + 1).choose l : PowerSeries ℂ) := by
    rw [PowerSeries.smul_eq_C_mul, map_mul, map_pow, map_neg, map_natCast]
    ring
  rw [← timeJoint_X_pow σ j, hX]
  change ∑ l : Fin N, _ • timeJoint σ n ((PowerSeries.X + PowerSeries.C 1) ^ l.val) = _
  simp only [← map_smul, ← map_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun l => ((-1 : ℂ) ^ (j.val + 1 - l) *
    ((j.val + 1).choose l : ℂ)) • (PowerSeries.X + PowerSeries.C 1) ^ l) N]
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr hN)]
  · exact Finset.sum_congr rfl fun l _ => hterm l
  · intro l _ hl
    rw [Finset.mem_range, not_lt] at hl
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_smul]

/-! ### The restriction `CX` -/

/-- A point jet is the combination of its low monomials with its coefficients. -/
theorem sum_jetCoeff_smul_proj {σ : Type} [Finite σ] {n : ℕ} (x : Ambient.Space ℂ σ n) :
    ∑ m : Low σ n, jetCoeff σ n x m • Ambient.proj ℂ σ n (monomial m.val (1 : ℂ)) = x := by
  apply jetCoeff_injective
  have hx : ∑ m : Low σ n, jetCoeff σ n x m • Ambient.proj ℂ σ n (monomial m.val (1 : ℂ)) =
      jetOfCoeff σ n (jetCoeff σ n x) := by
    simp only [jetOfCoeff, LinearMap.comp_apply, Fintype.linearCombination_apply, map_sum,
      map_smul, AlgHom.toLinearMap_apply]
  rw [hx, jetCoeff_jetOfCoeff]

/-- A linear map to the joint jets with bounded preimages of the coefficient basis (the point
monomials and the unit time coefficients) has a right inverse, bounded by the number of basis
vectors times the bound on the preimages. -/
theorem exists_inverse_of_basis {σ : Type} [Finite σ] {n : ℕ} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (W : V →ₗ[ℂ] Ambient.Joint σ n) {K : ℝ}
    (v : Low σ (n + 1) → V)
    (hv : ∀ m, W (v m) = JetArc.pointColumn (Ambient.proj ℂ σ (n + 1) (monomial m.val 1)))
    (hvb : ∀ m, ‖v m‖ ≤ K) (w : Fin n → V) (hw : ∀ j, W (w j) = (0, Pi.single j 1))
    (hwb : ∀ j, ‖w j‖ ≤ K) :
    ∃ G : Ambient.Joint σ n →ₗ[ℂ] V, (∀ y, W (G y) = y) ∧
      ∀ y, ‖G y‖ ≤ ((Fintype.card (Low σ (n + 1)) + n) * K) * ‖jointCoeff σ n y‖ := by
  refine ⟨Fintype.linearCombination ℂ v ∘ₗ jetCoeff σ (n + 1) ∘ₗ LinearMap.fst ℂ _ _ +
    Fintype.linearCombination ℂ w ∘ₗ LinearMap.snd ℂ _ _, fun y => ?_, fun y => ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, Fintype.linearCombination_apply, map_add, map_sum, map_smul, hv, hw]
    rw [sum_smul_pointColumn, sum_jetCoeff_smul_proj]
    refine Prod.ext ?_ ?_
    · simp [JetArc.pointColumn, Prod.fst_sum]
    · funext j
      simp [JetArc.pointColumn, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  · have hK0 : 0 ≤ K := (norm_nonneg _).trans (hvb ⟨0, by simp⟩)
    have h1 : ‖jetCoeff σ (n + 1) y.1‖ ≤ ‖jointCoeff σ n y‖ := norm_fst_le (jointCoeff σ n y)
    have h2 : ‖y.2‖ ≤ ‖jointCoeff σ n y‖ := norm_snd_le (jointCoeff σ n y)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, Fintype.linearCombination_apply]
    calc ‖∑ m, jetCoeff σ (n + 1) y.1 m • v m + ∑ j, y.2 j • w j‖
        ≤ ∑ m, ‖jetCoeff σ (n + 1) y.1 m • v m‖ + ∑ j, ‖y.2 j • w j‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
      _ ≤ ∑ _m : Low σ (n + 1), ‖jointCoeff σ n y‖ * K +
          ∑ _j : Fin n, ‖jointCoeff σ n y‖ * K := by
          refine add_le_add (Finset.sum_le_sum fun m _ => ?_) (Finset.sum_le_sum fun j _ => ?_)
          · rw [norm_smul]
            exact mul_le_mul ((norm_le_pi_norm _ m).trans h1) (hvb m) (norm_nonneg _)
              (norm_nonneg _)
          · rw [norm_smul]
            exact mul_le_mul ((norm_le_pi_norm _ j).trans h2) (hwb j) (norm_nonneg _)
              (norm_nonneg _)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- The rescaled effect of the restriction `CX`: the constant column and the input columns. -/
theorem weff₀_keep_cx (A : HodgeData S H) (i : Fin R) (q : Param S h d R → ℂ) :
    weff₀ A i (keep .scalar false true true q) =
      Param.c q • JetArc.constantColumn A.jets.pointVariables.α i.val 1 +
        ∑ j, Param.x q j • col₀ A i j := by
  rw [weff₀_keep_eq]
  simp [keepP, keepE, flag]

/-- The time power of exponent zero is the constant column. -/
theorem timePower_zero (σ : Type) (n : ℕ) (θ : ℂ) :
    JetArc.timePower σ n θ 0 = JetArc.constantColumn σ n 1 := by
  have h1 : (TimeJet.project n) ((PowerSeries.X + PowerSeries.C θ) ^ 0) =
      algebraMap ℂ (TimeJet n) 1 := by
    rw [pow_zero, map_one, map_one]
  rw [JetArc.timePower, h1, TimeJet.inJoint_constant, one_smul]
  simp [JetArc.constantColumn, JetArc.pointColumn]

/-- The restriction `CX` (`.scalar`, the extra constant and the scalar inputs kept). Its rescaled
effect is onto the joint jets. The inverse Taylor shift writes the point monomials through the
constant and the Taylor images of the nonconstant monomials of degree below `R`, and the inverse
binomial shift writes the time coefficients through the powers of `X + 1`. The bound is
polynomial in the size of the common centre, with constants depending only on the shape. -/
theorem exists_inverse_cx (A : HodgeData S H) (i : Fin R) :
    ∃ G : Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ] (Param S h d R → ℂ),
      (∀ y ∈ LinearMap.range (weff₀ A i ∘ₗ keep .scalar false true true),
        weff₀ A i (keep .scalar false true true (G y)) = y) ∧
      ∀ y, ‖G y‖ ≤ ((Fintype.card S.inputs.α + 1 + R) * ((Fintype.card S.inputs.α + 1) *
          (2 * (Fintype.card S.inputs.α + 1)) ^ R + R * 2 ^ R) * max 1 ‖A.jets.common‖ ^ R) *
        ‖jointCoeff A.jets.pointVariables.α i.val y‖ := by
  classical
  set N : ℝ := Fintype.card S.inputs.α + 1 with hN
  set M : ℝ := max 1 ‖A.jets.common‖ with hM
  set L := Fintype.card (Low A.jets.pointVariables.α (i.val + 1)) with hLdef
  have hN1 : 1 ≤ N := by
    rw [hN]
    have : (0 : ℝ) ≤ Fintype.card S.inputs.α := Nat.cast_nonneg _
    linarith
  have hL : (L : ℝ) ≤ N := by
    rw [hN]
    exact_mod_cast card_low_le_inputs A i
  have hL1 : 1 ≤ (L : ℝ) := by
    have : 0 < L := Fintype.card_pos_iff.mpr ⟨⟨0, by simp⟩⟩
    exact_mod_cast this
  have hM1 : 1 ≤ M := le_max_left _ _
  have hβ : ∀ j, 1 + ‖A.jets.common j‖ ≤ 2 * M := fun j => by
    have h1 := (norm_le_pi_norm A.jets.common j).trans (le_max_right 1 ‖A.jets.common‖)
    linarith
  have hiR := i.isLt
  -- the unit parameter vectors of the constant and of the scalar inputs
  let uC : Param S h d R → ℂ := Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) 1
  let uX : S.inputs.α → Param S h d R → ℂ := fun j =>
    Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) 1
  have hC : weff₀ A i (keep .scalar false true true uC) =
      JetArc.constantColumn A.jets.pointVariables.α i.val 1 := by
    rw [weff₀_keep_cx]
    simp [uC, Param.c, Param.x]
  have hX : ∀ j, weff₀ A i (keep .scalar false true true (uX j)) = col₀ A i j := by
    intro j
    rw [weff₀_keep_cx]
    simp [uX, Param.c, Param.x, Pi.single_apply]
  have hC1 : ‖uC‖ ≤ 1 := by
    change ‖(Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) 1 : Param S h d R → ℂ)‖ ≤ 1
    rw [Pi.norm_single, norm_one]
  have hX1 : ∀ j, ‖uX j‖ ≤ 1 := fun j => by
    change ‖(Pi.single (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))) 1 :
      Param S h d R → ℂ)‖ ≤ 1
    rw [Pi.norm_single, norm_one]
  -- the parameter vector of the column of a low point monomial
  let pvec : Low A.jets.pointVariables.α (i.val + 1) → Param S h d R → ℂ := fun m' =>
    if hm : m'.val = 0 then uC else uX (A.jets.inputColumns.symm (.inl ⟨m'.val,
      Nat.pos_of_ne_zero fun h0 => hm ((Finsupp.degree_eq_zero_iff _).mp h0),
      by have := m'.prop; omega⟩))
  have hp : ∀ m', weff₀ A i (keep .scalar false true true (pvec m')) =
      JetArc.pointColumn (Ambient.taylor (i.val + 1) A.jets.common (monomial m'.val 1)) := by
    intro m'
    by_cases hm : m'.val = 0
    · simp only [pvec, hm, dite_true, hC, monomial_zero', map_one]
      simp [JetArc.constantColumn]
    · simp only [pvec, hm, dite_false, hX]
      simp [col₀, JetArc.polynomialColumn]
  have hp1 : ∀ m', ‖pvec m'‖ ≤ 1 := fun m' => by
    by_cases hm : m'.val = 0
    · simp only [pvec, hm, dite_true]
      exact hC1
    · simp only [pvec, hm, dite_false]
      exact hX1 _
  -- the parameter vector of the column of a time power of exponent below `R`
  let tvec : Fin R → Param S h d R → ℂ := fun l =>
    if hl : l.val = 0 then uC else uX (A.jets.inputColumns.symm (.inr ⟨l.val - 1,
      by have := l.isLt; omega⟩))
  have ht : ∀ l, weff₀ A i (keep .scalar false true true (tvec l)) =
      JetArc.timePower A.jets.pointVariables.α i.val 1 l.val := by
    intro l
    by_cases hl : l.val = 0
    · simp only [tvec, hl, dite_true, hC, timePower_zero]
    · simp only [tvec, hl, dite_false, hX]
      simp only [col₀, Equiv.apply_symm_apply]
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hl)]
  have ht1 : ∀ l, ‖tvec l‖ ≤ 1 := fun l => by
    by_cases hl : l.val = 0
    · simp only [tvec, hl, dite_true]
      exact hC1
    · simp only [tvec, hl, dite_false]
      exact hX1 _
  have hK0 : 0 ≤ (N * (2 * N) ^ R + R * 2 ^ R) * M ^ R := by positivity
  -- the preimages of the point monomials, by the inverse Taylor shift
  have hv : ∀ m : Low A.jets.pointVariables.α (i.val + 1),
      (weff₀ A i ∘ₗ keep .scalar false true true) (∑ m',
      (JetHeight.shift (-A.jets.common) (monomial m.val (1 : ℂ))).coeff m'.val • pvec m') =
      JetArc.pointColumn (Ambient.proj ℂ _ (i.val + 1) (monomial m.val 1)) := by
    intro m
    simp only [LinearMap.comp_apply, map_sum, map_smul, hp]
    rw [sum_smul_pointColumn, sum_coeff_shift_neg_smul_taylor]
  have hvb : ∀ m : Low A.jets.pointVariables.α (i.val + 1), ‖∑ m',
      (JetHeight.shift (-A.jets.common) (monomial m.val (1 : ℂ))).coeff m'.val • pvec m'‖ ≤
      (N * (2 * N) ^ R + R * 2 ^ R) * M ^ R := by
    intro m
    have ha : ∀ m' : Low A.jets.pointVariables.α (i.val + 1),
        ‖(JetHeight.shift (-A.jets.common) (monomial m.val (1 : ℂ))).coeff m'.val‖ ≤
          (2 * N) ^ R * M ^ R := by
      intro m'
      refine (norm_coeff_shift_neg_le A.jets.common (by positivity) hβ m m').trans ?_
      have hLM : 1 ≤ (L : ℝ) * (2 * M) := by nlinarith
      calc ((L : ℝ) * (2 * M)) ^ m.val.degree ≤ ((L : ℝ) * (2 * M)) ^ R :=
            pow_le_pow_right₀ hLM (by have := m.prop; omega)
        _ ≤ (N * (2 * M)) ^ R := by gcongr
        _ = (2 * N) ^ R * M ^ R := by rw [mul_pow, mul_pow, mul_pow]; ring
    calc ‖∑ m', (JetHeight.shift (-A.jets.common) (monomial m.val (1 : ℂ))).coeff m'.val •
          pvec m'‖
        ≤ ∑ m', ‖(JetHeight.shift (-A.jets.common) (monomial m.val (1 : ℂ))).coeff m'.val •
          pvec m'‖ := norm_sum_le _ _
      _ ≤ ∑ _m' : Low A.jets.pointVariables.α (i.val + 1), (2 * N) ^ R * M ^ R := by
          refine Finset.sum_le_sum fun m' _ => ?_
          rw [norm_smul]
          calc _ ≤ (2 * N) ^ R * M ^ R * 1 :=
                mul_le_mul (ha m') (hp1 m') (norm_nonneg _) (by positivity)
            _ = _ := mul_one _
      _ = L * ((2 * N) ^ R * M ^ R) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (N * (2 * N) ^ R + R * 2 ^ R) * M ^ R := by
          have h1 : (L : ℝ) * ((2 * N) ^ R * M ^ R) ≤ N * ((2 * N) ^ R * M ^ R) := by gcongr
          have h2 : (0 : ℝ) ≤ R * 2 ^ R * M ^ R := by positivity
          nlinarith
  -- the preimages of the unit time coefficients, by the inverse binomial shift
  have hw : ∀ j : Fin i.val, (weff₀ A i ∘ₗ keep .scalar false true true) (∑ l : Fin R,
      ((-1 : ℂ) ^ (j.val + 1 - l.val) * ((j.val + 1).choose l.val : ℂ)) • tvec l) =
      (0, Pi.single j 1) := by
    intro j
    simp only [LinearMap.comp_apply, map_sum, map_smul, ht]
    exact sum_choose_smul_timePower A.jets.pointVariables.α j (by have := j.isLt; omega)
  have hwb : ∀ j : Fin i.val, ‖∑ l : Fin R,
      ((-1 : ℂ) ^ (j.val + 1 - l.val) * ((j.val + 1).choose l.val : ℂ)) • tvec l‖ ≤
      (N * (2 * N) ^ R + R * 2 ^ R) * M ^ R := by
    intro j
    calc ‖∑ l : Fin R, ((-1 : ℂ) ^ (j.val + 1 - l.val) * ((j.val + 1).choose l.val : ℂ)) •
          tvec l‖
        ≤ ∑ l : Fin R, ‖((-1 : ℂ) ^ (j.val + 1 - l.val) * ((j.val + 1).choose l.val : ℂ)) •
          tvec l‖ := norm_sum_le _ _
      _ ≤ ∑ _l : Fin R, (2 : ℝ) ^ R := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
            Complex.norm_natCast]
          calc ((j.val + 1).choose l.val : ℝ) * ‖tvec l‖ ≤ (2 : ℝ) ^ R * 1 := by
                refine mul_le_mul ?_ (ht1 l) (norm_nonneg _) (by positivity)
                calc ((j.val + 1).choose l.val : ℝ) ≤ (2 : ℝ) ^ (j.val + 1) := by
                      exact_mod_cast Nat.choose_le_two_pow _ _
                  _ ≤ (2 : ℝ) ^ R :=
                      pow_le_pow_right₀ one_le_two (by have := j.isLt; omega)
            _ = _ := mul_one _
      _ = R * 2 ^ R := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (N * (2 * N) ^ R + R * 2 ^ R) * M ^ R := by
          have h1 : (1 : ℝ) ≤ M ^ R := one_le_pow₀ hM1
          have h2 : (0 : ℝ) ≤ N * (2 * N) ^ R := by positivity
          have h3 : (0 : ℝ) ≤ R * 2 ^ R := by positivity
          nlinarith
  obtain ⟨G, hG, hGb⟩ := exists_inverse_of_basis (weff₀ A i ∘ₗ keep .scalar false true true)
    _ hv hvb _ hw hwb
  refine ⟨G, fun y _ => hG y, fun y => (hGb y).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hK0
  have : (i.val : ℝ) ≤ R := by exact_mod_cast hiR.le
  linarith

/-- `exists_inverse_cx` for any bound above the one it gives. -/
theorem exists_inverse_cx_of_le (A : HodgeData S H) (i : Fin R) {B : ℝ}
    (hB : (Fintype.card S.inputs.α + 1 + R) * ((Fintype.card S.inputs.α + 1) *
      (2 * (Fintype.card S.inputs.α + 1)) ^ R + R * 2 ^ R) * max 1 ‖A.jets.common‖ ^ R ≤ B) :
    ∃ G : Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ] (Param S h d R → ℂ),
      (∀ y ∈ LinearMap.range (weff₀ A i ∘ₗ keep .scalar false true true),
        weff₀ A i (keep .scalar false true true (G y)) = y) ∧
      ∀ y, ‖G y‖ ≤ B * ‖jointCoeff A.jets.pointVariables.α i.val y‖ :=
  exists_inverse_mono hB (exists_inverse_cx A i)

end Outputs

end
end SectionConjecture.LogBound.JointPlan.Centres
