import OAI.NumberTheory.ShaAV.Finiteness
import SectionConjecture.Foundations.AbVarBaseChange
import SectionConjecture.PartI.Defect
import SectionConjecture.PartI.Omit
import SectionConjecture.AbelianVarieties.Local.Existence

/-!
# From the defect `δ_p(B/ℚ)` to the rank condition of Proposition 7.4

Proposition 7.4 (`prop:omit`, layerfinite.tex l.162–216) assumes `δ_p(B/ℚ) > 2e` for an
abelian variety `B/ℚ` and uses it through (7.rankcut): the logarithms at `p` of the points
`P` of `B(ℚ)` span a space of dimension `r_* = dim B − δ_p(B/ℚ)`. The Lean form `prop_omit`
works over `k ≅ ℚ̄` and takes the rank condition `LogRankLE p P r` as hypothesis.

Here we prove that condition from the defect of §5 (`defect`, splitglobal.tex l.58–64).
For any tuple `P` of rational points of `B/ℚ` and any field `k` of characteristic zero, the
images of `P` in the base change `B_k` satisfy `LogRankLE` with
`r = dim_{ℚ_p} ℒ_p(B/ℚ) = dim B − δ_p(B/ℚ)` (`logRankLE_of_defect`). Only the inequality
is needed, so `P` need not be a basis of `B(ℚ)` modulo torsion.

The proof compares four spans.
* In any chart `O` of `B_k` each coordinate of the logarithm is a fixed nonzero multiple of a
  coordinate in the base-changed chart (`exists_log_coordinate`), so every relation between
  the logarithms in the base-changed chart holds in `O`.
* In the base-changed chart the logarithm is the `k`-linear extension of the logarithm over
  `ℚ` (`HasLog.baseChange`).
* A `ℚ̄_p`-span has dimension at most that of the `ℚ_p`-span of the same vectors.
* The `ℚ_p`-span embeds into `ℒ_p(B/ℚ)` through `ℚ̄_p → ℂ_p`.
-/

open SAV Module Submodule TensorProduct

namespace SectionConjecture.PartI

open AV AV.OriginChart

noncomputable section

/-- If every linear relation among the `v i` holds among the `w i`, the span of the `w i` has
dimension at most that of the span of the `v i`. -/
theorem finrank_span_le_of_relations {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {s : ℕ} (v : Fin s → V) (w : Fin s → W)
    (h : ∀ c : Fin s → F, ∑ i, c i • v i = 0 → ∑ i, c i • w i = 0) :
    finrank F (span F (Set.range w)) ≤ finrank F (span F (Set.range v)) := by
  have hk : LinearMap.ker (Fintype.linearCombination F v) ≤
      LinearMap.ker (Fintype.linearCombination F w) := fun c hc => by
    simp only [LinearMap.mem_ker, Fintype.linearCombination_apply] at hc ⊢
    exact h c hc
  have e1 := LinearMap.finrank_range_add_finrank_ker (Fintype.linearCombination F v)
  have e2 := LinearMap.finrank_range_add_finrank_ker (Fintype.linearCombination F w)
  have := Submodule.finrank_mono hk
  rw [← Fintype.range_linearCombination, ← Fintype.range_linearCombination]
  omega

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra k (PadicAlgCl p)]

/-- `ℚ̄_p → ℂ_p` as a `ℚ`-algebra map into the completion along an embedding `σ : ℚ → ℂ_p`. -/
def toEmbCp (σ : ℚ →+* ℂ_[p]) : PadicAlgCl p →ₐ[ℚ] EmbCp p σ where
  toRingHom := algebraMap (PadicAlgCl p) ℂ_[p]
  commutes' q := by
    change algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap ℚ (PadicAlgCl p) q) = σ q
    rw [eq_ratCast, eq_ratCast σ, map_ratCast]

theorem continuous_toEmbCp (σ : ℚ →+* ℂ_[p]) : Continuous (toEmbCp p σ) :=
  UniformSpace.Completion.continuous_coe _

/-- **The defect bounds the rank at `p`** (Prop 7.4, `prop:omit`, (7.rankcut); §5, `δ_p`).
For rational points `P` of `B/ℚ` and every origin chart of the base change `B_k`, the
logarithms of `P` at `p` span a space of dimension at most `dim_{ℚ_p} ℒ_p(B/ℚ)`, which is
`dim B − δ_p(B/ℚ)`. -/
theorem logRankLE_of_defect (B : AbVar ℚ) (O₀ : OriginChart B)
    (u : ∀ σ : ℚ →+* ℂ_[p], O₀.Logarithm (EmbCp p σ)) {s : ℕ} (P : Fin s → B.Point ℚ) :
    LogRankLE p (fun i => toBaseChange (k := k) B (B.map (Algebra.ofId ℚ k) (P i)))
      (finrank ℚ_[p] (defectLogSpace p B O₀ u)) := by
  have : Module.Finite ℤ (B.Point ℚ) := SAV.mordellWeil.fg B ℚ
  have hfin := finiteDimensional_defectLogSpace p B O₀ u
  intro O
  let L := PadicAlgCl p
  -- Logarithms over `ℚ_p`, then over `ℚ̄_p`.
  have hp : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  choose z₀ hz₀ using fun i => O₀.exists_hasLog (Fact.out : p.Prime) hp
    (B.map (Algebra.ofId ℚ ℚ_[p]) (P i))
  let ι : ℚ_[p] →ₐ[ℚ] L := (IsScalarTower.toAlgHom ℚ_[p] ℚ_[p] L).restrictScalars ℚ
  have hι : Continuous ι := continuous_algebraMap ℚ_[p] L
  have hmapι (i : Fin s) : B.map ι (B.map (Algebra.ofId ℚ ℚ_[p]) (P i)) =
      B.map (Algebra.ofId ℚ L) (P i) := by
    rw [← B.map_comp]
    exact congrArg (fun e => B.map e (P i)) (Subsingleton.elim _ _)
  have hv (i : Fin s) : O₀.HasLog (B.map (Algebra.ofId ℚ L) (P i)) (ι ∘ z₀ i) :=
    hmapι i ▸ (hz₀ i).map ι hι
  -- Logarithms in the base-changed chart.
  let C := O₀.baseChange (k := k)
  have hpt (i : Fin s) : (B.baseChange k).map (Algebra.ofId k L)
      (toBaseChange B (B.map (Algebra.ofId ℚ k) (P i))) =
      toBaseChange B (B.map (Algebra.ofId ℚ L) (P i)) := by
    rw [map_toBaseChange, ← B.map_comp]
    exact congrArg (fun e => toBaseChange B (B.map e (P i))) (Subsingleton.elim _ _)
  have hC (i : Fin s) := (hv i).baseChange (k := k)
  -- Logarithms in the given chart.
  have hw (i : Fin s) : ∃ w, O.HasLog ((B.baseChange k).map (Algebra.ofId k L)
      (toBaseChange B (B.map (Algebra.ofId ℚ k) (P i)))) w := by
    rw [hpt]
    exact (hC i).exists_of_chart O
  choose w hw using hw
  refine ⟨w, hw, ?_⟩
  let Z : Fin s → C.R → L := fun i => LinearMap.liftBaseChange k (hv i).linear
  -- Step 1: from the chart `O` to the base-changed chart.
  have h1 : finrank L (span L (Set.range w)) ≤ finrank L (span L (Set.range Z)) := by
    refine finrank_span_le_of_relations Z w fun c hc => ?_
    funext t
    obtain ⟨a, d, hd, he⟩ := exists_log_coordinate C O L t
    have hcoord (i : Fin s) : Z i a = w i t * d := he (by rw [hpt]; exact hC i) (hw i)
    have := congrFun hc a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hcoord] at this ⊢
    simp_rw [← mul_assoc] at this
    rw [← Finset.sum_mul] at this
    exact (mul_eq_zero.mp this).resolve_right hd
  -- Step 2: from the base-changed chart to the chart over `ℚ`.
  have h2 : finrank L (span L (Set.range Z)) ≤
      finrank L (span L (Set.range fun i => ι ∘ z₀ i)) := by
    refine finrank_span_le_of_relations _ Z fun c hc => ?_
    funext x
    change k ⊗[ℚ] O₀.R at x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    induction x with
    | tmul a r =>
      have := congrFun hc r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Function.comp_apply] at this
      simp only [Z, LinearMap.liftBaseChange_tmul, HasLog.linear_apply, Function.comp_apply,
        Algebra.smul_def]
      simp_rw [mul_left_comm (c _), ← Finset.mul_sum, this, mul_zero]
    | add x y hx hy =>
      simp only [Z] at hx hy ⊢
      simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  -- Step 3: from `ℚ̄_p`-spans to `ℚ_p`-spans.
  have h3 : finrank L (span L (Set.range fun i => ι ∘ z₀ i)) ≤
      finrank ℚ_[p] (span ℚ_[p] (Set.range fun i => ι ∘ z₀ i)) :=
    Submodule.finrank_span_le_finrank_span (Set.finite_range _)
  -- Step 4: the `ℚ_p`-span embeds into `ℒ_p(B/ℚ)`.
  let Θ : (O₀.R → L) →ₗ[ℚ_[p]] (∀ σ : ℚ →+* ℂ_[p], O₀.R → EmbCp p σ) :=
    { toFun := fun f σ => toEmbCp p σ ∘ f
      map_add' := fun f g => by funext σ r; exact map_add (toEmbCp p σ) _ _
      map_smul' := fun c f => by
        funext σ r
        change algebraMap (PadicAlgCl p) ℂ_[p] (c • f r) = c • algebraMap (PadicAlgCl p) ℂ_[p] (f r)
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply] }
  have hΘ : Function.Injective Θ := by
    intro f g hfg
    funext r
    have := congrFun (congrFun hfg (Rat.castHom ℂ_[p])) r
    exact (algebraMap (PadicAlgCl p) ℂ_[p]).injective this
  have h4 : finrank ℚ_[p] (span ℚ_[p] (Set.range fun i => ι ∘ z₀ i)) ≤
      finrank ℚ_[p] (defectLogSpace p B O₀ u) := by
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective Θ hΘ _)]
    apply Submodule.finrank_mono
    rw [Submodule.map_span, span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    have he : Θ (ι ∘ z₀ i) = logTuple u (P i) := by
      funext σ
      have hm : B.map (toEmbCp p σ) (B.map (Algebra.ofId ℚ L) (P i)) =
          B.map (Algebra.ofId ℚ (EmbCp p σ)) (P i) := by
        rw [← B.map_comp]
        exact congrArg (fun e => B.map e (P i)) (Subsingleton.elim _ _)
      exact (hm ▸ (hv i).map (toEmbCp p σ) (continuous_toEmbCp p σ)).unique ((u σ).spec _)
    rw [he]
    exact MordellWeil.diagonal_mem p (logTuple u) (P i)
  exact h1.trans (h2.trans (h3.trans h4))

omit [Algebra k (PadicAlgCl p)] in
/-- The hypothesis `δ_p(B/ℚ) > 2e` of Proposition 7.4 (`prop:omit`) in the form used by
`prop_omit`: `dim_{ℚ_p} ℒ_p(B/ℚ) + 2e < dim B_k`. -/
theorem lt_dim_of_defect (B : AbVar ℚ) (O₀ : OriginChart B)
    (u : ∀ σ : ℚ →+* ℂ_[p], O₀.Logarithm (EmbCp p σ)) {e : ℕ}
    (hδ : (2 * e : ℤ) < defect p B O₀ u) :
    ((finrank ℚ_[p] (defectLogSpace p B O₀ u) + 2 * e : ℕ) : WithBot ℕ∞) <
      (B.baseChange k).dim := by
  rw [baseChange_dim]
  unfold defect at hδ
  rw [Module.finrank_self, one_mul] at hδ
  rw [show B.dimNat = (WithBot.unbotD 0 B.dim).toNat from rfl] at hδ
  generalize B.dim = d at hδ ⊢
  induction d using WithBot.recBotCoe with
  | bot => simp at hδ; omega
  | coe a =>
    induction a using ENat.recTopCoe with
    | top => exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)
    | coe a =>
      simp only [WithBot.unbotD_coe, ENat.toNat_natCast] at hδ
      exact WithBot.coe_lt_coe.mpr (by exact_mod_cast (by omega :
        finrank ℚ_[p] (defectLogSpace p B O₀ u) + 2 * e < a))

/-- **Proposition 7.4** (`prop:omit`) in the draft's form. Let `B/ℚ` be an abelian variety with
`δ_p(B/ℚ) > 2e`, `P` a tuple of rational points, and `U ⊆ B_{ℚ̄}` closed irreducible of
dimension `e` whose differences generate `B_{ℚ̄}`. Then a proper closed `Z ⊊ U` contains every
local point `Q ∈ U`, at every odd prime `ℓ` and for every embedding, whose logarithm lies in
the span of the logarithms of `P` (7.lincut). With `P` a basis of `B(ℚ)` modulo torsion this
is the draft's statement. -/
theorem prop_omit_of_defect [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] (hL : LogBound)
    (hZP : Inputs.RelativeAbelianZP) (B : AbVar ℚ) (O₀ : OriginChart B)
    (u : ∀ σ : ℚ →+* ℂ_[p], O₀.Logarithm (EmbCp p σ)) {s : ℕ} (P : Fin s → B.Point ℚ)
    (U : Set (B.baseChange k).sch.left) (hU : IsClosed U) (hirr : IsIrreducible U)
    {e : ℕ} (he : topologicalKrullDim U = e) (hgen : DifferencesGenerate (B.baseChange k) U)
    (hp : Odd p) (hδ : (2 * e : ℤ) < defect p B O₀ u) :
    ∃ Z : Set (B.baseChange k).sch.left, IsClosed Z ∧ Z ⊆ U ∧ Z ≠ U ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], Odd ℓ → ∀ [Algebra k (PadicAlgCl ℓ)]
        (Q : (B.baseChange k).Point (PadicAlgCl ℓ)), image Q ∈ U →
          LogInSpan (fun i => toBaseChange (k := k) B (B.map (Algebra.ofId ℚ k) (P i))) Q →
            image Q ∈ Z :=
  prop_omit hL hZP (B.baseChange k) _ U hU hirr he hgen p hp
    (logRankLE_of_defect p B O₀ u P) (lt_dim_of_defect p B O₀ u hδ)

end

end SectionConjecture.PartI
