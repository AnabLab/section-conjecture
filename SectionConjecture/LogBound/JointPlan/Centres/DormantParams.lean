import SectionConjecture.LogBound.JointPlan.Centres.Counts
import SectionConjecture.LogBound.JointPlan.Centres.Dormant
import SectionConjecture.LogBound.JointPlan.Centres.Heights

/-!
# The dormant levels of the parameters of a presented row

Lemma 17.1 (`lem:table`, trrank 289–304), with the dormant flag of `Extension.dormant`. On a
presented row with chart `G` onto the vectors with parameters in the row space `Sq`, each level
of the dormant tape `pull G f.dormant` is the kernel level `e.kernel f.dormant t` plus the
parameters of `Sq` whose presented vectors reach the dormant level `t` (`dormantSpace`,
`finrank_pull_dormant`). Through level `0` these are all of `Sq` (`dormantSpace_of_nonpos`). These
are the dormant halves of the hypotheses of `gross_eq_add_of_finrank`.

The dormant level splits into the blocks of the parameters (`finrank_of_blocks`):

* `P` in `F^(t − R)` of the Hodge flag, intersected with the restriction of the row: the whole
  coefficient space (`finrank_coefficient_F`), zero, the constant line, which lies in `F^p` exactly
  for `p ≤ 0` because it spans the weight `0` part, of type `(0, 0)` (`single_origin_mem_F_iff`,
  `finrank_inf_constantLine`), or, for the arc row `G`, the hyperplane `P(0) = 0`, on which
  `F^p` loses one dimension exactly for `p ≤ e_d` (`HodgeData.omitted_flag`,
  `finrank_inf_ker_constantCoefficient`);
* `D (μ, ν)` with dormant index `R + |ν|` (`finrank_dormantD`);
* the kept blocks `I`, `c`, `x`, `n`, with dormant index `R`; on `G` the pair `n = −x` counts
  one input.

So `P_ν` has dormant index `R + p(ν)`, the constant line index `R`, and the other parameters
the indices above (trrank 289–304: "The active and dormant indices on the constant quotient here
are `R`"). `finrank_dormant_start`, `finrank_dormant_last`, `finrank_dormant_pc`,
`finrank_dormant_pcC` and `finrank_dormant_ph` give the counts for the rows `PI`, `I`, `P_c`,
`P_c C` and `G`.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds Groups FlagInterpolation
open Matrix Module

section Hodge

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}

/-- Through level `0` the Hodge flag of the coefficient space is everything. -/
theorem coefficient_F_eq_top (a : HodgeData S H) (arc : Bool) {p : ℤ} (hp : p ≤ 0) :
    (a.coefficient arc).F p = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_coefficient_F, finrank_fintype_fun_eq_card, ← Finset.card_univ]
  congr 1
  exact Finset.filter_true_of_mem fun ν _ => by omega

/-- The Deligne pieces of weight at most `0` other than `(0, 0)` vanish, since the Hodge
indices of the requests are natural numbers. -/
theorem coefficient_piece_eq_bot (a : HodgeData S H) (arc : Bool) {i : ℤ × ℤ}
    (hi : i.1 + i.2 ≤ 0) (hne : i ≠ (0, 0)) : (a.coefficient arc).piece i = ⊥ := by
  have h0 := a.types arc i.1 i.2
  have hc : Nat.card {ν : Request h d // (H.p ν : ℤ) = i.1 ∧ (H.q ν : ℤ) = i.2} = 0 := by
    rw [Nat.card_eq_zero]
    left
    exact ⟨fun ⟨ν, h1, h2⟩ => hne (Prod.ext_iff.2 ⟨show i.1 = 0 by omega,
      show i.2 = 0 by omega⟩)⟩
  rw [hc] at h0
  exact Submodule.finrank_eq_zero.1 h0

/-- **The constant line in the Hodge flag.** The constant polynomial lies in `F^p` exactly when
`p ≤ 0`: it lies in the weight `0` part, which is the Deligne piece of type `(0, 0)`. -/
theorem single_origin_mem_F_iff (a : HodgeData S H) (arc : Bool) (p : ℤ) :
    Pi.single (DigitBlocks.origin h d) (1 : ℂ) ∈ (a.coefficient arc).F p ↔ p ≤ 0 := by
  refine ⟨fun hp => ?_, fun hp => by rw [coefficient_F_eq_top a arc hp]; trivial⟩
  by_contra hp'
  set M := a.coefficient arc
  set v : Request h d → ℂ := Pi.single (DigitBlocks.origin h d) 1 with hv
  have h1 : v ∈ M.F 1 := M.opposed.antiF (by omega : (1 : ℤ) ≤ p) hp
  have hW : v ∈ M.W 0 := by
    rw [a.weight]
    exact Submodule.subset_span
      ⟨DigitBlocks.origin h d, by simp [DigitBlocks.origin, Request.degree], rfl⟩
  have hW0 : M.W 0 ≤ M.piece (0, 0) := by
    rw [M.opposed.W_eq_part 0]
    refine DirectSum.part_le fun i hi => ?_
    by_cases hi0 : i = (0, 0)
    · subst hi0
      exact le_rfl
    · exact (coefficient_piece_eq_bot a arc hi hi0).le.trans bot_le
  have hF1 : M.F 1 ≤ ⨆ j, ⨆ (_ : j ≠ ((0 : ℤ), (0 : ℤ))), M.piece j := by
    rw [M.opposed.F_eq_part 1]
    refine DirectSum.part_le fun i hi => le_iSup₂_of_le i ?_ le_rfl
    rintro rfl
    simp at hi
  have h0 : v = 0 :=
    Submodule.disjoint_def.1 (M.opposed.independent_piece (0, 0)) v (hW0 hW) (hF1 h1)
  have := congrFun h0 (DigitBlocks.origin h d)
  simp [hv] at this

/-- The constant line of the coefficient space. -/
def constantLine (h d : ℕ) : Submodule ℂ (Request h d → ℂ) :=
  ℂ ∙ Pi.single (DigitBlocks.origin h d) (1 : ℂ)

/-- **The dormant levels of the constant line**: it lies in `F^p` exactly for `p ≤ 0`. -/
theorem finrank_inf_constantLine (a : HodgeData S H) (arc : Bool) (p : ℤ) :
    finrank ℂ ((a.coefficient arc).F p ⊓ constantLine h d : Submodule ℂ (Request h d → ℂ)) =
      if p ≤ 0 then 1 else 0 := by
  have hne : (Pi.single (DigitBlocks.origin h d) 1 : Request h d → ℂ) ≠ 0 := by
    intro h0
    have := congrFun h0 (DigitBlocks.origin h d)
    simp at this
  split_ifs with hp
  · rw [coefficient_F_eq_top a arc hp, top_inf_eq]
    exact finrank_span_singleton hne
  · rw [Submodule.finrank_eq_zero, eq_bot_iff]
    rintro v ⟨hvF, hv⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hv
    by_cases ht : t = 0
    · simp [ht]
    · refine absurd ((single_origin_mem_F_iff a arc p).1 ?_) hp
      have := Submodule.smul_mem _ t⁻¹ hvF
      rwa [smul_smul, inv_mul_cancel₀ ht, one_smul] at this

/-- **The dormant levels of the hyperplane `P(0) = 0` on the arc.** The constant coefficient maps
`F^p` onto the constant line exactly for `p ≤ e_d` (`HodgeData.omitted_flag`), so the hyperplane
loses one dimension of `F^p` exactly there. -/
theorem finrank_inf_ker_constantCoefficient (a : HodgeData S H) (p : ℤ) :
    finrank ℂ ((a.coefficient true).F p ⊓ LinearMap.ker (constantCoefficient h d) :
        Submodule ℂ (Request h d → ℂ)) + (if p ≤ (H.omitted : ℤ) then 1 else 0) =
      (Finset.univ.filter fun ν : Request h d => p ≤ (H.p ν : ℤ)).card := by
  have hl := RankTests.rank_loss ((a.coefficient true).F p) (constantCoefficient h d)
  rw [a.omitted_flag p] at hl
  rw [← finrank_coefficient_F a true p]
  by_cases hp : p ≤ (H.omitted : ℤ)
  · rw [ite_eq_left hp] at hl ⊢
    rw [finrank_top, Module.finrank_self] at hl
    omega
  · rw [ite_eq_right hp] at hl ⊢
    rw [finrank_bot] at hl
    omega

end Hodge

section Blocks

/-- A block that is free when `p` holds and zero otherwise. -/
def gateSub (M : Type) [AddCommGroup M] [Module ℂ M] (p : Prop) : Submodule ℂ M where
  carrier := {v | ¬p → v = 0}
  add_mem' hv hw hp := by rw [hv hp, hw hp, add_zero]
  zero_mem' _ := rfl
  smul_mem' t v hv hp := by rw [hv hp, smul_zero]

/-- Membership in a gated block. -/
theorem mem_gateSub {M : Type} [AddCommGroup M] [Module ℂ M] {p : Prop} {v : M} :
    v ∈ gateSub M p ↔ (¬p → v = 0) :=
  Iff.rfl

/-- A gated block has the full dimension when open and none when closed. -/
theorem finrank_gateSub (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (p : Prop) [Decidable p] : finrank ℂ (gateSub M p) = if p then finrank ℂ M else 0 := by
  split_ifs with hp
  · have : gateSub M p = ⊤ := eq_top_iff.2 fun v _ hn => absurd hp hn
    rw [this, finrank_top]
  · rw [Submodule.finrank_eq_zero, eq_bot_iff]
    exact fun v hv => (Submodule.mem_bot ℂ).2 (hv hp)

/-- The dimension of a product of subspaces. -/
theorem finrank_submodule_prod {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] [FiniteDimensional ℂ M] [FiniteDimensional ℂ N] (U : Submodule ℂ M)
    (V : Submodule ℂ N) : finrank ℂ (U.prod V) = finrank ℂ U + finrank ℂ V := by
  rw [(Submodule.prodEquiv U V).finrank_eq, finrank_prod]

/-- The pairs `(x, −x)` with `x` in a gated block: the inputs `x` and `n = −x` of the arc row. -/
def negPairs (X : Type) [Fintype X] (p : Prop) : Submodule ℂ ((X → ℂ) × (X → ℂ)) :=
  (gateSub (X → ℂ) p).map (LinearMap.prod LinearMap.id (-LinearMap.id))

/-- Membership in the pairs `(x, −x)`. -/
theorem mem_negPairs {X : Type} [Fintype X] {p : Prop} {x n : X → ℂ} :
    (x, n) ∈ negPairs X p ↔ n = -x ∧ (¬p → x = 0) := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    simp only [LinearMap.prod_apply] at hxy
    obtain ⟨rfl, rfl⟩ := hxy
    exact ⟨rfl, hy⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨x, hx, rfl⟩

/-- The pairs `(x, −x)` count one copy of the inputs when open. -/
theorem finrank_negPairs (X : Type) [Fintype X] (p : Prop) [Decidable p] :
    finrank ℂ (negPairs X p) = if p then Fintype.card X else 0 := by
  have hinj : Function.Injective
      (LinearMap.prod LinearMap.id (-LinearMap.id) : (X → ℂ) →ₗ[ℂ] (X → ℂ) × (X → ℂ)) :=
    fun x y hxy => congrArg Prod.fst hxy
  rw [negPairs, ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq, finrank_gateSub,
    finrank_fintype_fun_eq_card]

variable {S : MarkedWires.Shape} {h d R : ℕ}

/-- The parameters split into their blocks `(P, D, I, c, (x, n), o)`. -/
def Param.splitEquiv : (Param S h d R → ℂ) ≃ₗ[ℂ] (Request h d → ℂ) × (Coeff h d R → ℂ) ×
    (S.equations.α → ℂ) × ℂ × ((S.inputs.α → ℂ) × (S.inputs.α → ℂ)) × (S.output.α → ℂ) where
  toFun q := (Param.P q, Param.D q, Param.I q, Param.c q, (Param.x q, Param.n q), Param.output q)
  invFun v := Param.mk v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1.1 v.2.2.2.2.1.2 v.2.2.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv q := Param.eta q
  right_inv _ := rfl

/-- **The dimension of a subspace given by conditions on the blocks** of the parameters. -/
theorem finrank_of_blocks {U : Submodule ℂ (Param S h d R → ℂ)} (AP : Submodule ℂ (Request h d → ℂ))
    (AD : Submodule ℂ (Coeff h d R → ℂ)) (AI : Submodule ℂ (S.equations.α → ℂ))
    (AC : Submodule ℂ ℂ) (AX : Submodule ℂ ((S.inputs.α → ℂ) × (S.inputs.α → ℂ)))
    (AO : Submodule ℂ (S.output.α → ℂ))
    (hU : ∀ q, q ∈ U ↔ Param.P q ∈ AP ∧ Param.D q ∈ AD ∧ Param.I q ∈ AI ∧ Param.c q ∈ AC ∧
      (Param.x q, Param.n q) ∈ AX ∧ Param.output q ∈ AO) :
    finrank ℂ U = finrank ℂ AP + finrank ℂ AD + finrank ℂ AI + finrank ℂ AC + finrank ℂ AX +
      finrank ℂ AO := by
  have hc : U = (AP.prod (AD.prod (AI.prod (AC.prod (AX.prod AO))))).comap
      (Param.splitEquiv (S := S) (h := h) (d := d) (R := R)).toLinearMap := by
    ext q
    rw [hU q]
    rfl
  rw [hc, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq, finrank_submodule_prod,
    finrank_submodule_prod, finrank_submodule_prod, finrank_submodule_prod,
    finrank_submodule_prod]
  ring

end Blocks

section Space

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R} {A : HodgeData S H}
  {arc : Bool} {b : Location A arc}

/-- The parameters of a row space whose presented vectors reach the dormant level `t`. -/
def dormantSpace (E : Extension b) (Sq : Submodule ℂ (Param S h d R → ℂ)) (t : ℤ) :
    Submodule ℂ (Param S h d R → ℂ) where
  carrier := {q | q ∈ Sq ∧ E.dormant t (Param.P q) (Param.D q) (Param.I q) (Param.c q)
    (Param.x q) (Param.n q) (Param.output q)}
  add_mem' := by
    rintro q q' ⟨hq, h₁, h₂, h₃, h₄⟩ ⟨hq', h₁', h₂', h₃', h₄'⟩
    refine ⟨Sq.add_mem hq hq', Submodule.add_mem _ h₁ h₁', ?_, fun hR => ?_, fun j hj => ?_⟩
    · exact (mem_dormantD_iff E.endpoint t _).1 (Submodule.add_mem _
        ((mem_dormantD_iff E.endpoint t _).2 h₂) ((mem_dormantD_iff E.endpoint t _).2 h₂'))
    · obtain ⟨a1, a2, a3, a4⟩ := h₃ hR
      obtain ⟨b1, b2, b3, b4⟩ := h₃' hR
      refine ⟨?_, ?_, ?_, ?_⟩
      · change Param.I q + Param.I q' = 0
        rw [a1, b1, add_zero]
      · change Param.c q + Param.c q' = 0
        rw [a2, b2, add_zero]
      · change Param.x q + Param.x q' = 0
        rw [a3, b3, add_zero]
      · change Param.n q + Param.n q' = 0
        rw [a4, b4, add_zero]
    · have ho : Param.output (q + q') =
          Param.output q - ((Param.output q' - Param.output q') - Param.output q') := by
        rw [sub_self, zero_sub, sub_neg_eq_add]
        rfl
      rw [ho]
      exact E.outputStep_sub h₄ (E.outputStep_sub (E.outputStep_sub h₄' h₄') h₄') j hj
  zero_mem' := by
    refine ⟨Sq.zero_mem, Submodule.zero_mem _, ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun j _ => ?_⟩
    · exact (mem_dormantD_iff E.endpoint t _).1 (Submodule.zero_mem _)
    · have h0 : Extension.out A (Param.output (0 : Param S h d R → ℂ)) = 0 := by
        change Extension.out A 0 = 0
        simp [Extension.out]
      simp [h0]
  smul_mem' := by
    rintro s q ⟨hq, h₁, h₂, h₃, h₄⟩
    refine ⟨Sq.smul_mem s hq, Submodule.smul_mem _ s h₁, ?_, fun hR => ?_, fun j hj => ?_⟩
    · exact (mem_dormantD_iff E.endpoint t _).1
        (Submodule.smul_mem _ s ((mem_dormantD_iff E.endpoint t _).2 h₂))
    · obtain ⟨a1, a2, a3, a4⟩ := h₃ hR
      refine ⟨?_, ?_, ?_, ?_⟩
      · change s • Param.I q = 0
        rw [a1, smul_zero]
      · change s * Param.c q = 0
        rw [a2, mul_zero]
      · change s • Param.x q = 0
        rw [a3, smul_zero]
      · change s • Param.n q = 0
        rw [a4, smul_zero]
    · have ho : Extension.out A (Param.output (s • q)) = s • Extension.out A (Param.output q) := by
        change Extension.out A (s • Param.output q) = _
        simp only [Extension.out, Pi.smul_apply, Finset.smul_sum, smul_monomial]
      have h0 := h₄ j hj
      rw [ho, map_smul]
      simp [h0]

/-- Membership in the dormant level of a row space. -/
theorem mem_dormantSpace {E : Extension b} {Sq : Submodule ℂ (Param S h d R → ℂ)} {t : ℤ}
    {q : Param S h d R → ℂ} :
    q ∈ dormantSpace E Sq t ↔ q ∈ Sq ∧ E.dormant t (Param.P q) (Param.D q) (Param.I q)
      (Param.c q) (Param.x q) (Param.n q) (Param.output q) :=
  Iff.rfl

/-- **Through level `0` the dormant level is the whole row space**, for a zero-output row. -/
theorem dormantSpace_of_nonpos (E : Extension b) {Sq : Submodule ℂ (Param S h d R → ℂ)}
    (hout : ∀ q ∈ Sq, Param.output q = 0) {t : ℤ} (ht : t ≤ 0) : dormantSpace E Sq t = Sq := by
  refine le_antisymm (fun q hq => hq.1) fun q hq => ⟨hq, ?_, fun μ ν hν => absurd hν (by omega),
    fun hR => absurd hR (by omega), fun j _ => ?_⟩
  · rw [coefficient_F_eq_top A arc (by omega)]
    trivial
  · rw [hout q hq]
    simp [Extension.out]

end Space

section Chart

open Classical

variable {S : MarkedWires.Shape} {K : Region} {h d R : ℕ} {L : FI}
  {c : MarkedWires.Central S K h d} {H : Ranks.Hodge h d R} {A : HodgeData S H}
  {arc : Bool} {b : Location A arc} {E : Extension b} {f : Display S} {energy : ℝ}
  {m : L.α → ℝ} {D : Type} [Fintype D]

/-- **The dormant levels of a presented row.** Each level of the pullback of the dormant flag by
the chart is the kernel level plus the parameters of the row space in the dormant level. -/
theorem finrank_pull_dormant (e : Presentation c L R) (g : CentralFlags e E f energy m)
    {Sq : Submodule ℂ (Param S h d R → ℂ)} {G : Matrix (ListIndex S) D ℂ}
    (hG : Function.Injective G.mulVec)
    (hrange : ∀ y, (∃ x, G *ᵥ x = y) ↔
      ∃ z, ∃ q ∈ Sq, y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z q) (t : ℤ) :
    finrank ℂ ((f.dormant t).comap G.mulVecLin) =
      finrank ℂ (e.kernel f.dormant t) + finrank ℂ (dormantSpace E Sq t) := by
  obtain ⟨Lv, hLv⟩ := exists_centralMatrix_leftInverse e
  have hk : (f.dormant t).comap (zPart ((centralMatrix e).map (Int.cast : ℤ → ℂ))) =
      e.kernel f.dormant t := by
    ext z
    simp only [Submodule.mem_comap, zPart_apply, centralMatrix_mulVec]
    rfl
  have hp : ((f.dormant t).comap G.mulVecLin).map (chartParams Lv G) = dormantSpace E Sq t := by
    ext q
    rw [mem_map_comap_chart hLv hrange _ q, mem_dormantSpace]
    simp_rw [centralMatrix_mulVec]
    exact and_congr_right fun _ => g.dormant t _ _ _ _ _ _ _
  rw [finrank_comap_chart hLv hG hrange, hk, hp, add_comm]

end Chart

section Rows

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R} {A : HodgeData S H}
  {arc : Bool} {b : Location A arc}

/-- The restriction on `P` of a preliminary mode: everything, the constant line, or zero. -/
def Preliminary.polySpace (h d : ℕ) : Preliminary → Submodule ℂ (Request h d → ℂ)
  | .full => ⊤
  | .constant => constantLine h d
  | .zero => ⊥
  | .scalar => ⊥

/-- `Restricted` outside the scalar mode: the condition on `P` is membership in `polySpace`. -/
theorem Preliminary.restricted_iff {mode : Preliminary} (hmode : mode ≠ .scalar)
    (keepI keepC keepX keepN : Bool) (q : Param S h d R → ℂ) :
    Restricted mode keepI keepC keepX keepN q ↔ Param.P q ∈ mode.polySpace h d ∧
      ((keepI = false → Param.I q = 0) ∧ (keepC = false → Param.c q = 0) ∧
        (keepX = false → Param.x q = 0) ∧ (keepN = false → Param.n q = 0)) := by
  unfold Restricted
  refine and_congr ?_ Iff.rfl
  cases mode
  · exact ⟨fun _ => Submodule.mem_top, fun _ => trivial⟩
  · rw [show Preliminary.polySpace h d .constant = constantLine h d from rfl, constantLine,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, by rw [ht, ← Pi.single_smul', smul_eq_mul, mul_one]⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, by rw [← ht, ← Pi.single_smul', smul_eq_mul, mul_one]⟩
  · exact (Submodule.mem_bot ℂ).symm
  · exact absurd rfl hmode

/-- **The dormant level of a zero-output row space, by blocks.** -/
theorem mem_dormantSpace_rowSpace (E : Extension b) {mode : Preliminary} (hmode : mode ≠ .scalar)
    (keepI keepC keepX keepN : Bool) (t : ℤ) (q : Param S h d R → ℂ) :
    q ∈ dormantSpace E (rowSpace mode keepI keepC keepX keepN) t ↔
      Param.P q ∈ ((A.coefficient arc).F (t - R) ⊓ mode.polySpace h d :
        Submodule ℂ (Request h d → ℂ)) ∧
      Param.D q ∈ (coordSub fun c : Coeff h d R => (R : ℤ) + c.2.degree < t).comap
        (centredCoeff E.endpoint) ∧
      Param.I q ∈ gateSub (S.equations.α → ℂ) (keepI = true ∧ t ≤ R) ∧
      Param.c q ∈ gateSub ℂ (keepC = true ∧ t ≤ R) ∧
      (Param.x q, Param.n q) ∈ (gateSub (S.inputs.α → ℂ) (keepX = true ∧ t ≤ R)).prod
        (gateSub (S.inputs.α → ℂ) (keepN = true ∧ t ≤ R)) ∧
      Param.output q ∈ (⊥ : Submodule ℂ (S.output.α → ℂ)) := by
  have gate : ∀ {M : Type} [AddCommGroup M] [Module ℂ M] (k : Bool) (v : M),
      ((k = false → v = 0) ∧ ((R : ℤ) < t → v = 0)) ↔ v ∈ gateSub M (k = true ∧ t ≤ R) := by
    intro M _ _ k v
    rw [mem_gateSub]
    constructor
    · rintro ⟨h1, h2⟩ hn
      by_cases hk : k = true
      · exact h2 (lt_of_not_ge fun ht => hn ⟨hk, ht⟩)
      · exact h1 (by simpa using hk)
    · intro hv
      exact ⟨fun hk => hv fun h => by simp [hk] at h, fun hR => hv fun h => by omega⟩
  rw [mem_dormantSpace]
  constructor
  · rintro ⟨⟨hr, ho⟩, h₁, h₂, h₃, -⟩
    obtain ⟨hm, hI, hC, hX, hN⟩ := (Preliminary.restricted_iff hmode _ _ _ _ q).1 hr
    exact ⟨⟨h₁, hm⟩, (mem_dormantD_iff _ _ _).2 h₂,
      (gate _ _).1 ⟨hI, fun hR => (h₃ hR).1⟩, (gate _ _).1 ⟨hC, fun hR => (h₃ hR).2.1⟩,
      ⟨(gate _ _).1 ⟨hX, fun hR => (h₃ hR).2.2.1⟩, (gate _ _).1 ⟨hN, fun hR => (h₃ hR).2.2.2⟩⟩,
      (Submodule.mem_bot ℂ).2 ho⟩
  · rintro ⟨⟨h₁, hP⟩, hD, hI, hC, ⟨hX, hN⟩, ho⟩
    have ho' : Param.output q = 0 := (Submodule.mem_bot ℂ).1 ho
    obtain ⟨hI1, hI2⟩ := (gate _ _).2 hI
    obtain ⟨hC1, hC2⟩ := (gate _ _).2 hC
    obtain ⟨hX1, hX2⟩ := (gate _ _).2 hX
    obtain ⟨hN1, hN2⟩ := (gate _ _).2 hN
    refine ⟨⟨(Preliminary.restricted_iff hmode _ _ _ _ q).2 ⟨hP, hI1, hC1, hX1, hN1⟩, ho'⟩, h₁,
      (mem_dormantD_iff _ _ _).1 hD, fun hR => ⟨hI2 hR, hC2 hR, hX2 hR, hN2 hR⟩, fun j _ => ?_⟩
    rw [ho']
    simp [Extension.out]

/-- **The dimension of the dormant level of a zero-output row space**: the restriction of `P`
against `F^(t − R)`, the coefficients `D (μ, ν)` with `t ≤ R + |ν|`, and through level `R` the
kept blocks `I`, `c`, `x`, `n`. -/
theorem finrank_dormantSpace_rowSpace (E : Extension b) {mode : Preliminary}
    (hmode : mode ≠ .scalar) (keepI keepC keepX keepN : Bool) (t : ℤ) :
    finrank ℂ (dormantSpace E (rowSpace (S := S) (h := h) (d := d) (R := R) mode keepI keepC
        keepX keepN) t) =
      finrank ℂ ((A.coefficient arc).F (t - R) ⊓ mode.polySpace h d :
        Submodule ℂ (Request h d → ℂ)) +
      Fintype.card (Request h d) *
        (Finset.univ.filter fun ν : Request h (R - 1) => t ≤ (R : ℤ) + ν.degree).card +
      if t ≤ R then (if keepI then Fintype.card S.equations.α else 0) + (if keepC then 1 else 0) +
        (if keepX then Fintype.card S.inputs.α else 0) +
        (if keepN then Fintype.card S.inputs.α else 0) else 0 := by
  rw [finrank_of_blocks _ _ _ _ _ _ (mem_dormantSpace_rowSpace E hmode keepI keepC keepX keepN t),
    finrank_dormantD, finrank_submodule_prod, finrank_gateSub, finrank_gateSub, finrank_gateSub,
    finrank_gateSub, finrank_bot, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card,
    Module.finrank_self]
  by_cases ht : t ≤ R <;> cases keepI <;> cases keepC <;> cases keepX <;> cases keepN <;>
    simp [ht] <;> ring

/-- **The dormant level of the arc row `G`, by blocks**: `P(0) = 0`, no `c`, `n = −x`, zero
output. -/
theorem mem_dormantSpace_arcSpace (E : Extension b) (t : ℤ) (q : Param S h d R → ℂ) :
    q ∈ dormantSpace E arcSpace t ↔
      Param.P q ∈ ((A.coefficient arc).F (t - R) ⊓ LinearMap.ker (constantCoefficient h d) :
        Submodule ℂ (Request h d → ℂ)) ∧
      Param.D q ∈ (coordSub fun c : Coeff h d R => (R : ℤ) + c.2.degree < t).comap
        (centredCoeff E.endpoint) ∧
      Param.I q ∈ gateSub (S.equations.α → ℂ) (t ≤ R) ∧
      Param.c q ∈ (⊥ : Submodule ℂ ℂ) ∧
      (Param.x q, Param.n q) ∈ negPairs S.inputs.α (t ≤ R) ∧
      Param.output q ∈ (⊥ : Submodule ℂ (S.output.α → ℂ)) := by
  rw [mem_dormantSpace, mem_negPairs, mem_gateSub, Submodule.mem_bot, Submodule.mem_bot]
  constructor
  · rintro ⟨⟨hP, hc, hn, ho⟩, h₁, h₂, h₃, -⟩
    exact ⟨⟨h₁, hP⟩, (mem_dormantD_iff _ _ _).2 h₂, fun ht => (h₃ (by omega)).1, hc,
      ⟨hn, fun ht => (h₃ (by omega)).2.2.1⟩, ho⟩
  · rintro ⟨⟨h₁, hP⟩, hD, hI, hc, ⟨hn, hx⟩, ho⟩
    refine ⟨⟨hP, hc, hn, ho⟩, h₁, (mem_dormantD_iff _ _ _).1 hD, fun hR => ?_, fun j _ => ?_⟩
    · have hx0 := hx (by omega)
      refine ⟨hI (by omega), hc, hx0, ?_⟩
      rw [hn, hx0, neg_zero]
    · rw [ho]
      simp [Extension.out]

end Rows

section Counts

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R} {A : HodgeData S H}

/-- The coefficients `D (μ, ν)` with dormant index `R + |ν|` at least `t`. -/
theorem card_dormantD_levels (t : ℤ) :
    (Finset.univ.filter fun ν : Request h (R - 1) => t ≤ (R : ℤ) + ν.degree).card =
      (Finset.univ.filter fun ν : Request h (R - 1) => t ≤ ((R + ν.degree : ℕ) : ℤ)).card := by
  simp only [Nat.cast_add]

/-- The requests with dormant index `R + p(ν)` at least `t`. -/
theorem card_dormantP_levels (t : ℤ) :
    (Finset.univ.filter fun ν : Request h d => t - R ≤ (H.p ν : ℤ)).card =
      (Finset.univ.filter fun ν : Request h d => t ≤ ((R + H.p ν : ℕ) : ℤ)).card := by
  congr 1
  ext ν
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  push_cast
  omega

/-- A block of dormant index `R`. -/
theorem card_levels_const (X : Type) [Fintype X] (t : ℤ) :
    (if t ≤ R then Fintype.card X else 0) =
      (Finset.univ.filter fun _ : X => t ≤ (R : ℤ)).card := by
  split_ifs with ht
  · rw [Finset.filter_true_of_mem fun _ _ => ht, Finset.card_univ]
  · rw [Finset.filter_false_of_mem fun _ _ => ht, Finset.card_empty]

variable {arc : Bool} {b : Location A arc}

/-- **The dormant levels of the row `PI`** (`.full`, keeping `I`): `P_ν` has dormant index
`R + p(ν)`, `D (μ, ν)` has `R + |ν|`, and `I` has `R`. -/
theorem finrank_dormant_start (E : Extension b) (t : ℤ) :
    finrank ℂ (dormantSpace E (rowSpace (S := S) (h := h) (d := d) (R := R) .full true false
        false false) t) =
      (Finset.univ.filter fun ν : Request h d => t ≤ ((R + H.p ν : ℕ) : ℤ)).card +
      Fintype.card (Request h d) *
        (Finset.univ.filter fun ν : Request h (R - 1) => t ≤ ((R + ν.degree : ℕ) : ℤ)).card +
      (Finset.univ.filter fun _ : S.equations.α => t ≤ (R : ℤ)).card := by
  rw [finrank_dormantSpace_rowSpace E (fun h => Preliminary.noConfusion h),
    ← card_levels_const (R := R) S.equations.α t, card_dormantD_levels,
    show Preliminary.polySpace h d .full = ⊤ from rfl, inf_top_eq, finrank_coefficient_F,
    card_dormantP_levels]
  simp

/-- **The dormant levels of the row `I`** (`.zero`, keeping `I`): `D (μ, ν)` has dormant index
`R + |ν|`, and `I` has `R`. -/
theorem finrank_dormant_last (E : Extension b) (t : ℤ) :
    finrank ℂ (dormantSpace E (rowSpace (S := S) (h := h) (d := d) (R := R) .zero true false
        false false) t) =
      Fintype.card (Request h d) *
        (Finset.univ.filter fun ν : Request h (R - 1) => t ≤ ((R + ν.degree : ℕ) : ℤ)).card +
      (Finset.univ.filter fun _ : S.equations.α => t ≤ (R : ℤ)).card := by
  rw [finrank_dormantSpace_rowSpace E (fun h => Preliminary.noConfusion h),
    ← card_levels_const (R := R) S.equations.α t, card_dormantD_levels,
    show Preliminary.polySpace h d .zero = ⊥ from rfl, inf_bot_eq, finrank_bot]
  simp

/-- **The dormant levels of the row `P_c`** (`.constant`): the constant line has dormant index
`R`, and `D (μ, ν)` has `R + |ν|`. -/
theorem finrank_dormant_pc (E : Extension b) (t : ℤ) :
    finrank ℂ (dormantSpace E (rowSpace (S := S) (h := h) (d := d) (R := R) .constant false false
        false false) t) =
      (Finset.univ.filter fun _ : Unit => t ≤ (R : ℤ)).card +
      Fintype.card (Request h d) *
        (Finset.univ.filter fun ν : Request h (R - 1) => t ≤ ((R + ν.degree : ℕ) : ℤ)).card := by
  rw [finrank_dormantSpace_rowSpace E (fun h => Preliminary.noConfusion h),
    ← card_levels_const (R := R) _ t, card_dormantD_levels,
    show Preliminary.polySpace h d .constant = constantLine h d from rfl,
    finrank_inf_constantLine]
  by_cases ht : t ≤ R
  · simp [ht, show t - R ≤ 0 by omega]
  · simp [ht, show ¬t - R ≤ 0 by omega]

/-- **The dormant levels of the row `P_c C`** (`.constant`, keeping `c`): the constant line and
`c` have dormant index `R`, and `D (μ, ν)` has `R + |ν|`. -/
theorem finrank_dormant_pcC (E : Extension b) (t : ℤ) :
    finrank ℂ (dormantSpace E (rowSpace (S := S) (h := h) (d := d) (R := R) .constant false true
        false false) t) =
      (Finset.univ.filter fun _ : Unit ⊕ Unit => t ≤ (R : ℤ)).card +
      Fintype.card (Request h d) *
        (Finset.univ.filter fun ν : Request h (R - 1) => t ≤ ((R + ν.degree : ℕ) : ℤ)).card := by
  rw [finrank_dormantSpace_rowSpace E (fun h => Preliminary.noConfusion h),
    ← card_levels_const (R := R) _ t, card_dormantD_levels,
    show Preliminary.polySpace h d .constant = constantLine h d from rfl,
    finrank_inf_constantLine]
  by_cases ht : t ≤ R
  · simp [ht, show t - R ≤ 0 by omega]
    ring
  · simp [ht, show ¬t - R ≤ 0 by omega]

/-- **The dormant levels of the arc row `G`**: on the hyperplane `P(0) = 0` the requests keep
their dormant indices `R + p(ν)` except for one of index `R + e_d`, `D (μ, ν)` has `R + |ν|`, and
`I` and the pair `n = −x` have `R`. -/
theorem finrank_dormant_ph {b : Location A true} (E : Extension b) (t : ℤ) :
    finrank ℂ (dormantSpace E (arcSpace (S := S) (h := h) (d := d) (R := R)) t) +
        (Finset.univ.filter fun _ : Unit => t ≤ ((R + H.omitted : ℕ) : ℤ)).card =
      (Finset.univ.filter fun ν : Request h d => t ≤ ((R + H.p ν : ℕ) : ℤ)).card +
      Fintype.card (Request h d) *
        (Finset.univ.filter fun ν : Request h (R - 1) => t ≤ ((R + ν.degree : ℕ) : ℤ)).card +
      (Finset.univ.filter fun _ : S.equations.α ⊕ S.inputs.α => t ≤ (R : ℤ)).card := by
  rw [finrank_of_blocks _ _ _ _ _ _ (mem_dormantSpace_arcSpace E t), finrank_dormantD,
    finrank_gateSub, finrank_negPairs, finrank_bot, finrank_bot, finrank_fintype_fun_eq_card,
    ← card_levels_const (R := R + H.omitted) Unit t, Fintype.card_unit,
    ← card_levels_const (R := R) (S.equations.α ⊕ S.inputs.α) t, Fintype.card_sum,
    card_dormantD_levels, ← card_dormantP_levels, ← finrank_inf_ker_constantCoefficient A (t - R)]
  have hif : (t - R ≤ (H.omitted : ℤ)) = (t ≤ ((R + H.omitted : ℕ) : ℤ)) :=
    propext (by push_cast; omega)
  simp only [hif]
  by_cases ht : t ≤ R
  · simp [ht]
    ring
  · simp [ht]
    ring

end Counts

section Sums

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R} {A : HodgeData S H}

/-- `sum_card_levels` with real values. -/
theorem sum_card_levels_real {B : Type} [Fintype B] (lev : B → ℕ) {n : ℕ} (hn : ∀ b, lev b ≤ n) :
    ∑ t ∈ Finset.Icc 1 (n : ℤ),
      ((Finset.univ.filter fun b => t ≤ (lev b : ℤ)).card : ℝ) = ∑ b, (lev b : ℝ) := by
  exact_mod_cast sum_card_levels lev hn

/-- The Hodge index of a request is at most `d`. -/
theorem hodge_p_le (ν : Request h d) : H.p ν ≤ d := by
  have := H.weight ν
  have := ν.degree_le
  omega

variable {arc : Bool} {b : Location A arc}

/-- **The dormant parameter sum of the row `PI`**, the dormant half of the last term of
`gross_eq_add_of_finrank`. -/
theorem sum_dormant_start (E : Extension b) {n : ℕ} (hn : R + max d (R - 1) ≤ n) :
    ∑ t ∈ Finset.Icc 1 (n : ℤ), (finrank ℂ (dormantSpace E (rowSpace (S := S) (h := h) (d := d)
        (R := R) .full true false false false) t) : ℝ) =
      ∑ ν : Request h d, ((R + H.p ν : ℕ) : ℝ) +
      Fintype.card (Request h d) * ∑ ν : Request h (R - 1), ((R + ν.degree : ℕ) : ℝ) +
      Fintype.card S.equations.α * (R : ℝ) := by
  have hsum : ∑ t ∈ Finset.Icc 1 (n : ℤ), (finrank ℂ (dormantSpace E (rowSpace (S := S)
      (h := h) (d := d) (R := R) .full true false false false) t) : ℝ) =
      ∑ t ∈ Finset.Icc 1 (n : ℤ),
        ((Finset.univ.filter fun ν : Request h d => t ≤ ((R + H.p ν : ℕ) : ℤ)).card : ℝ) +
      Fintype.card (Request h d) * ∑ t ∈ Finset.Icc 1 (n : ℤ),
        ((Finset.univ.filter fun ν : Request h (R - 1) =>
          t ≤ ((R + ν.degree : ℕ) : ℤ)).card : ℝ) +
      ∑ t ∈ Finset.Icc 1 (n : ℤ),
        ((Finset.univ.filter fun _ : S.equations.α => t ≤ (R : ℤ)).card : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact_mod_cast finrank_dormant_start E t
  rw [hsum, sum_card_levels_real (fun ν : Request h d => R + H.p ν)
      (fun ν => by have := hodge_p_le (H := H) ν; omega),
    sum_card_levels_real (fun ν : Request h (R - 1) => R + ν.degree)
      (fun ν => by have := ν.degree_le; omega),
    sum_card_levels_real (fun _ : S.equations.α => R) (fun _ => by omega),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The dormant parameter sum of the row `I`.** -/
theorem sum_dormant_last (E : Extension b) {n : ℕ} (hn : R + (R - 1) ≤ n) :
    ∑ t ∈ Finset.Icc 1 (n : ℤ), (finrank ℂ (dormantSpace E (rowSpace (S := S) (h := h) (d := d)
        (R := R) .zero true false false false) t) : ℝ) =
      Fintype.card (Request h d) * ∑ ν : Request h (R - 1), ((R + ν.degree : ℕ) : ℝ) +
      Fintype.card S.equations.α * (R : ℝ) := by
  have hsum : ∑ t ∈ Finset.Icc 1 (n : ℤ), (finrank ℂ (dormantSpace E (rowSpace (S := S)
      (h := h) (d := d) (R := R) .zero true false false false) t) : ℝ) =
      Fintype.card (Request h d) * ∑ t ∈ Finset.Icc 1 (n : ℤ),
        ((Finset.univ.filter fun ν : Request h (R - 1) =>
          t ≤ ((R + ν.degree : ℕ) : ℤ)).card : ℝ) +
      ∑ t ∈ Finset.Icc 1 (n : ℤ),
        ((Finset.univ.filter fun _ : S.equations.α => t ≤ (R : ℤ)).card : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact_mod_cast finrank_dormant_last E t
  rw [hsum, sum_card_levels_real (fun ν : Request h (R - 1) => R + ν.degree)
      (fun ν => by have := ν.degree_le; omega),
    sum_card_levels_real (fun _ : S.equations.α => R) (fun _ => by omega),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The dormant parameter sum of the row `P_c`.** -/
theorem sum_dormant_pc (E : Extension b) {n : ℕ} (hn : R + (R - 1) ≤ n) :
    ∑ t ∈ Finset.Icc 1 (n : ℤ), (finrank ℂ (dormantSpace E (rowSpace (S := S) (h := h) (d := d)
        (R := R) .constant false false false false) t) : ℝ) =
      (R : ℝ) + Fintype.card (Request h d) * ∑ ν : Request h (R - 1), ((R + ν.degree : ℕ) : ℝ) := by
  have hsum : ∑ t ∈ Finset.Icc 1 (n : ℤ), (finrank ℂ (dormantSpace E (rowSpace (S := S)
      (h := h) (d := d) (R := R) .constant false false false false) t) : ℝ) =
      ∑ t ∈ Finset.Icc 1 (n : ℤ),
        ((Finset.univ.filter fun _ : Unit => t ≤ (R : ℤ)).card : ℝ) +
      Fintype.card (Request h d) * ∑ t ∈ Finset.Icc 1 (n : ℤ),
        ((Finset.univ.filter fun ν : Request h (R - 1) =>
          t ≤ ((R + ν.degree : ℕ) : ℤ)).card : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact_mod_cast finrank_dormant_pc E t
  rw [hsum, sum_card_levels_real (fun ν : Request h (R - 1) => R + ν.degree)
      (fun ν => by have := ν.degree_le; omega),
    sum_card_levels_real (fun _ : Unit => R) (fun _ => by omega),
    Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul]

/-- **The dormant parameter sum of the row `P_c C`.** -/
theorem sum_dormant_pcC (E : Extension b) {n : ℕ} (hn : R + (R - 1) ≤ n) :
    ∑ t ∈ Finset.Icc 1 (n : ℤ), (finrank ℂ (dormantSpace E (rowSpace (S := S) (h := h) (d := d)
        (R := R) .constant false true false false) t) : ℝ) =
      2 * (R : ℝ) +
        Fintype.card (Request h d) * ∑ ν : Request h (R - 1), ((R + ν.degree : ℕ) : ℝ) := by
  have hsum : ∑ t ∈ Finset.Icc 1 (n : ℤ), (finrank ℂ (dormantSpace E (rowSpace (S := S)
      (h := h) (d := d) (R := R) .constant false true false false) t) : ℝ) =
      ∑ t ∈ Finset.Icc 1 (n : ℤ),
        ((Finset.univ.filter fun _ : Unit ⊕ Unit => t ≤ (R : ℤ)).card : ℝ) +
      Fintype.card (Request h d) * ∑ t ∈ Finset.Icc 1 (n : ℤ),
        ((Finset.univ.filter fun ν : Request h (R - 1) =>
          t ≤ ((R + ν.degree : ℕ) : ℤ)).card : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact_mod_cast finrank_dormant_pcC E t
  rw [hsum, sum_card_levels_real (fun ν : Request h (R - 1) => R + ν.degree)
      (fun ν => by have := ν.degree_le; omega),
    sum_card_levels_real (fun _ : Unit ⊕ Unit => R) (fun _ => by omega),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Fintype.card_sum, Fintype.card_unit]
  push_cast
  ring

/-- **The dormant parameter sum of the arc row `G`**: one request of index `R + e_d` is lost on
the hyperplane `P(0) = 0`. -/
theorem sum_dormant_ph {b : Location A true} (E : Extension b) {n : ℕ}
    (hn : R + max d (R - 1) ≤ n) :
    ∑ t ∈ Finset.Icc 1 (n : ℤ),
        (finrank ℂ (dormantSpace E (arcSpace (S := S) (h := h) (d := d) (R := R)) t) : ℝ) +
        ((R + H.omitted : ℕ) : ℝ) =
      ∑ ν : Request h d, ((R + H.p ν : ℕ) : ℝ) +
      Fintype.card (Request h d) * ∑ ν : Request h (R - 1), ((R + ν.degree : ℕ) : ℝ) +
      (Fintype.card S.equations.α + Fintype.card S.inputs.α) * (R : ℝ) := by
  have hsum : ∑ t ∈ Finset.Icc 1 (n : ℤ),
      (finrank ℂ (dormantSpace E (arcSpace (S := S) (h := h) (d := d) (R := R)) t) : ℝ) +
      ∑ t ∈ Finset.Icc 1 (n : ℤ),
        ((Finset.univ.filter fun _ : Unit => t ≤ ((R + H.omitted : ℕ) : ℤ)).card : ℝ) =
      ∑ t ∈ Finset.Icc 1 (n : ℤ),
        ((Finset.univ.filter fun ν : Request h d => t ≤ ((R + H.p ν : ℕ) : ℤ)).card : ℝ) +
      Fintype.card (Request h d) * ∑ t ∈ Finset.Icc 1 (n : ℤ),
        ((Finset.univ.filter fun ν : Request h (R - 1) =>
          t ≤ ((R + ν.degree : ℕ) : ℤ)).card : ℝ) +
      ∑ t ∈ Finset.Icc 1 (n : ℤ),
        ((Finset.univ.filter fun _ : S.equations.α ⊕ S.inputs.α => t ≤ (R : ℤ)).card : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact_mod_cast finrank_dormant_ph E t
  rw [sum_card_levels_real (fun _ : Unit => R + H.omitted)
      (fun _ => by have := H.omitted_le; omega),
    sum_card_levels_real (fun ν : Request h d => R + H.p ν)
      (fun ν => by have := hodge_p_le (H := H) ν; omega),
    sum_card_levels_real (fun ν : Request h (R - 1) => R + ν.degree)
      (fun ν => by have := ν.degree_le; omega),
    sum_card_levels_real (fun _ : S.equations.α ⊕ S.inputs.α => R) (fun _ => by omega)] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, Fintype.card_sum, one_smul,
    nsmul_eq_mul] at hsum
  rw [hsum]
  push_cast
  ring

end Sums

end
end SectionConjecture.LogBound.JointPlan.Centres
