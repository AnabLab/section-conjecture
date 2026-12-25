import SectionConjecture.LogBound.JointPlan.Centres.Counts

/-!
# The rank of the effect on each row

Lemma 17.1 (`lem:table`), `blueprint/Proof-RankTable.md`, "The ten rows" and "Which rank is being
measured?". `Counts.lean` reduces the count of each row at order `j + 1` to the rank of the effect
`b.effectL j` on the parameters of the row. Here these ranks are computed in the joint jets
`Ambient.Joint`, which the Hodge data identify with the slice `H.costs.jets j`:

* `I`: the equation columns span the Taylor images of the equation multiples, whose dimension is
  the charge `c_j` (`JetData.equation_rank`);
* `P_c` and `C`: the constant column is not zero (`Location.constant_effect`,
  `Outputs.matchesRows_single`);
* `CX`: the effect is onto the joint jets, of the dimension of `J_i(x) + J_i(t)`. The Taylor
  images of the monomials of degree below `R` span the point jets (`Ambient.ideal` for the list
  `{1}`), and `t ^ (i + 1)` is a combination of the powers of `t + θ` (`add_pow`);
* `PI`: all effects lie in the point summand, of dimension `x_j` (`JetData.point_rank`);
* `P_c C`: all effects are constant;
* `G` on the arc: all effects vanish after the arc substitution (`Location.graph_effect`), whose
  image is the time summand of dimension `j + 1`;
* `CN` on the arc: all effects lie in the time summand.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds Groups FlagInterpolation
open Matrix Module

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R} {A : HodgeData S H}

section Dimensions

/-- The point summand has the dimension of the point jets. -/
theorem finrank_ambient_point (σ : Type) [Finite σ] (n : ℕ) :
    finrank ℂ (Ambient.point σ n) = finrank ℂ (Ambient.Space ℂ σ (n + 1)) := by
  let := Ambient.finite σ (n + 1)
  unfold Ambient.point
  rw [(Submodule.prodEquiv _ _).finrank_eq, finrank_prod, finrank_top, finrank_bot, add_zero]

/-- The sum of the point and time summands of the slice is the whole joint space. -/
theorem finrank_both (j : Fin R) :
    finrank ℂ (H.costs.jets j).both = finrank ℂ (Ambient.Joint A.jets.pointVariables.α j.val) := by
  let := Ambient.finite A.jets.pointVariables.α (j.val + 1)
  have hb : ((H.jets j).point ⊔ (H.jets j).time).map (A.jets.commonCoordinates j).toLinearMap =
      ⊤ := by
    rw [Submodule.map_sup, A.jets.commonPoint, A.jets.commonTime, JetArc.point_sup_time]
  have he := (A.jets.commonCoordinates j).finrank_map_eq ((H.jets j).point ⊔ (H.jets j).time)
  rw [hb, finrank_top] at he
  exact he.symm

/-- The time correction of the arc is a projection onto the time summand. -/
theorem range_timeCorrection {σ : Type} {n : ℕ} (a : JetArc σ n) :
    LinearMap.range a.timeCorrection = Ambient.time σ n := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact (a.arc.substitute v).property
  · intro v hv
    exact ⟨v, congrArg Subtype.val (a.arc.fixed ⟨v, hv⟩)⟩

/-- The kernel of the time correction has codimension `n + 1`. -/
theorem finrank_ker_timeCorrection {σ : Type} [Finite σ] {n : ℕ} (a : JetArc σ n) :
    finrank ℂ (LinearMap.ker a.timeCorrection) + (n + 1) =
      finrank ℂ (Ambient.Joint σ n) := by
  let := Ambient.finite σ (n + 1)
  have h := a.timeCorrection.finrank_range_add_finrank_ker
  rw [range_timeCorrection, Ambient.time_dim] at h
  omega

end Dimensions

namespace Location

variable {arc : Bool} (b : Location A arc) (j : Fin R)

theorem polynomial_zero : polynomial (0 : Request h d → ℂ) = 0 := by
  simp [polynomial]

/-- The effect of the constant `C` alone is the constant column. -/
theorem effect_constant (c : ℂ) :
    b.effect j 0 0 c 0 0 = JetArc.constantColumn A.jets.pointVariables.α j.val c := by
  simp [effect, polynomial_zero, JetArc.pointColumn]

/-- The effect of one equation column. -/
theorem effect_equation (k : S.equations.α) :
    b.effect j 0 (Pi.single k 1) 0 0 0 = b.equation j k := by
  classical
  have hc : JetArc.constantColumn A.jets.pointVariables.α j.val 0 = 0 := by
    simp only [JetArc.constantColumn, map_zero]
    rfl
  simp [effect, polynomial_zero, hc, JetArc.pointColumn, Pi.single_apply, ite_smul]

/-- The effect of one input column. -/
theorem effect_input (k : S.inputs.α) :
    b.effect j 0 0 0 (Pi.single k 1) 0 = b.input j k := by
  classical
  have hc : JetArc.constantColumn A.jets.pointVariables.α j.val 0 = 0 := by
    simp only [JetArc.constantColumn, map_zero]
    rfl
  simp [effect, polynomial_zero, hc, JetArc.pointColumn, Pi.single_apply, ite_smul]

theorem constantColumn_ne_zero :
    JetArc.constantColumn A.jets.pointVariables.α j.val 1 ≠ 0 := by
  intro h0
  have h1 := congrArg Prod.fst h0
  change algebraMap ℂ (Ambient.Space ℂ A.jets.pointVariables.α (j.val + 1)) 1 = 0 at h1
  rw [map_one] at h1
  exact Ambient.one_ne _ _ h1

end Location

section Upper

variable {arc : Bool} {b : Location A arc} (E : Extension b) (j : Fin R)

/-- A submodule containing a nonzero vector has positive dimension. -/
theorem one_le_finrank_of_mem {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {N : Submodule ℂ V} {v : V} (hv : v ∈ N) (h0 : v ≠ 0) : 1 ≤ finrank ℂ N := by
  rw [Nat.one_le_iff_ne_zero]
  intro hN
  rw [Submodule.finrank_eq_zero] at hN
  rw [hN] at hv
  exact h0 ((Submodule.mem_bot ℂ).1 hv)

/-- **`P_c`.** The constant line has a matching coefficient vector and a nonzero effect. -/
theorem pc_rank : 1 ≤ finrank ℂ ((matchSpace E (rowSpace (S := S) (h := h) (d := d) (R := R)
    .constant false false false false) j).map (b.effectL j)) := by
  let := Ambient.finite A.jets.pointVariables.α (j.val + 1)
  let q : Param S h d R → ℂ := Param.mk (Pi.single (DigitBlocks.origin h d) 1)
    (Pi.single (DigitBlocks.origin h d, DigitBlocks.origin h (R - 1)) 1) 0 0 0 0 0
  have hq : q ∈ matchSpace E (rowSpace .constant false false false false) j :=
    ⟨⟨⟨⟨1, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, rfl⟩,
      fun i _ => Outputs.matchesRows_single E i 1⟩
  refine one_le_finrank_of_mem ⟨q, hq, rfl⟩ ?_
  change b.effect j (Pi.single (DigitBlocks.origin h d) 1) 0 0 0 0 ≠ 0
  rw [b.constant_effect, b.effect_constant]
  exact Location.constantColumn_ne_zero j

/-- **`C`.** The constant column is not zero. -/
theorem c_rank : 1 ≤ finrank ℂ ((rowSpace (S := S) (h := h) (d := d) (R := R)
    .scalar false true false false).map (b.effectL j)) := by
  let := Ambient.finite A.jets.pointVariables.α (j.val + 1)
  let q : Param S h d R → ℂ := Param.mk 0 0 0 1 0 0 0
  have hq : q ∈ rowSpace (S := S) (h := h) (d := d) (R := R) .scalar false true false false :=
    ⟨⟨⟨rfl, rfl, rfl⟩, fun _ => rfl, fun h => Bool.noConfusion h, fun _ => rfl, fun _ => rfl⟩,
      rfl⟩
  refine one_le_finrank_of_mem ⟨q, hq, rfl⟩ ?_
  change b.effect j 0 0 1 0 0 ≠ 0
  rw [b.effect_constant]
  exact Location.constantColumn_ne_zero j

/-- **`I`.** At the common centre the equation columns span the Taylor images of the equation
multiples, whose dimension is the charge `c_j`. -/
theorem equations_rank {b : Location A false} (E : Extension b) (j : Fin R) :
    (H.costs.jets j).c ≤ finrank ℂ ((matchSpace E (rowSpace (S := S) (h := h) (d := d) (R := R)
      .zero true false false false) j).map (b.effectL j)) := by
  classical
  let := Ambient.finite A.jets.pointVariables.α (j.val + 1)
  rw [A.jets.equation_rank j]
  let ι := LinearMap.inl ℂ (Ambient.Space ℂ A.jets.pointVariables.α (j.val + 1))
    (Fin j.val → ℂ)
  have hspan : (Submodule.span ℂ (Set.range (Ambient.taylor (j.val + 1) A.jets.common ∘
      A.jets.equationColumn))).map ι ≤
      (matchSpace E (rowSpace .zero true false false false) j).map (b.effectL j) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨Param.mk 0 0 (Pi.single k 1) 0 0 0 0,
      ⟨⟨⟨rfl, fun h => Bool.noConfusion h, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, rfl⟩,
        fun i _ => E.matchesRows_zero i⟩, ?_⟩
    change b.effect j 0 (Pi.single k 1) 0 0 0 = _
    rw [b.effect_equation]
    simp [Location.equation, Location.point, JetArc.polynomialColumn, JetArc.pointColumn, ι]
  have hinj : Function.Injective ι := LinearMap.inl_injective
  rw [(Submodule.equivMapOfInjective ι hinj _).finrank_eq]
  exact Submodule.finrank_mono hspan

end Upper

section CX

variable {b : Location A false} (j : Fin R)

theorem cx_input_mem (k : S.inputs.α) :
    b.input j k ∈ (rowSpace (S := S) (h := h) (d := d) (R := R)
      .scalar false true true false).map (b.effectL j) :=
  ⟨Param.mk 0 0 0 0 (Pi.single k 1) 0 0, ⟨⟨⟨rfl, rfl, rfl⟩, fun _ => rfl,
    fun h => Bool.noConfusion h, fun h => Bool.noConfusion h, fun _ => rfl⟩, rfl⟩,
    b.effect_input j k⟩

theorem cx_constant_mem :
    JetArc.constantColumn A.jets.pointVariables.α j.val 1 ∈
      (rowSpace (S := S) (h := h) (d := d) (R := R)
        .scalar false true true false).map (b.effectL j) :=
  ⟨Param.mk 0 0 0 1 0 0 0, ⟨⟨⟨rfl, rfl, rfl⟩, fun _ => rfl, fun h => Bool.noConfusion h,
    fun _ => rfl, fun _ => rfl⟩, rfl⟩, b.effect_constant j 1⟩

/-- The Taylor images of the monomials of degree below `R` span the point jets of order
`j + 1 ≤ R` (`Ambient.ideal` for the list `{1}`). -/
theorem span_taylor_monomials :
    Submodule.span ℂ (Set.range (Ambient.taylor (j.val + 1) A.jets.common ∘
      Equations.Jet.equations R (fun _ : Unit => (1 : MvPolynomial A.jets.pointVariables.α ℂ)))) =
      ⊤ := by
  change Ambient.span (j.val + 1) R A.jets.common _ = ⊤
  rw [Ambient.ideal (j.val + 1) R A.jets.common _ (by omega)]
  have h1 : Ideal.span (Set.range (Ambient.taylor (j.val + 1) A.jets.common ∘
      (fun _ : Unit => (1 : MvPolynomial A.jets.pointVariables.α ℂ)))) = ⊤ :=
    (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨(), map_one _⟩)
  rw [h1]
  rfl

/-- **`CX`, the point summand.** -/
theorem cx_point_mem (s : Ambient.Space ℂ A.jets.pointVariables.α (j.val + 1)) :
    JetArc.pointColumn s ∈ (rowSpace (S := S) (h := h) (d := d) (R := R)
      .scalar false true true false).map (b.effectL j) := by
  have hs : s ∈ Submodule.span ℂ (Set.range (Ambient.taylor (j.val + 1) A.jets.common ∘
      Equations.Jet.equations R (fun _ : Unit => (1 : MvPolynomial A.jets.pointVariables.α ℂ))))
      := by
    rw [span_taylor_monomials j]
    trivial
  induction hs using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨⟨⟨m, hm⟩, u⟩, rfl⟩ := hs
    simp only [Function.comp_apply, Equations.Jet.equations, mul_one]
    by_cases h0 : m = 0
    · subst h0
      have h1 : Ambient.taylor (j.val + 1) A.jets.common (monomial (0 : _ →₀ ℕ) (1 : ℂ)) = 1 := by
        rw [monomial_zero', C_1, map_one]
      rw [h1]
      have := cx_constant_mem (b := b) j
      simpa [JetArc.constantColumn] using this
    · have hpos : 0 < m.degree := by
        rcases Nat.eq_zero_or_pos m.degree with hd | hd
        · exact absurd ((Finsupp.degree_eq_zero_iff m).1 hd) h0
        · exact hd
      let k := A.jets.inputColumns.symm (.inl ⟨m, hpos, hm⟩)
      have hk : b.input j k = b.inputScale k • JetArc.pointColumn
          (Ambient.taylor (j.val + 1) A.jets.common (monomial m 1)) := by
        simp [Location.input, k, Location.point, JetArc.polynomialColumn]
      have hmem := cx_input_mem (b := b) j k
      rw [hk] at hmem
      have := Submodule.smul_mem _ (b.inputScale k)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ (b.inputScale_ne k), one_smul] at this
  | zero => exact zero_mem _
  | add x y _ _ hx hy =>
    rw [pointColumn_add]
    exact add_mem hx hy
  | smul t x _ hx =>
    rw [pointColumn_smul]
    exact Submodule.smul_mem _ t hx

/-- **`CX`, the time powers** of degree below `R`, with the constant for degree `0`. -/
theorem cx_timePower_mem (l : ℕ) (hl : l < R) :
    JetArc.timePower A.jets.pointVariables.α j.val b.theta l ∈
      (rowSpace (S := S) (h := h) (d := d) (R := R)
        .scalar false true true false).map (b.effectL j) := by
  rcases l with _ | l
  · have h1 : JetArc.timePower A.jets.pointVariables.α j.val b.theta 0 =
        JetArc.constantColumn A.jets.pointVariables.α j.val 1 := by
      have hc := TimeJet.inJoint_constant A.jets.pointVariables.α j.val 1
      rw [map_one] at hc
      simp only [JetArc.timePower, pow_zero, map_one]
      rw [hc]
      simp [JetArc.constantColumn, JetArc.pointColumn]
    rw [h1]
    exact cx_constant_mem j
  · let k := A.jets.inputColumns.symm (.inr ⟨l, by omega⟩)
    have hk : b.input j k =
        b.inputScale k • JetArc.timePower A.jets.pointVariables.α j.val b.theta (l + 1) := by
      simp [Location.input, k]
    have hmem := cx_input_mem (b := b) j k
    rw [hk] at hmem
    have := Submodule.smul_mem _ (b.inputScale k)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ (b.inputScale_ne k), one_smul] at this

/-- The pure time jet `t ^ (i + 1)` in the joint space. -/
theorem inJoint_X_pow (i : Fin j.val) :
    TimeJet.inJoint A.jets.pointVariables.α j.val
      (TimeJet.project j.val (PowerSeries.X ^ (i.val + 1))) =
        ((0 : Ambient.Space ℂ A.jets.pointVariables.α (j.val + 1)),
          (Pi.single i 1 : Fin j.val → ℂ)) := by
  apply Prod.ext
  · change TimeJet.coeff _ 0 (TimeJet.project _ _) • _ = _
    rw [TimeJet.coeff_project, PowerSeries.coeff_X_pow]
    simp
  · funext i'
    change TimeJet.coeff _ i'.succ (TimeJet.project _ _) = _
    rw [TimeJet.coeff_project, PowerSeries.coeff_X_pow]
    simp [Pi.single_apply, Fin.ext_iff]

/-- **`CX`, the time summand**: `t ^ (i + 1)` is a combination of the powers of `t + θ`. -/
theorem cx_time_mem (i : Fin j.val) :
    ((0 : Ambient.Space ℂ A.jets.pointVariables.α (j.val + 1)),
      (Pi.single i 1 : Fin j.val → ℂ)) ∈ (rowSpace (S := S) (h := h) (d := d) (R := R)
        .scalar false true true false).map (b.effectL j) := by
  rw [← inJoint_X_pow j i]
  have hX : (PowerSeries.X : PowerSeries ℂ) ^ (i.val + 1) =
      ((PowerSeries.X + PowerSeries.C b.theta) + PowerSeries.C (-b.theta)) ^ (i.val + 1) := by
    rw [map_neg, add_neg_cancel_right]
  rw [hX, add_pow, map_sum, map_sum]
  refine Submodule.sum_mem _ fun l hl => ?_
  have hl' : l < R := by
    have := Finset.mem_range.1 hl
    have := i.isLt
    have := j.isLt
    omega
  have hterm : (PowerSeries.X + PowerSeries.C b.theta) ^ l *
      PowerSeries.C (-b.theta) ^ (i.val + 1 - l) * ((i.val + 1).choose l : PowerSeries ℂ) =
      ((-b.theta) ^ (i.val + 1 - l) * ((i.val + 1).choose l : ℂ)) •
        (PowerSeries.X + PowerSeries.C b.theta) ^ l := by
    rw [PowerSeries.smul_eq_C_mul]
    simp only [map_mul, map_pow, map_natCast]
    ring
  rw [hterm, map_smul, map_smul]
  exact Submodule.smul_mem _ _ (cx_timePower_mem j l hl')

/-- **`CX`.** At the common centre the constant, the point monomials and the time powers span the
joint jets, of the dimension of `J_i(x) + J_i(t)`. -/
theorem cx_rank : finrank ℂ (H.costs.jets j).both ≤ finrank ℂ ((rowSpace (S := S) (h := h)
    (d := d) (R := R) .scalar false true true false).map (b.effectL j)) := by
  let := Ambient.finite A.jets.pointVariables.α (j.val + 1)
  rw [finrank_both (A := A) j]
  have htop : (rowSpace (S := S) (h := h) (d := d) (R := R)
      .scalar false true true false).map (b.effectL j) = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    obtain ⟨s, w⟩ := v
    have hv : ((s, w) : Ambient.Joint A.jets.pointVariables.α j.val) = JetArc.pointColumn s +
        ∑ i, w i • ((0 : Ambient.Space ℂ A.jets.pointVariables.α (j.val + 1)),
          (Pi.single i 1 : Fin j.val → ℂ)) := by
      apply Prod.ext
      · simp [JetArc.pointColumn, Prod.fst_sum]
      · funext i'
        simp [JetArc.pointColumn, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [hv]
    exact add_mem (cx_point_mem j s)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (cx_time_mem j i))
  rw [htop, finrank_top]

end CX


section Lower

variable (j : Fin R) {M : Submodule ℂ (Param S h d R → ℂ)}

/-- **`PI`.** At the common centre every effect without inputs lies in the point summand. -/
theorem pi_rank {b : Location A false}
    (hM : M ≤ rowSpace (S := S) (h := h) (d := d) (R := R) .full true false false false) :
    finrank ℂ (M.map (b.effectL j)) ≤ (H.costs.jets j).x := by
  let := Ambient.finite A.jets.pointVariables.α (j.val + 1)
  rw [A.jets.point_rank j, ← finrank_ambient_point]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨q, hq, rfl⟩
  have hx : Param.x q = 0 := (hM hq).1.2.2.2.1 rfl
  change b.effect j (Param.P q) (Param.I q) (Param.c q) (Param.x q) (Param.n q) ∈ _
  rw [hx]
  unfold Location.effect
  refine add_mem (add_mem (add_mem (JetArc.pointColumn_mem _)
    (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_)) (JetArc.pointColumn_mem _))
    (Submodule.sum_mem _ fun k _ => ?_)
  · simp only [Location.equation, Bool.false_eq_true, ↓reduceIte]
    exact JetArc.pointColumn_mem _
  · simp [Location.negative]

/-- **`P_c C`.** Every effect of a constant `P` and `C` is constant. -/
theorem pcC_rank {arc : Bool} {b : Location A arc}
    (hM : M ≤ rowSpace (S := S) (h := h) (d := d) (R := R) .constant false true false false) :
    finrank ℂ (M.map (b.effectL j)) ≤ 1 := by
  let := Ambient.finite A.jets.pointVariables.α (j.val + 1)
  have hle : M.map (b.effectL j) ≤
      Submodule.span ℂ {JetArc.constantColumn A.jets.pointVariables.α j.val 1} := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨⟨⟨t, hP⟩, hI, -, hx, hn⟩, -⟩ := hM hq
    rw [Submodule.mem_span_singleton]
    refine ⟨t + Param.c q, ?_⟩
    change _ = b.effect j (Param.P q) (Param.I q) (Param.c q) (Param.x q) (Param.n q)
    have he : b.effect j (Pi.single (DigitBlocks.origin h d) t) 0 (Param.c q) 0 0 =
        JetArc.constantColumn A.jets.pointVariables.α j.val t +
          JetArc.constantColumn A.jets.pointVariables.α j.val (Param.c q) := by
      simp [Location.effect, polynomial_origin, JetArc.constantColumn, JetArc.pointColumn]
    rw [hP, hI rfl, hx rfl, hn rfl, he, constantColumn_eq t, constantColumn_eq (Param.c q),
      add_smul]
  exact (Submodule.finrank_mono hle).trans (finrank_span_le_card _) |>.trans (by simp)

/-- **`G`.** On the arc every effect of `G` vanishes after the arc substitution, whose image is
the time summand of dimension `j + 1`. -/
theorem g_rank {b : Location A true}
    (hM : M ≤ arcSpace (S := S) (h := h) (d := d) (R := R)) :
    finrank ℂ (M.map (b.effectL j)) + (j.val + 1) ≤ finrank ℂ (H.costs.jets j).both := by
  let := Ambient.finite A.jets.pointVariables.α (j.val + 1)
  rw [finrank_both (A := A) j, ← finrank_ker_timeCorrection (A.jets.arc j)]
  have hle : M.map (b.effectL j) ≤ LinearMap.ker (A.jets.arc j).timeCorrection := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨hP, hc, hn, -⟩ := hM hq
    refine LinearMap.mem_ker.2 ?_
    change (A.jets.arc j).timeCorrection
      (b.effect j (Param.P q) (Param.I q) (Param.c q) (Param.x q) (Param.n q)) = 0
    rw [hc, hn]
    exact b.graph_effect j (Param.P q) hP (Param.I q) (Param.x q)
  have := Submodule.finrank_mono hle
  omega

/-- **`CN`.** On the arc every effect of `C` and `N` lies in the time summand. -/
theorem cn_rank {b : Location A true}
    (hM : M ≤ rowSpace (S := S) (h := h) (d := d) (R := R) .scalar false true false true) :
    finrank ℂ (M.map (b.effectL j)) ≤ finrank ℂ (H.costs.jets j).time := by
  let := Ambient.finite A.jets.pointVariables.α (j.val + 1)
  rw [(H.costs.jets j).time_dim]
  refine (Submodule.finrank_mono (?_ : M.map (b.effectL j) ≤
    Ambient.time A.jets.pointVariables.α j.val)).trans (Ambient.time_dim _ _).le
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨⟨⟨hP, -, hI⟩, -, -, hx, -⟩, -⟩ := hM hq
  change b.effect j (Param.P q) (Param.I q) (Param.c q) (Param.x q) (Param.n q) ∈ _
  rw [hP, hI, hx rfl]
  unfold Location.effect
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) (Submodule.sum_mem _ fun k _ => ?_)
  · rw [Location.polynomial_zero, map_zero]
    exact zero_mem _
  · simp
  · refine Submodule.mem_prod.2 ⟨?_, trivial⟩
    change algebraMap ℂ (Ambient.Space ℂ A.jets.pointVariables.α (j.val + 1)) (Param.c q) ∈ _
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Pi.zero_apply, zero_smul, zero_add]
    refine Submodule.smul_mem _ _ ?_
    simp only [Location.negative, ↓reduceIte]
    exact ((A.jets.arc j).arc.substitute (b.input j k)).property

end Lower

end
end SectionConjecture.LogBound.JointPlan.Centres
