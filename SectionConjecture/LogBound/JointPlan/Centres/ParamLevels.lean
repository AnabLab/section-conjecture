import SectionConjecture.LogBound.JointPlan.Centres.Outputs
import SectionConjecture.LogBound.JointPlan.Centres.Dormant

/-!
# Boxes of parameters and their levels

Lemma 17.1 (`lem:table`, trrank 289–304), for the rows whose parameters are cut out block by
block: the output rows `top` and `CXO`, and the dormant side of every row. A subspace of the
parameters `(P, D, I, c, x, n, o)` that is a product of subspaces of the seven blocks
(`Param.box`) has the sum of their dimensions (`Param.finrank_box`). With levels attached to the
coordinates (`Param.level`), its dimension at level `t` is the number of coordinates of level
at least `t`.

* `centredOut`, `finrank_outputSub`: the centred coefficients of the output at the output
  columns determine the output, since recentring keeps the degree below `2R - 1`. So the
  condition `Extension.outputStep t` has dimension `#{o | t ≤ deg o}`: the output monomial of
  degree `j` has level `j` on both sides.
* `taylor_eq_zero_iff`: a Taylor jet of order `< n` vanishes exactly when the recentred
  polynomial has no coefficient of degree `< n`. Hence the jets of the rows of `D` vanish at
  order `j` exactly on the box `Dact` of the centred coefficients of degree `> j`
  (`rows_taylor_eq_zero_iff`), and the jet of the output on `outputStep (j + 1)`
  (`outputStep_iff_taylor`).
* `activeBox`, `finrank_activeBox`: the active levels of the full row: `R` on `P, I, c, x, n`,
  `|ν|` on `D (μ, ν)`, the degree on the output (`activeLevel`).
* `dormantBox`, `mem_dormantBox`, `finrank_dormantBox`: the dormant flag of `Extension.dormant`
  is a box, with levels `R + p(μ)` on `P` (the Hodge flag twisted by `R`), `R + |ν|` on
  `D (μ, ν)`, `R` on `I, c, x, n` and the degree on the output (`dormantLevel`).
* `cxoBox`, `finrank_cxoBox`: the same on the scalar parameters `c, x, o` of the row `CXO`, with
  levels `R`, `R` and the degree (`cxoLevel`).
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds Groups
open Module

/-! ### Boxes -/

section Box

variable {X Y : Type}

/-- The vectors on `X ⊕ Y` whose two parts lie in `A` and in `B`. -/
def sumBox (A : Submodule ℂ (X → ℂ)) (B : Submodule ℂ (Y → ℂ)) : Submodule ℂ (X ⊕ Y → ℂ) :=
  (A.prod B).comap (LinearEquiv.sumArrowLequivProdArrow X Y ℂ ℂ).toLinearMap

theorem mem_sumBox {A : Submodule ℂ (X → ℂ)} {B : Submodule ℂ (Y → ℂ)} {v : X ⊕ Y → ℂ} :
    v ∈ sumBox A B ↔ (fun x => v (.inl x)) ∈ A ∧ (fun y => v (.inr y)) ∈ B :=
  Iff.rfl

variable [Fintype X] [Fintype Y]

/-- A box has the sum of the dimensions of its sides. -/
theorem finrank_sumBox (A : Submodule ℂ (X → ℂ)) (B : Submodule ℂ (Y → ℂ)) :
    finrank ℂ (sumBox A B) = finrank ℂ A + finrank ℂ B := by
  unfold sumBox
  rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    (Submodule.prodEquiv A B).finrank_eq, Module.finrank_prod]

/-- Counting on a sum type. -/
theorem card_filter_sum (p : X ⊕ Y → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = (Finset.univ.filter fun x => p (.inl x)).card +
      (Finset.univ.filter fun y => p (.inr y)).card := by
  simp only [Finset.card_filter]
  exact Fintype.sum_sum_type _

end Box

section Coord

variable {κ : Type}

theorem mem_coordSub_const {p : Prop} {y : κ → ℂ} :
    y ∈ coordSub (fun _ : κ => p) ↔ (p → y = 0) :=
  ⟨fun hy hp => funext fun k => hy k hp, fun hy k hp => by rw [hy hp]; rfl⟩

theorem const_unit_eq_zero {c : ℂ} : (fun _ : Unit => c) = 0 ↔ c = 0 :=
  ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

/-- Coordinates of one level `l`: at the level `t` all of them or none. -/
theorem finrank_coordSub_const [Fintype κ] (l : ℕ) (t : ℤ) :
    finrank ℂ (coordSub fun _ : κ => (l : ℤ) < t) =
      (Finset.univ.filter fun _ : κ => t ≤ (l : ℤ)).card := by
  classical
  rw [finrank_coordSub]
  congr 1
  ext k
  simp

end Coord

/-! ### Boxes of parameters -/

section ParamBox

variable {S : MarkedWires.Shape} {h d R : ℕ}

/-- The parameters whose blocks `P, D, I, c, x, n, o` lie in given subspaces. -/
def Param.box (AP : Submodule ℂ (Request h d → ℂ)) (AD : Submodule ℂ (Coeff h d R → ℂ))
    (AI : Submodule ℂ (S.equations.α → ℂ)) (Ac : Submodule ℂ (Unit → ℂ))
    (Ax An : Submodule ℂ (S.inputs.α → ℂ)) (Ao : Submodule ℂ (S.output.α → ℂ)) :
    Submodule ℂ (Param S h d R → ℂ) :=
  sumBox AP (sumBox AD (sumBox AI (sumBox Ac (sumBox Ax (sumBox An Ao)))))

variable {AP : Submodule ℂ (Request h d → ℂ)} {AD : Submodule ℂ (Coeff h d R → ℂ)}
  {AI : Submodule ℂ (S.equations.α → ℂ)} {Ac : Submodule ℂ (Unit → ℂ)}
  {Ax An : Submodule ℂ (S.inputs.α → ℂ)} {Ao : Submodule ℂ (S.output.α → ℂ)}

theorem Param.mem_box {q : Param S h d R → ℂ} :
    q ∈ Param.box AP AD AI Ac Ax An Ao ↔ Param.P q ∈ AP ∧ Param.D q ∈ AD ∧ Param.I q ∈ AI ∧
      (fun _ => Param.c q) ∈ Ac ∧ Param.x q ∈ Ax ∧ Param.n q ∈ An ∧ Param.output q ∈ Ao :=
  Iff.rfl

/-- A box of parameters has the sum of the dimensions of its blocks. -/
theorem Param.finrank_box :
    finrank ℂ (Param.box AP AD AI Ac Ax An Ao) = finrank ℂ AP + finrank ℂ AD + finrank ℂ AI +
      finrank ℂ Ac + finrank ℂ Ax + finrank ℂ An + finrank ℂ Ao := by
  rw [Param.box, finrank_sumBox, finrank_sumBox, finrank_sumBox, finrank_sumBox,
    finrank_sumBox, finrank_sumBox]
  ring

/-- Levels on the parameters: `lP` on `P`, `lD` on `D`, `l` on `I, c, x, n` and `lo` on the
output. -/
def Param.level (lP : Request h d → ℕ) (lD : Coeff h d R → ℕ) (l : ℕ) (lo : S.output.α → ℕ) :
    Param S h d R → ℕ :=
  Sum.elim lP (Sum.elim lD (Sum.elim (fun _ => l) (Sum.elim (fun _ => l)
    (Sum.elim (fun _ => l) (Sum.elim (fun _ => l) lo)))))

/-- The parameters of level at least `t`, block by block. -/
theorem Param.card_level (lP : Request h d → ℕ) (lD : Coeff h d R → ℕ) (l : ℕ)
    (lo : S.output.α → ℕ) (t : ℤ) :
    (Finset.univ.filter fun k : Param S h d R => t ≤ (Param.level lP lD l lo k : ℤ)).card =
      (Finset.univ.filter fun μ => t ≤ (lP μ : ℤ)).card +
        (Finset.univ.filter fun z => t ≤ (lD z : ℤ)).card +
        (Finset.univ.filter fun _ : S.equations.α => t ≤ (l : ℤ)).card +
        (Finset.univ.filter fun _ : Unit => t ≤ (l : ℤ)).card +
        (Finset.univ.filter fun _ : S.inputs.α => t ≤ (l : ℤ)).card +
        (Finset.univ.filter fun _ : S.inputs.α => t ≤ (l : ℤ)).card +
        (Finset.univ.filter fun j => t ≤ (lo j : ℤ)).card := by
  rw [card_filter_sum, card_filter_sum, card_filter_sum, card_filter_sum, card_filter_sum,
    card_filter_sum]
  simp only [Param.level, Sum.elim_inl, Sum.elim_inr, add_assoc]
  all_goals rfl

/-- A parameter with all its blocks zero is zero. -/
theorem Param.eq_zero_of_blocks {q : Param S h d R → ℂ} (hP : Param.P q = 0)
    (hD : Param.D q = 0) (hI : Param.I q = 0) (hc : Param.c q = 0) (hx : Param.x q = 0)
    (hn : Param.n q = 0) (ho : Param.output q = 0) : q = 0 := by
  funext k
  rcases k with μ | z | j | ⟨⟩ | j | j | j
  · exact congrFun hP μ
  · exact congrFun hD z
  · exact congrFun hI j
  · exact hc
  · exact congrFun hx j
  · exact congrFun hn j
  · exact congrFun ho j

/-- The number of coefficients `D (μ, ν)` with a condition on `ν`. -/
theorem card_filter_coeff (p : Request h (R - 1) → Prop) [DecidablePred p] :
    (Finset.univ.filter fun z : Coeff h d R => p z.2).card =
      Fintype.card (Request h d) * (Finset.univ.filter p).card := by
  rw [← Finset.card_univ, ← Finset.card_product]
  congr 1
  ext z
  simp

end ParamBox

/-! ### Centred coefficients of the output -/

section Output

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R} (A : HodgeData S H)

/-- Recentring does not raise the total degree, in any variables. -/
theorem Extension.totalDegree_shift_le {σ : Type} (z : σ → ℂ) (p : MvPolynomial σ ℂ) :
    (Extension.shift z p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [Extension.shift, aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add, Finsupp.prod]
  have h1 : ∀ i, totalDegree (X i + C (z i) : MvPolynomial σ ℂ) ≤ 1 := fun i =>
    (totalDegree_add _ _).trans (by rw [totalDegree_X, totalDegree_C]; norm_num)
  calc totalDegree (∏ i ∈ m.support, (X i + C (z i)) ^ m i)
      ≤ ∑ i ∈ m.support, totalDegree ((X i + C (z i) : MvPolynomial σ ℂ) ^ m i) :=
        totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ =>
        (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (h1 i))
    _ ≤ p.totalDegree := le_totalDegree hm

/-- Recentring is undone by the opposite centre, in any variables. -/
theorem Extension.shift_neg_shift {σ : Type} (z : σ → ℂ) (p : MvPolynomial σ ℂ) :
    Extension.shift (-z) (Extension.shift z p) = p := by
  have hc : (Extension.shift (-z)).comp (Extension.shift z) = AlgHom.id ℂ _ := by
    refine MvPolynomial.algHom_ext fun j => ?_
    simp [Extension.shift]
  exact congrArg (fun φ : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ => φ p) hc

/-- The coefficient of the output polynomial at an output column. -/
theorem coeff_out (o : S.output.α → ℂ) (j : S.output.α) :
    (Extension.out A o).coeff (A.outputColumns j).val = o j := by
  classical
  simp only [Extension.out, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    exact ite_eq_right_iff.2 fun h => absurd (A.outputColumns.injective (Subtype.ext h)) hij
  · simp

/-- The output polynomial has degree below `2R - 1`. -/
theorem totalDegree_out_lt (hR : 0 < R) (o : S.output.α → ℂ) :
    (Extension.out A o).totalDegree < 2 * R - 1 := by
  have h : (Extension.out A o).totalDegree ≤ 2 * R - 2 := by
    refine totalDegree_finsetSum_le fun j _ => (totalDegree_monomial_le _ _).trans ?_
    have hj := (A.outputColumns j).prop
    have hs : ((A.outputColumns j).val.sum fun _ => id) = (A.outputColumns j).val.degree := rfl
    omega
  omega

/-- The centred coefficients of the output at the output columns. -/
def centredOut (z : A.outputVariables.α → ℂ) : (S.output.α → ℂ) →ₗ[ℂ] (S.output.α → ℂ) where
  toFun o j := (Extension.shift z (Extension.out A o)).coeff (A.outputColumns j).val
  map_add' o o' := by
    funext j
    have h : Extension.out A (o + o') = Extension.out A o + Extension.out A o' :=
      (Outputs.outL A).map_add o o'
    simp [h, MvPolynomial.coeff]
  map_smul' t o := by
    funext j
    have h : Extension.out A (t • o) = t • Extension.out A o := (Outputs.outL A).map_smul t o
    simp [h]

/-- **The centred coefficients determine the output**: recentring keeps the degree below
`2R - 1`, so the recentred output lives on the output columns, and recentring is invertible. -/
theorem centredOut_injective (hR : 0 < R) (z : A.outputVariables.α → ℂ) :
    Function.Injective (centredOut A z) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro o ho
  have hzero : Extension.shift z (Extension.out A o) = 0 := by
    refine MvPolynomial.ext _ _ fun m => ?_
    by_contra hm'
    have hm : coeff m (Extension.shift z (Extension.out A o)) ≠ 0 := by simpa using hm'
    have hdeg : (m.sum fun _ e => e) < 2 * R - 1 :=
      (le_totalDegree (mem_support_iff.2 hm)).trans_lt
        ((Extension.totalDegree_shift_le z _).trans_lt (totalDegree_out_lt A hR o))
    have hb : m.degree < 2 * R - 1 := by
      rw [Finsupp.degree_apply]
      exact hdeg
    have h0 := congrFun ho (A.outputColumns.symm ⟨m, hb⟩)
    apply hm
    simpa [centredOut] using h0
  have hout : Extension.out A o = 0 := by
    rw [← Extension.shift_neg_shift z (Extension.out A o), hzero, map_zero]
  funext j
  rw [← coeff_out A o j, hout]
  simp

/-- The outputs whose centred coefficients of degree below `t` vanish. -/
def outputSub (z : A.outputVariables.α → ℂ) (t : ℤ) : Submodule ℂ (S.output.α → ℂ) :=
  (coordSub fun j : S.output.α => ((A.outputColumns j).val.degree : ℤ) < t).comap
    (centredOut A z)

theorem mem_outputSub {arc : Bool} {b : Location A arc} (E : Extension b) (t : ℤ)
    (o : S.output.α → ℂ) : o ∈ outputSub A E.output t ↔ E.outputStep t o :=
  Iff.rfl

/-- **The output levels.** The output monomial of degree `j` has level `j`. -/
theorem finrank_outputSub (hR : 0 < R) (z : A.outputVariables.α → ℂ) (t : ℤ) :
    finrank ℂ (outputSub A z t) =
      (Finset.univ.filter fun j : S.output.α => t ≤ ((A.outputColumns j).val.degree : ℤ)).card := by
  classical
  let Ψ := LinearEquiv.ofInjectiveEndo (centredOut A z) (centredOut_injective A hR z)
  have hc : outputSub A z t =
      (coordSub fun j : S.output.α => ((A.outputColumns j).val.degree : ℤ) < t).comap
        Ψ.toLinearMap := rfl
  rw [hc, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq, finrank_coordSub]
  congr 1
  ext j
  simp

theorem outputStep_zero {arc : Bool} {b : Location A arc} (E : Extension b) (t : ℤ) :
    E.outputStep t 0 := by
  rw [← mem_outputSub]
  exact Submodule.zero_mem _

end Output

/-! ### Jets and centred coefficients -/

section Jets

variable {σ : Type}

/-- A Taylor jet is the projection of the recentred polynomial. -/
theorem taylor_eq_proj_shift (n : ℕ) (z : σ → ℂ) (p : MvPolynomial σ ℂ) :
    Ambient.taylor n z p = Ambient.proj ℂ σ n (Extension.shift z p) := by
  have h : (Ambient.taylor n z : MvPolynomial σ ℂ →ₐ[ℂ] Ambient.Space ℂ σ n) =
      (Ambient.proj ℂ σ n).comp (Extension.shift z) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    simp only [Ambient.taylor, Ambient.coord, Ambient.delta, Extension.shift, AlgHom.coe_comp,
      Function.comp_apply, aeval_X, map_add, ← MvPolynomial.algebraMap_eq]
    rfl
  exact congrArg (fun φ : MvPolynomial σ ℂ →ₐ[ℂ] Ambient.Space ℂ σ n => φ p) h

/-- **A Taylor jet vanishes** exactly when the recentred polynomial has no coefficient of degree
below the order. -/
theorem taylor_eq_zero_iff (n : ℕ) (z : σ → ℂ) (p : MvPolynomial σ ℂ) :
    Ambient.taylor n z p = 0 ↔
      ∀ m : σ →₀ ℕ, m.degree < n → (Extension.shift z p).coeff m = 0 := by
  rw [taylor_eq_proj_shift]
  change Ideal.Quotient.mk _ _ = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_pow_idealOfVars_iff']

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R} {A : HodgeData S H}
  {arc : Bool} {b : Location A arc} (E : Extension b)

/-- The coefficients `D` whose rows have no centred coefficient of degree below `t`. -/
def Dact (z : Fin h → ℂ) (t : ℤ) : Submodule ℂ (Coeff h d R → ℂ) :=
  (coordSub fun c : Coeff h d R => (R : ℤ) + c.2.degree < R + t).comap (centredCoeff z)

theorem mem_Dact_iff (z : Fin h → ℂ) (t : ℤ) (D : Coeff h d R → ℂ) :
    D ∈ Dact z t ↔ ∀ μ (ν : Request h (R - 1)), (ν.degree : ℤ) < t →
      (Extension.shift z (Extension.row D μ)).coeff (Finsupp.equivFunOnFinite.symm ν.exp) = 0 :=
  ⟨fun hD μ ν hν => hD (μ, ν) (show (R : ℤ) + ν.degree < R + t by omega),
    fun hD c hc => hD c.1 c.2 (by omega)⟩

/-- The coefficient `D (μ, ν)` has active level `|ν|`. -/
theorem finrank_Dact (z : Fin h → ℂ) (t : ℤ) :
    finrank ℂ (Dact (d := d) (R := R) z t) =
      (Finset.univ.filter fun c : Coeff h d R => t ≤ (c.2.degree : ℤ)).card := by
  classical
  rw [Dact, finrank_dormantD, card_filter_coeff fun ν => t ≤ (ν.degree : ℤ)]
  congr 2
  ext ν
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem degree_equivFunOnFinite_symm {e : ℕ} (ν : Request h e) :
    (Finsupp.equivFunOnFinite.symm ν.exp).degree = ν.degree := by
  rw [Finsupp.degree_eq_sum]
  rfl

/-- **The jets of the rows of `D` at order `j`** vanish exactly on `Dact (j + 1)`. -/
theorem rows_taylor_eq_zero_iff (z : Fin h → ℂ) (j : Fin R) (D : Coeff h d R → ℂ) :
    (∀ μ, Ambient.taylor (j.val + 1) z (Extension.row D μ) = 0) ↔
      D ∈ Dact z ((j.val : ℤ) + 1) := by
  rw [mem_Dact_iff]
  simp only [taylor_eq_zero_iff]
  constructor
  · intro hD μ ν hν
    exact hD μ _ (by rw [degree_equivFunOnFinite_symm]; omega)
  · intro hD μ m hm
    have hs : ∑ i, m i = m.degree := (Finsupp.degree_eq_sum m).symm
    let ν : Request h (R - 1) := ⟨fun i => m i, by omega⟩
    have hν : Finsupp.equivFunOnFinite.symm ν.exp = m := by
      ext i
      simp [ν]
    have hdeg : ν.degree = m.degree := by
      simp [Request.degree, ν, hs]
    rw [← hν]
    exact hD μ ν (by omega)

/-- **The jet of the output at order `j`** vanishes exactly on `outputStep (j + 1)`. -/
theorem outputStep_iff_taylor (j : Fin R) (o : S.output.α → ℂ) :
    E.outputStep ((j.val : ℤ) + 1) o ↔
      Ambient.taylor (j.val + 1) E.output (Extension.out A o) = 0 := by
  rw [taylor_eq_zero_iff]
  constructor
  · intro ho m hm
    have hb : m.degree < 2 * R - 1 := by omega
    have h0 := ho (A.outputColumns.symm ⟨m, hb⟩) (by simp; omega)
    simpa using h0
  · intro ho i hi
    exact ho _ (by omega)

/-- Above `R` no coefficient survives in `Dact`. -/
theorem mem_Dact_high (z : Fin h → ℂ) {t : ℤ} (ht : (R : ℤ) < t) (D : Coeff h d R → ℂ) :
    D ∈ Dact z t ↔ D = 0 := by
  constructor
  · intro hD
    apply centredCoeff_injective z
    rw [map_zero]
    funext c
    have := c.2.degree_le
    exact hD c (by omega)
  · rintro rfl
    exact Submodule.zero_mem _

/-- The active flag at a jet step `j + 1`: the matching and the scalar equation at order `j`. -/
theorem Extension.active_succ_iff (j : Fin R) (P : Request h d → ℂ) (D : Coeff h d R → ℂ)
    (I : S.equations.α → ℂ) (c : ℂ) (x n : S.inputs.α → ℂ) (o : S.output.α → ℂ) :
    E.active ((j.val : ℤ) + 1) P D I c x n o ↔ E.matchesRows j P D ∧ E.scalar j P I c x n o := by
  constructor
  · intro h
    exact h.1 j rfl
  · intro h
    refine ⟨fun i hi => ?_, fun hR => absurd hR (by omega)⟩
    have hij : i = j := Fin.ext (by omega)
    subst hij
    exact h

/-- On the scalar parameters, away from the jet steps, the active level `t` asks for `c, x, n`
to vanish above `R` and for the output to lie in `outputStep t`. -/
theorem Extension.active_scalar_iff {t : ℤ} (ht : ¬(0 < t ∧ t ≤ R)) (c : ℂ)
    (x n : S.inputs.α → ℂ) (o : S.output.α → ℂ) :
    E.active t 0 0 0 c x n o ↔ ((R : ℤ) < t → c = 0 ∧ x = 0 ∧ n = 0) ∧ E.outputStep t o := by
  have hlow : ∀ i : Fin R, t ≠ (i.val : ℤ) + 1 := fun i hi => ht ⟨by omega, by omega⟩
  constructor
  · intro h
    by_cases hR : (R : ℤ) < t
    · obtain ⟨-, -, -, hc, hx, hn, ho⟩ := h.2 hR
      exact ⟨fun _ => ⟨hc, hx, hn⟩, ho⟩
    · exact ⟨fun h' => absurd h' hR, fun j hj => absurd hj (by omega)⟩
  · rintro ⟨h1, ho⟩
    refine ⟨fun i hi => absurd hi (hlow i), fun hR => ?_⟩
    obtain ⟨hc, hx, hn⟩ := h1 hR
    exact ⟨rfl, rfl, rfl, hc, hx, hn, ho⟩

/-- On the scalar parameters the dormant level `t` asks for `c, x, n` to vanish above `R` and
for the output to lie in `outputStep t`. -/
theorem Extension.dormant_scalar_iff (t : ℤ) (c : ℂ) (x n : S.inputs.α → ℂ)
    (o : S.output.α → ℂ) :
    E.dormant t 0 0 0 c x n o ↔ ((R : ℤ) < t → c = 0 ∧ x = 0 ∧ n = 0) ∧ E.outputStep t o := by
  have hrow : ∀ μ, Extension.row (0 : Coeff h d R → ℂ) μ = 0 := fun μ => by
    simp [Extension.row, polynomial]
  constructor
  · rintro ⟨-, -, h3, ho⟩
    exact ⟨fun hR => ⟨(h3 hR).2.1, (h3 hR).2.2.1, (h3 hR).2.2.2⟩, ho⟩
  · rintro ⟨h1, ho⟩
    refine ⟨Submodule.zero_mem _, fun μ ν _ => ?_, fun hR => ⟨rfl, h1 hR⟩, ho⟩
    rw [hrow, map_zero]
    simp

end Jets

/-! ### The levels of the full row and of `CXO` -/

section Levels

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R} (A : HodgeData S H)
  {arc : Bool} {b : Location A arc}

/-- The active levels of the parameters of the full row `top`: `R` on `P, I, c, x, n`, `|ν|` on
`D (μ, ν)` and the degree on an output monomial. -/
def activeLevel : Param S h d R → ℕ :=
  Param.level (fun _ => R) (fun c => c.2.degree) R fun j => (A.outputColumns j).val.degree

/-- The dormant levels of the parameters of the full row `top`: `R + p(μ)` on `P`, `R + |ν|` on
`D (μ, ν)`, `R` on `I, c, x, n` and the degree on an output monomial. -/
def dormantLevel : Param S h d R → ℕ :=
  Param.level (fun μ => R + H.p μ) (fun c => R + c.2.degree) R
    fun j => (A.outputColumns j).val.degree

/-- The levels on the coordinates `(c, x, o)` of the row `CXO`: `R`, `R` and the degree. -/
def cxoLevel : Unit ⊕ S.inputs.α ⊕ S.output.α → ℕ :=
  Sum.elim (fun _ => R) (Sum.elim (fun _ => R) fun j => (A.outputColumns j).val.degree)

variable {A} (E : Extension b)

/-- The box of the active levels of the full row at level `t`. Away from the jet steps it is the
active level itself; at a jet step it is the kernel of the leading terms. -/
def activeBox (t : ℤ) : Submodule ℂ (Param S h d R → ℂ) :=
  Param.box (coordSub fun _ => (R : ℤ) < t) (Dact E.endpoint t) (coordSub fun _ => (R : ℤ) < t)
    (coordSub fun _ => (R : ℤ) < t) (coordSub fun _ => (R : ℤ) < t)
    (coordSub fun _ => (R : ℤ) < t) (outputSub A E.output t)

/-- The dormant level `t` of the full row, block by block. -/
def dormantBox (t : ℤ) : Submodule ℂ (Param S h d R → ℂ) :=
  Param.box ((A.coefficient arc).F (t - R))
    ((coordSub fun c : Coeff h d R => (R : ℤ) + c.2.degree < t).comap
      (centredCoeff E.endpoint))
    (coordSub fun _ => (R : ℤ) < t) (coordSub fun _ => (R : ℤ) < t)
    (coordSub fun _ => (R : ℤ) < t) (coordSub fun _ => (R : ℤ) < t) (outputSub A E.output t)

/-- The parameters of the row `CXO`: `c`, `x` and the output. -/
def cxoSpace : Submodule ℂ (Param S h d R → ℂ) := Param.box ⊥ ⊥ ⊥ ⊤ ⊤ ⊥ ⊤

/-- The level `t` of the row `CXO`, both active away from the jet steps and dormant. -/
def cxoBox (t : ℤ) : Submodule ℂ (Param S h d R → ℂ) :=
  Param.box ⊥ ⊥ ⊥ (coordSub fun _ => (R : ℤ) < t) (coordSub fun _ => (R : ℤ) < t) ⊥
    (outputSub A E.output t)

theorem cxoBox_le (t : ℤ) : cxoBox E t ≤ cxoSpace := by
  intro q hq
  rw [cxoBox, Param.mem_box] at hq
  rw [cxoSpace, Param.mem_box]
  exact ⟨hq.1, hq.2.1, hq.2.2.1, Submodule.mem_top, Submodule.mem_top, hq.2.2.2.2.2.1,
    Submodule.mem_top⟩

/-- **The dormant flag of the full row is a box.** -/
theorem mem_dormantBox (t : ℤ) (q : Param S h d R → ℂ) :
    q ∈ dormantBox E t ↔ E.dormant t (Param.P q) (Param.D q) (Param.I q) (Param.c q)
      (Param.x q) (Param.n q) (Param.output q) := by
  simp only [dormantBox, Param.mem_box, mem_dormantD_iff, mem_coordSub_const, const_unit_eq_zero,
    mem_outputSub]
  unfold Extension.dormant
  constructor
  · rintro ⟨hP, hD, hI, hc, hx, hn, ho⟩
    exact ⟨hP, hD, fun hR => ⟨hI hR, hc hR, hx hR, hn hR⟩, ho⟩
  · rintro ⟨hP, hD, h4, ho⟩
    exact ⟨hP, hD, fun hR => (h4 hR).1, fun hR => (h4 hR).2.1, fun hR => (h4 hR).2.2.1,
      fun hR => (h4 hR).2.2.2, ho⟩

/-- The level `t` of `CXO`: the parameters of `cxoSpace` with `c = x = 0` above `R`, and the
output in `outputStep t`. -/
theorem mem_cxoBox (t : ℤ) (q : Param S h d R → ℂ) :
    q ∈ cxoBox E t ↔ q ∈ cxoSpace ∧ ((R : ℤ) < t → Param.c q = 0 ∧ Param.x q = 0) ∧
      E.outputStep t (Param.output q) := by
  simp only [cxoBox, cxoSpace, Param.mem_box, mem_coordSub_const, const_unit_eq_zero,
    mem_outputSub]
  constructor
  · rintro ⟨hP, hD, hI, hc, hx, hn, ho⟩
    exact ⟨⟨hP, hD, hI, Submodule.mem_top, Submodule.mem_top, hn, Submodule.mem_top⟩,
      fun hR => ⟨hc hR, hx hR⟩, ho⟩
  · rintro ⟨⟨hP, hD, hI, -, -, hn, -⟩, h2, ho⟩
    exact ⟨hP, hD, hI, fun hR => (h2 hR).1, fun hR => (h2 hR).2, hn, ho⟩

/-- **Away from the jet steps the active level of the full row is `activeBox`.** -/
theorem mem_activeBox_off {t : ℤ} (ht : ¬(0 < t ∧ t ≤ R)) (q : Param S h d R → ℂ) :
    q ∈ activeBox E t ↔ E.active t (Param.P q) (Param.D q) (Param.I q) (Param.c q)
      (Param.x q) (Param.n q) (Param.output q) := by
  have hlow : ∀ i : Fin R, t ≠ (i.val : ℤ) + 1 := fun i hi => ht ⟨by omega, by omega⟩
  simp only [activeBox, Param.mem_box, mem_coordSub_const, const_unit_eq_zero, mem_outputSub]
  unfold Extension.active
  by_cases hR : (R : ℤ) < t
  · rw [mem_Dact_high E.endpoint hR]
    constructor
    · rintro ⟨hP, hD, hI, hc, hx, hn, ho⟩
      exact ⟨fun i hi => absurd hi (hlow i),
        fun _ => ⟨hP hR, hD, hI hR, hc hR, hx hR, hn hR, ho⟩⟩
    · rintro ⟨-, h⟩
      obtain ⟨hP, hD, hI, hc, hx, hn, ho⟩ := h hR
      exact ⟨fun _ => hP, hD, fun _ => hI, fun _ => hc, fun _ => hx, fun _ => hn, ho⟩
  · constructor
    · intro _
      exact ⟨fun i hi => absurd hi (hlow i), fun h => absurd h hR⟩
    · intro _
      exact ⟨fun h => absurd h hR, fun c hc => absurd hc (by omega), fun h => absurd h hR,
        fun h => absurd h hR, fun h => absurd h hR, fun h => absurd h hR,
        fun j hj => absurd hj (by omega)⟩

variable (hR : 0 < R)

include hR in
/-- **The active levels of the full row**, block by block. -/
theorem finrank_activeBox (t : ℤ) :
    finrank ℂ (activeBox E t) =
      (Finset.univ.filter fun k : Param S h d R => t ≤ (activeLevel A k : ℤ)).card := by
  rw [activeBox, Param.finrank_box, activeLevel, Param.card_level]
  simp only [finrank_coordSub_const, finrank_Dact, finrank_outputSub A hR]

include hR in
/-- **The dormant levels of the full row**, block by block. -/
theorem finrank_dormantBox (t : ℤ) :
    finrank ℂ (dormantBox E t) =
      (Finset.univ.filter fun k : Param S h d R => t ≤ (dormantLevel A k : ℤ)).card := by
  classical
  rw [dormantBox, Param.finrank_box, dormantLevel, Param.card_level]
  simp only [finrank_coordSub_const, finrank_outputSub A hR]
  have hP : finrank ℂ ((A.coefficient arc).F (t - R)) =
      (Finset.univ.filter fun μ : Request h d => t ≤ ((R + H.p μ : ℕ) : ℤ)).card := by
    rw [finrank_coefficient_F]
    congr 1
    ext μ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hD : finrank ℂ ((coordSub fun c : Coeff h d R => (R : ℤ) + c.2.degree < t).comap
      (centredCoeff E.endpoint)) =
      (Finset.univ.filter fun c : Coeff h d R => t ≤ ((R + c.2.degree : ℕ) : ℤ)).card := by
    rw [finrank_dormantD, card_filter_coeff fun ν => t ≤ ((R + ν.degree : ℕ) : ℤ)]
    push_cast
    rfl
  rw [hP, hD]

include hR in
/-- **The levels of `CXO`**: `R` on `c` and `x`, the degree on the output. -/
theorem finrank_cxoBox (t : ℤ) :
    finrank ℂ (cxoBox E t) =
      (Finset.univ.filter fun k => t ≤ (cxoLevel A k : ℤ)).card := by
  rw [cxoBox, Param.finrank_box, cxoLevel, card_filter_sum, card_filter_sum]
  simp only [finrank_bot, finrank_coordSub_const, finrank_outputSub A hR, Sum.elim_inl,
    Sum.elim_inr, zero_add, add_zero, add_assoc]
  all_goals rfl

end Levels

end
end SectionConjecture.LogBound.JointPlan.Centres
