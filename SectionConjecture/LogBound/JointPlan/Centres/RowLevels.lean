import SectionConjecture.LogBound.JointPlan.Centres.Matching
import SectionConjecture.LogBound.JointPlan.Centres.ParamLevels

/-!
# The levels of the scalar rows and of the output rows

Lemma 17.1 (`lem:table`, trrank 289–304): the active and dormant dimensions of the scalar rows
`CX`, `C`, `CN` and of the output rows `top`, `CXO`, level by level, in the shape used by
`gross_eq_add_of_finrank`. Each parameter gets a level, and the dimension at level `t` is the
number of parameters of level at least `t` (`sum_card_levels` then sums these):

* `CX`, `C`, `CN`: every coordinate `c, x, n` has level `R`, active and dormant
  (`finrank_scalarTape`, `finrank_scalar_dormant`). On the tape before the jets the orders
  `1, …, R` are the whole chart; elsewhere the active flag is read on the scalar list
  (`Extension.active_scalar_iff`), and so is the dormant flag (`Extension.dormant_scalar_iff`).
* `top`: the kernel level plus the parameters of level `≥ t`, with the levels `activeLevel`
  (`R` on `P, I, c, x, n`, `|ν|` on `D (μ, ν)`, the degree on the output) and `dormantLevel`
  (`R + p(μ)` on `P`, `R + |ν|` on `D (μ, ν)`, `R` on `I, c, x, n`, the degree on the output)
  (`finrank_top_active`, `finrank_top_dormant`).
* `CXO`: `R` on `c` and `x`, the degree on the output, active and dormant
  (`finrank_cxo_active`, `finrank_cxo_dormant`).

At a jet step `j + 1` the active level is cut out by the matching and the scalar equation at
order `j` (`stepMap`). Its leading terms (`leadMap`) are the jets of the rows of `D` and of the
output: they cut out the box `activeBox (j + 1)` (`ker_leadMap`). Both maps are onto, already on
the parameters `D` and `o` on which they agree (`exists_leadMap_eq`: the rows of `D` reach every
jet, and the output has all monomials of degree below `2R - 1`), so their kernels have the same
dimension (`finrank_ker_stepMap`). This is "at a free output we can solve for its jet, retaining
the ordinary length of the output kernel" (trrank 312–313). The same argument on `CXO` uses the
scalar equation alone (`finrank_cxo_step`).
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds Groups FlagInterpolation
open Matrix Module

/-! ### Scalar charts -/

section ScalarChart

variable {T L Q D : Type} [Fintype T] [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
  [Fintype D] {V : Matrix T (L ⊕ Q) ℂ} {Lv : Matrix (L ⊕ Q) T ℂ} {G : Matrix T D ℂ}
  {Sq : Submodule ℂ (Q → ℂ)}

/-- **The pullback to a scalar chart.** A chart onto the presented vectors with zero kernel
coordinate and parameters in `Sq` reads its parameters bijectively. So the pullback of `F` has
the dimension of the space `W` of the parameters in `Sq` whose vector lies in `F`. -/
theorem finrank_comap_scalarChart (hLv : Lv * V = 1) (hG : Function.Injective G.mulVec)
    (hrange : ∀ y, (∃ x, G *ᵥ x = y) ↔ ∃ q ∈ Sq, y = V *ᵥ paramVec 0 q)
    {F : Submodule ℂ (T → ℂ)} {W : Submodule ℂ (Q → ℂ)} (hWS : W ≤ Sq)
    (hW : ∀ q ∈ Sq, V *ᵥ paramVec 0 q ∈ F ↔ q ∈ W) :
    finrank ℂ (F.comap G.mulVecLin) = finrank ℂ W := by
  have hq (x : D → ℂ) (q : Q → ℂ) (hx : G *ᵥ x = V *ᵥ paramVec 0 q) :
      chartParams Lv G x = q := by
    change qPart Lv (G *ᵥ x) = q
    rw [hx, qPart_V hLv]
  have hpres (x : D → ℂ) :
      G *ᵥ x = V *ᵥ paramVec 0 (chartParams Lv G x) ∧ chartParams Lv G x ∈ Sq := by
    obtain ⟨q, hqS, hx⟩ := (hrange _).1 ⟨x, rfl⟩
    rw [hq x q hx]
    exact ⟨hx, hqS⟩
  have hinj : Function.Injective (chartParams Lv G) := by
    intro x x' h
    apply hG
    rw [(hpres x).1, (hpres x').1, h]
  have hmap : (F.comap G.mulVecLin).map (chartParams Lv G) = W := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      change G *ᵥ x ∈ F at hx
      rw [(hpres x).1] at hx
      exact (hW _ (hpres x).2).1 hx
    · intro hqW
      obtain ⟨x, hx⟩ := (hrange _).2 ⟨q, hWS hqW, rfl⟩
      refine ⟨x, ?_, hq x q hx⟩
      change G *ᵥ x ∈ F
      rw [hx]
      exact (hW q (hWS hqW)).2 hqW
  rw [← hmap]
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq

/-- A scalar chart has as many coordinates as parameters. -/
theorem card_eq_finrank_of_scalarChart (hLv : Lv * V = 1) (hG : Function.Injective G.mulVec)
    (hrange : ∀ y, (∃ x, G *ᵥ x = y) ↔ ∃ q ∈ Sq, y = V *ᵥ paramVec 0 q) :
    Fintype.card D = finrank ℂ Sq := by
  have h := finrank_comap_scalarChart hLv hG hrange (F := ⊤) le_rfl
    fun q hq => ⟨fun _ => hq, fun _ => Submodule.mem_top⟩
  rwa [Submodule.comap_top, finrank_top, finrank_fintype_fun_eq_card] at h

end ScalarChart

/-! ### The equations at a jet step -/

section Steps

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R} {A : HodgeData S H}
  {arc : Bool} {b : Location A arc} (E : Extension b)

/-- Every jet of order `j + 1` in the output variables is the Taylor jet of an output. -/
theorem Extension.exists_out_taylor (j : Fin R)
    (y : Ambient.Space ℂ A.outputVariables.α (j.val + 1)) :
    ∃ o, Ambient.taylor (j.val + 1) E.output (Extension.out A o) = y := by
  classical
  have hspan := taylor_span_top (j.val + 1) (2 * R - 1) (by omega) E.output
  have hy : y ∈ Submodule.span ℂ (Set.range fun l : S.output.α =>
      Ambient.taylor (j.val + 1) E.output (monomial (A.outputColumns l).val (1 : ℂ))) := by
    have hr : (Set.range fun l : S.output.α =>
        Ambient.taylor (j.val + 1) E.output (monomial (A.outputColumns l).val (1 : ℂ))) =
        Set.range fun m : {m : A.outputVariables.α →₀ ℕ // m.degree < 2 * R - 1} =>
          Ambient.taylor (j.val + 1) E.output (monomial m.val (1 : ℂ)) := by
      ext t
      constructor
      · rintro ⟨l, rfl⟩
        exact ⟨A.outputColumns l, rfl⟩
      · rintro ⟨m, rfl⟩
        exact ⟨A.outputColumns.symm m, by simp⟩
    rw [hr, hspan]
    trivial
  obtain ⟨o, ho⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hy
  refine ⟨o, ?_⟩
  rw [← ho, Extension.out, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show monomial (A.outputColumns l).val (o l) = o l • monomial (A.outputColumns l).val 1 by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul]

/-- The jet of the output at order `j`. -/
def outJet (j : Fin R) :
    (Param S h d R → ℂ) →ₗ[ℂ] Ambient.Space ℂ A.outputVariables.α (j.val + 1) :=
  (E.outputChange j).toLinearMap ∘ₗ (Ambient.taylor (j.val + 1) E.output).toLinearMap ∘ₗ
    Outputs.outL A ∘ₗ Param.outputL

/-- The scalar equation at order `j`, as a linear map on the parameters. -/
def scalarStepMap (j : Fin R) :
    (Param S h d R → ℂ) →ₗ[ℂ] Ambient.Space ℂ A.outputVariables.α (j.val + 1) :=
  outJet E j + LinearMap.mulLeft ℂ (E.ramp j).val ∘ₗ A.includeJetL j ∘ₗ b.effectL j

theorem scalarStepMap_eq_zero_iff (j : Fin R) (q : Param S h d R → ℂ) :
    scalarStepMap E j q = 0 ↔ E.scalar j (Param.P q) (Param.I q) (Param.c q) (Param.x q)
      (Param.n q) (Param.output q) :=
  Iff.rfl

/-- Without `P, I, c, x, n` the scalar equation is the jet of the output. -/
theorem scalarStepMap_eq_outJet (j : Fin R) {q : Param S h d R → ℂ} (hP : Param.P q = 0)
    (hI : Param.I q = 0) (hc : Param.c q = 0) (hx : Param.x q = 0) (hn : Param.n q = 0) :
    scalarStepMap E j q = outJet E j q := by
  have he : b.effectL j q = 0 := by
    rw [Location.effectL_apply, hP, hI, hc, hx, hn]
    exact (b.effectL j).map_zero
  simp only [scalarStepMap, LinearMap.add_apply, LinearMap.comp_apply, he, map_zero, add_zero]

theorem exists_outJet (j : Fin R) (y : Ambient.Space ℂ A.outputVariables.α (j.val + 1)) :
    ∃ o : S.output.α → ℂ, outJet E j (Param.pure o) = y := by
  obtain ⟨o, ho⟩ := E.exists_out_taylor j ((E.outputChange j).symm y)
  refine ⟨o, ?_⟩
  change E.outputChange j (Ambient.taylor (j.val + 1) E.output (Extension.out A o)) = y
  rw [ho, AlgEquiv.apply_symm_apply]

theorem outJet_eq_zero_iff (j : Fin R) (q : Param S h d R → ℂ) :
    outJet E j q = 0 ↔ E.outputStep ((j.val : ℤ) + 1) (Param.output q) := by
  rw [outputStep_iff_taylor]
  exact map_eq_zero_iff (E.outputChange j) (E.outputChange j).injective

/-- The jets of the rows of `D` at order `j`. -/
def rowJets (j : Fin R) :
    (Param S h d R → ℂ) →ₗ[ℂ] (Request h d → Ambient.Space ℂ (Fin h) (j.val + 1)) where
  toFun q μ := E.inputChange j (Ambient.taylor (j.val + 1) E.endpoint
    (Extension.row (Param.D q) μ))
  map_add' q q' := by
    funext μ
    have hr : Extension.row (Param.D (q + q')) μ =
        Extension.row (Param.D q) μ + Extension.row (Param.D q') μ := polynomial_add _ _
    simp only [Pi.add_apply, hr, map_add]
  map_smul' t q := by
    funext μ
    have hr : Extension.row (Param.D (t • q)) μ = t • Extension.row (Param.D q) μ :=
      polynomial_smul _ _
    simp only [Pi.smul_apply, RingHom.id_apply, hr, map_smul]

/-- The leading terms of the equations at the step `j + 1`: the jets of the rows of `D` and the
jet of the output. -/
def leadMap (j : Fin R) : (Param S h d R → ℂ) →ₗ[ℂ]
    (Request h d → Ambient.Space ℂ (Fin h) (j.val + 1)) ×
      Ambient.Space ℂ A.outputVariables.α (j.val + 1) :=
  LinearMap.prod (rowJets E j) (outJet E j)

/-- The equations of the active step `j + 1`: the matching and the scalar equation. -/
def stepMap (j : Fin R) : (Param S h d R → ℂ) →ₗ[ℂ]
    (Request h d → Ambient.Space ℂ (Fin h) (j.val + 1)) ×
      Ambient.Space ℂ A.outputVariables.α (j.val + 1) :=
  LinearMap.prod (matchMap E j) (scalarStepMap E j)

/-- **Both maps are onto**, already on the parameters `D` and `o`, where they agree. -/
theorem exists_leadMap_eq (j : Fin R)
    (y : (Request h d → Ambient.Space ℂ (Fin h) (j.val + 1)) ×
      Ambient.Space ℂ A.outputVariables.α (j.val + 1)) :
    ∃ q, leadMap E j q = y ∧ stepMap E j q = y := by
  choose D hD using fun μ => exists_row_taylor j E.endpoint ((E.inputChange j).symm (y.1 μ))
  obtain ⟨o, ho⟩ := E.exists_out_taylor j ((E.outputChange j).symm y.2)
  let q : Param S h d R → ℂ := Param.mk 0 (fun p => D p.1 p.2) 0 0 0 0 o
  have hl : leadMap E j q = y := by
    refine Prod.ext (funext fun μ => ?_) ?_
    · change E.inputChange j (Ambient.taylor (j.val + 1) E.endpoint (polynomial (D μ))) = y.1 μ
      rw [hD μ, AlgEquiv.apply_symm_apply]
    · change E.outputChange j (Ambient.taylor (j.val + 1) E.output (Extension.out A o)) = y.2
      rw [ho, AlgEquiv.apply_symm_apply]
  refine ⟨q, hl, ?_⟩
  rw [← hl]
  have hP : polynomial (0 : Request h d → ℂ) = 0 := by simp [polynomial]
  refine Prod.ext (funext fun μ => ?_) (scalarStepMap_eq_outJet E j rfl rfl rfl rfl rfl)
  change E.inputChange j _ - ((b.relative j).rows (polynomial 0)).coeff _ =
    E.inputChange j _
  rw [hP, map_zero]
  simp

/-- The kernels of the equations and of their leading terms have the same dimension. -/
theorem finrank_ker_stepMap (j : Fin R) :
    finrank ℂ (LinearMap.ker (stepMap E j)) = finrank ℂ (LinearMap.ker (leadMap E j)) := by
  have h1 := (stepMap E j).finrank_range_add_finrank_ker
  have h2 := (leadMap E j).finrank_range_add_finrank_ker
  have r1 : LinearMap.range (stepMap E j) = ⊤ := LinearMap.range_eq_top.2 fun y =>
    let ⟨q, _, hq⟩ := exists_leadMap_eq E j y
    ⟨q, hq⟩
  have r2 : LinearMap.range (leadMap E j) = ⊤ := LinearMap.range_eq_top.2 fun y =>
    let ⟨q, hq, _⟩ := exists_leadMap_eq E j y
    ⟨q, hq⟩
  rw [r1, finrank_top] at h1
  rw [r2, finrank_top] at h2
  omega

/-- **The leading terms cut out the box of the active levels.** -/
theorem ker_leadMap (j : Fin R) :
    LinearMap.ker (leadMap E j) = activeBox E ((j.val : ℤ) + 1) := by
  ext q
  have hR : ¬(R : ℤ) < (j.val : ℤ) + 1 := by omega
  have h1 : rowJets E j q = 0 ↔
      ∀ μ, Ambient.taylor (j.val + 1) E.endpoint (Extension.row (Param.D q) μ) = 0 := by
    constructor
    · intro hq μ
      exact (map_eq_zero_iff (E.inputChange j) (E.inputChange j).injective).1 (congrFun hq μ)
    · intro hq
      funext μ
      change E.inputChange j _ = 0
      rw [hq μ, map_zero]
  rw [LinearMap.mem_ker, leadMap, LinearMap.coe_prod, Function.prod_apply, Prod.mk_eq_zero, h1,
    rows_taylor_eq_zero_iff, outJet_eq_zero_iff]
  simp only [activeBox, Param.mem_box, mem_coordSub_const, const_unit_eq_zero, mem_outputSub, hR,
    false_implies, true_and]

end Steps

/-! ### The full row `top` -/

section Top

open Classical

variable {S : MarkedWires.Shape} {K : Region} {h d R : ℕ} {L : FI}
  {c : MarkedWires.Central S K h d} {H : Ranks.Hodge h d R} {A : HodgeData S H}
  {arc : Bool} {b : Location A arc} {E : Extension b} {f : Display S} {energy : ℝ}
  {m : L.α → ℝ} {D : Type} [Fintype D]

variable (e : Presentation c L R) {G : Matrix (ListIndex S) D ℂ} (hG : Function.Injective G.mulVec)
  (hrange : ∀ y, (∃ x, G *ᵥ x = y) ↔ ∃ z, ∃ q ∈ (⊤ : Submodule ℂ (Param S h d R → ℂ)),
    y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z q)

include hG hrange in
/-- On the chart of `top` the pullback of a level is the kernel level plus the parameters with
a presented vector in it. -/
theorem finrank_pull_top (F : Tape ℂ (ListIndex S)) (t : ℤ)
    {W : Submodule ℂ (Param S h d R → ℂ)}
    (hW : ∀ q, q ∈ W ↔ e.image (F t) (Param.P q) (Param.D q) (Param.I q) (Param.c q)
      (Param.x q) (Param.n q) (Param.output q)) :
    finrank ℂ (pull G F t) = finrank ℂ (e.kernel F t) + finrank ℂ W := by
  obtain ⟨Lv, hLv⟩ := exists_centralMatrix_leftInverse e
  have h := finrank_comap_chart hLv hG hrange (F t)
  have hp : ((F t).comap G.mulVecLin).map (chartParams Lv G) = W := by
    ext q
    rw [mem_map_comap_chart hLv hrange _ q, hW]
    exact ⟨fun ⟨_, z, hz⟩ => ⟨z, by rwa [centralMatrix_mulVec] at hz⟩,
      fun ⟨z, hz⟩ => ⟨Submodule.mem_top, z, by rwa [centralMatrix_mulVec]⟩⟩
  have hk : (F t).comap (zPart ((centralMatrix e).map (Int.cast : ℤ → ℂ))) = e.kernel F t := by
    ext z
    simp only [Submodule.mem_comap, zPart_apply, centralMatrix_mulVec]
    rfl
  change finrank ℂ ((F t).comap G.mulVecLin) = _
  rw [h, hp, hk, add_comm]

include hG hrange in
/-- **The active levels of `top`**: the kernel level plus the parameters of active level at
least `t`. -/
theorem finrank_top_active (g : CentralFlags e E f energy m) (t : ℤ) :
    finrank ℂ (pull G f.active t) = finrank ℂ (e.kernel f.active t) +
      (Finset.univ.filter fun k : Param S h d R => t ≤ (activeLevel A k : ℤ)).card := by
  by_cases ht : 0 < t ∧ t ≤ R
  · obtain ⟨j, rfl⟩ : ∃ j : Fin R, t = (j.val : ℤ) + 1 :=
      ⟨⟨(t - 1).toNat, by omega⟩, by simp only; omega⟩
    have hW : ∀ q, q ∈ LinearMap.ker (stepMap E j) ↔ e.image (f.active ((j.val : ℤ) + 1))
        (Param.P q) (Param.D q) (Param.I q) (Param.c q) (Param.x q) (Param.n q)
        (Param.output q) := by
      intro q
      rw [g.active, Extension.active_succ_iff, LinearMap.mem_ker, stepMap, LinearMap.coe_prod,
        Function.prod_apply, Prod.mk_eq_zero, matchMap_eq_zero_iff, scalarStepMap_eq_zero_iff]
    rw [finrank_pull_top e hG hrange f.active _ hW, finrank_ker_stepMap, ker_leadMap,
      finrank_activeBox E A.order_pos]
  · have hW : ∀ q, q ∈ activeBox E t ↔ e.image (f.active t) (Param.P q) (Param.D q)
        (Param.I q) (Param.c q) (Param.x q) (Param.n q) (Param.output q) := by
      intro q
      rw [g.active]
      exact mem_activeBox_off E ht q
    rw [finrank_pull_top e hG hrange f.active t hW, finrank_activeBox E A.order_pos]

include hG hrange in
/-- **The dormant levels of `top`**: the kernel level plus the parameters of dormant level at
least `t`. -/
theorem finrank_top_dormant (g : CentralFlags e E f energy m) (t : ℤ) :
    finrank ℂ (pull G f.dormant t) = finrank ℂ (e.kernel f.dormant t) +
      (Finset.univ.filter fun k : Param S h d R => t ≤ (dormantLevel A k : ℤ)).card := by
  have hW : ∀ q, q ∈ dormantBox E t ↔ e.image (f.dormant t) (Param.P q) (Param.D q)
      (Param.I q) (Param.c q) (Param.x q) (Param.n q) (Param.output q) := by
    intro q
    rw [g.dormant, mem_dormantBox]
  rw [finrank_pull_top e hG hrange f.dormant t hW, finrank_dormantBox E A.order_pos]

end Top

/-! ### The scalar rows `CX`, `C` and `CN` -/

section Scalar

open Classical

variable {S : MarkedWires.Shape} {K : Region} {h d R : ℕ} {L : FI}
  {c : MarkedWires.Central S K h d} {H : Ranks.Hodge h d R} {A : HodgeData S H}
  {arc : Bool} {b : Location A arc} {E : Extension b} {f : Display S} {energy : ℝ}
  {m : L.α → ℝ} {D : Type} [Fintype D]

variable (e : Presentation c L R) (g : CentralFlags e E f energy m)
  {Sq : Submodule ℂ (Param S h d R → ℂ)}
  (hSq : ∀ q ∈ Sq, Param.P q = 0 ∧ Param.D q = 0 ∧ Param.I q = 0 ∧ Param.output q = 0)
  {G : Matrix S.shared.α D ℂ} (hG : Function.Injective G.mulVec)
  (hrange : ∀ y, (∃ x, fromRows 0 G *ᵥ x = y) ↔
    ∃ q ∈ Sq, y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec 0 q)

include hSq hG hrange in
/-- A level of the scalar list which asks for `c, x, n` to vanish above `R` and for the output
to lie in `outputStep t` has, on a scalar row, all the coordinates through `R` and none above. -/
theorem finrank_scalar_level {F : Submodule ℂ (ListIndex S → ℂ)} (t : ℤ)
    (hF : ∀ c x n o, e.vector 0 0 0 0 c x n o ∈ F ↔
      ((R : ℤ) < t → c = 0 ∧ x = 0 ∧ n = 0) ∧ E.outputStep t o) :
    finrank ℂ (F.comap (fromRows 0 G).mulVecLin) =
      (Finset.univ.filter fun _ : D => t ≤ (R : ℤ)).card := by
  obtain ⟨Lv, hLv⟩ := exists_centralMatrix_leftInverse e
  have hG' := fromRows_zero_injective (S := S) hG
  by_cases hR : (R : ℤ) < t
  · have hW : ∀ q ∈ Sq, (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec 0 q ∈ F ↔
        q ∈ (⊥ : Submodule ℂ (Param S h d R → ℂ)) := by
      intro q hq
      obtain ⟨hP, hD, hI, hO⟩ := hSq q hq
      rw [centralMatrix_mulVec, hP, hD, hI, hO, hF, Submodule.mem_bot]
      constructor
      · rintro ⟨h1, -⟩
        obtain ⟨hc, hx, hn⟩ := h1 hR
        exact Param.eq_zero_of_blocks hP hD hI hc hx hn hO
      · rintro rfl
        exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, outputStep_zero A E t⟩
    rw [finrank_comap_scalarChart hLv hG' hrange bot_le hW, finrank_bot,
      Finset.filter_false_of_mem fun _ _ => by omega, Finset.card_empty]
  · have hW : ∀ q ∈ Sq, (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec 0 q ∈ F ↔
        q ∈ Sq := by
      intro q hq
      obtain ⟨hP, hD, hI, hO⟩ := hSq q hq
      rw [centralMatrix_mulVec, hP, hD, hI, hO, hF]
      exact ⟨fun _ => hq, fun _ => ⟨fun h' => absurd h' hR, outputStep_zero A E t⟩⟩
    rw [finrank_comap_scalarChart hLv hG' hrange le_rfl hW,
      ← card_eq_finrank_of_scalarChart hLv hG' hrange,
      Finset.filter_true_of_mem fun _ _ => by omega, Finset.card_univ]

include g hSq hG hrange in
/-- **The active levels of a scalar row** (`CX`, `C`, `CN`): on the tape before the jets every
coordinate has level `R`. -/
theorem finrank_scalarTape (t : ℤ) :
    finrank ℂ (scalarTape R G f.active t) = (Finset.univ.filter fun _ : D => t ≤ (R : ℤ)).card := by
  by_cases ht : 0 < t ∧ t ≤ R
  · obtain ⟨j, rfl⟩ : ∃ j : Fin R, t = (j.val : ℤ) + 1 :=
      ⟨⟨(t - 1).toNat, by omega⟩, by simp only; omega⟩
    rw [scalarTape_step, finrank_top, Module.finrank_fintype_fun_eq_card,
      Finset.filter_true_of_mem fun _ _ => by omega, Finset.card_univ]
  · rw [scalarTape_off G f.active (by omega)]
    change finrank ℂ (((f.active t).comap (matInr S.extra.α S.shared.α ℂ).mulVecLin).comap
      G.mulVecLin) = _
    rw [comap_matInr_comap]
    exact finrank_scalar_level e hSq hG hrange t fun c x n o => by
      rw [g.scalar_active_iff, E.active_scalar_iff ht]

include g hSq hG hrange in
/-- **The dormant levels of a scalar row** (`CX`, `C`, `CN`): every coordinate has level `R`. -/
theorem finrank_scalar_dormant (t : ℤ) :
    finrank ℂ (pull G (pull (matInr S.extra.α S.shared.α ℂ) f.dormant) t) =
      (Finset.univ.filter fun _ : D => t ≤ (R : ℤ)).card := by
  change finrank ℂ (((f.dormant t).comap (matInr S.extra.α S.shared.α ℂ).mulVecLin).comap
    G.mulVecLin) = _
  rw [comap_matInr_comap]
  exact finrank_scalar_level e hSq hG hrange t fun c x n o => by
    rw [g.scalar_dormant_iff, E.dormant_scalar_iff]

end Scalar

/-! ### The row `CXO` -/

section CXO

open Classical

variable {S : MarkedWires.Shape} {K : Region} {h d R : ℕ} {L : FI}
  {c : MarkedWires.Central S K h d} {H : Ranks.Hodge h d R} {A : HodgeData S H}
  {arc : Bool} {b : Location A arc} {E : Extension b} {f : Display S} {energy : ℝ}
  {m : L.α → ℝ} {D : Type} [Fintype D]

/-- The range of the chart `CXO` on the long list: `C`, `X` and `O` free. -/
theorem cxo_rowRange (e : Presentation c L R) (y : ListIndex S → ℂ) :
    (∃ x, fromRows 0 ((select (cxoLabels (S := S))).map (Int.cast : ℤ → ℂ)) *ᵥ x = y) ↔
      ∃ q ∈ cxoSpace (S := S) (h := h) (d := d) (R := R),
        y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec 0 q := by
  have hv (x : Unit ⊕ S.inputs.α ⊕ S.output.α → ℂ) :
      fromRows 0 ((select (cxoLabels (S := S))).map (Int.cast : ℤ → ℂ)) *ᵥ x =
        e.vector 0 0 0 0 (x (.inl ())) (fun i => x (.inr (.inl i))) 0
          (fun o => x (.inr (.inr o))) := by
    rw [vector_scalar, fromRows_mulVec, Matrix.zero_mulVec, mulVec_intCast]
    funext k
    rcases k with k | (⟨⟩ | i | i | o)
    · rfl
    · exact mv_select cxoLabels_injective x (.inl ())
    · exact mv_select cxoLabels_injective x (.inr (.inl i))
    · exact mv_select_off x _ (by rintro (_ | _ | _) h <;> cases h)
    · exact mv_select cxoLabels_injective x (.inr (.inr o))
  simp_rw [centralMatrix_mulVec]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨Param.mk 0 0 0 (x (.inl ())) (fun i => x (.inr (.inl i))) 0
      (fun o => x (.inr (.inr o))), ?_, hv x⟩
    rw [cxoSpace, Param.mem_box]
    exact ⟨(Submodule.mem_bot ℂ).2 rfl, (Submodule.mem_bot ℂ).2 rfl, (Submodule.mem_bot ℂ).2 rfl,
      Submodule.mem_top, Submodule.mem_top, (Submodule.mem_bot ℂ).2 rfl, Submodule.mem_top⟩
  · rintro ⟨q, hq, rfl⟩
    rw [cxoSpace, Param.mem_box] at hq
    obtain ⟨hP, hD, hI, -, -, hN, -⟩ := hq
    rw [Submodule.mem_bot] at hP hD hI hN
    refine ⟨Sum.elim (fun _ => Param.c q) (Sum.elim (Param.x q) (Param.output q)), ?_⟩
    rw [hv, hP, hD, hI, hN]
    rfl

variable (e : Presentation c L R) (g : CentralFlags e E f energy m)
  {G : Matrix S.shared.α D ℂ} (hG : Function.Injective G.mulVec)
  (hrange : ∀ y, (∃ x, fromRows 0 G *ᵥ x = y) ↔
    ∃ q ∈ cxoSpace (S := S) (h := h) (d := d) (R := R),
      y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec 0 q)

theorem cxoSpace_blocks {q : Param S h d R → ℂ} (hq : q ∈ cxoSpace) :
    Param.P q = 0 ∧ Param.D q = 0 ∧ Param.I q = 0 ∧ Param.n q = 0 := by
  rw [cxoSpace, Param.mem_box] at hq
  obtain ⟨hP, hD, hI, -, -, hN, -⟩ := hq
  exact ⟨(Submodule.mem_bot ℂ).1 hP, (Submodule.mem_bot ℂ).1 hD, (Submodule.mem_bot ℂ).1 hI,
    (Submodule.mem_bot ℂ).1 hN⟩

include hG hrange in
/-- A level of the scalar list which asks for `c, x, n` to vanish above `R` and for the output
to lie in `outputStep t` is `cxoBox t` on the chart of `CXO`. -/
theorem finrank_cxo_level {F : Submodule ℂ (ListIndex S → ℂ)} (t : ℤ)
    (hF : ∀ c x n o, e.vector 0 0 0 0 c x n o ∈ F ↔
      ((R : ℤ) < t → c = 0 ∧ x = 0 ∧ n = 0) ∧ E.outputStep t o) :
    finrank ℂ (F.comap (fromRows 0 G).mulVecLin) =
      (Finset.univ.filter fun k => t ≤ (cxoLevel A k : ℤ)).card := by
  obtain ⟨Lv, hLv⟩ := exists_centralMatrix_leftInverse e
  have hG' := fromRows_zero_injective (S := S) hG
  have hW : ∀ q ∈ cxoSpace, (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec 0 q ∈ F ↔
      q ∈ cxoBox E t := by
    intro q hq
    obtain ⟨hP, hD, hI, hN⟩ := cxoSpace_blocks hq
    rw [centralMatrix_mulVec, hP, hD, hI, hN, hF, mem_cxoBox]
    exact ⟨fun ⟨h1, h2⟩ => ⟨hq, fun hR => ⟨(h1 hR).1, (h1 hR).2.1⟩, h2⟩,
      fun ⟨_, h1, h2⟩ => ⟨fun hR => ⟨(h1 hR).1, (h1 hR).2, rfl⟩, h2⟩⟩
  rw [finrank_comap_scalarChart hLv hG' hrange (cxoBox_le E t) hW, finrank_cxoBox E A.order_pos]

include hG hrange in
/-- At a jet step the active level of `CXO` has the dimension of `cxoBox`: the scalar equation
and the jet of the output are both onto from `cxoSpace`. -/
theorem finrank_cxo_step (g : CentralFlags e E f energy m) (j : Fin R) :
    finrank ℂ ((f.active ((j.val : ℤ) + 1)).comap (fromRows 0 G).mulVecLin) =
      (Finset.univ.filter fun k => (j.val : ℤ) + 1 ≤ (cxoLevel A k : ℤ)).card := by
  obtain ⟨Lv, hLv⟩ := exists_centralMatrix_leftInverse e
  have hG' := fromRows_zero_injective (S := S) hG
  have hW : ∀ q ∈ cxoSpace, (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec 0 q ∈
      f.active ((j.val : ℤ) + 1) ↔ q ∈ cxoSpace ⊓ LinearMap.ker (scalarStepMap E j) := by
    intro q hq
    obtain ⟨hP, hD, hI, hN⟩ := cxoSpace_blocks hq
    rw [centralMatrix_mulVec, hP, hD, hI, hN, g.scalar_active_iff, Extension.active_succ_iff,
      Submodule.mem_inf, LinearMap.mem_ker, scalarStepMap_eq_zero_iff, hP, hI, hN]
    exact ⟨fun h => ⟨hq, h.2⟩, fun h => ⟨E.matchesRows_zero j, h.2⟩⟩
  have hsurj : ∀ φ : (Param S h d R → ℂ) →ₗ[ℂ] Ambient.Space ℂ A.outputVariables.α (j.val + 1),
      (∀ o : S.output.α → ℂ, φ (Param.pure o) = outJet E j (Param.pure o)) →
      (cxoSpace (S := S) (h := h) (d := d) (R := R)).map φ = ⊤ := by
    intro φ hφ
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨o, ho⟩ := exists_outJet E j y
    refine ⟨Param.pure o, ?_, by rw [hφ, ho]⟩
    rw [SetLike.mem_coe, cxoSpace, Param.mem_box]
    exact ⟨(Submodule.mem_bot ℂ).2 rfl, (Submodule.mem_bot ℂ).2 rfl, (Submodule.mem_bot ℂ).2 rfl,
      Submodule.mem_top, Submodule.mem_top, (Submodule.mem_bot ℂ).2 rfl, Submodule.mem_top⟩
  have h1 := RankTests.rank_loss (cxoSpace (S := S) (h := h) (d := d) (R := R))
    (scalarStepMap E j)
  have h2 := RankTests.rank_loss (cxoSpace (S := S) (h := h) (d := d) (R := R)) (outJet E j)
  rw [hsurj _ fun o => scalarStepMap_eq_outJet E j rfl rfl rfl rfl rfl] at h1
  rw [hsurj _ fun _ => rfl] at h2
  have hbox : cxoSpace ⊓ LinearMap.ker (outJet E j) = cxoBox E ((j.val : ℤ) + 1) := by
    ext q
    have hR : ¬(R : ℤ) < (j.val : ℤ) + 1 := by omega
    rw [Submodule.mem_inf, LinearMap.mem_ker, outJet_eq_zero_iff, mem_cxoBox]
    exact ⟨fun ⟨hq, ho⟩ => ⟨hq, fun h' => absurd h' hR, ho⟩, fun ⟨hq, _, ho⟩ => ⟨hq, ho⟩⟩
  rw [finrank_comap_scalarChart hLv hG' hrange inf_le_left hW, ← finrank_cxoBox E A.order_pos,
    ← hbox]
  omega

include g hG hrange in
/-- **The active levels of `CXO`**: `R` on `c` and `x`, the degree on the output. -/
theorem finrank_cxo_active (t : ℤ) :
    finrank ℂ (pull G (pull (matInr S.extra.α S.shared.α ℂ) f.active) t) =
      (Finset.univ.filter fun k => t ≤ (cxoLevel A k : ℤ)).card := by
  change finrank ℂ (((f.active t).comap (matInr S.extra.α S.shared.α ℂ).mulVecLin).comap
    G.mulVecLin) = _
  rw [comap_matInr_comap]
  by_cases ht : 0 < t ∧ t ≤ R
  · obtain ⟨j, rfl⟩ : ∃ j : Fin R, t = (j.val : ℤ) + 1 :=
      ⟨⟨(t - 1).toNat, by omega⟩, by simp only; omega⟩
    exact finrank_cxo_step e hG hrange g j
  · exact finrank_cxo_level e hG hrange t fun c x n o => by
      rw [g.scalar_active_iff, E.active_scalar_iff ht]

include g hG hrange in
/-- **The dormant levels of `CXO`**: `R` on `c` and `x`, the degree on the output. -/
theorem finrank_cxo_dormant (t : ℤ) :
    finrank ℂ (pull G (pull (matInr S.extra.α S.shared.α ℂ) f.dormant) t) =
      (Finset.univ.filter fun k => t ≤ (cxoLevel A k : ℤ)).card := by
  change finrank ℂ (((f.dormant t).comap (matInr S.extra.α S.shared.α ℂ).mulVecLin).comap
    G.mulVecLin) = _
  rw [comap_matInr_comap]
  exact finrank_cxo_level e hG hrange t fun c x n o => by
    rw [g.scalar_dormant_iff, E.dormant_scalar_iff]

end CXO

end
end SectionConjecture.LogBound.JointPlan.Centres
