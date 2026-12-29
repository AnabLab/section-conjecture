import SectionConjecture.LogBound.LocalSplitting.TwoCentres

/-!
# The arc increments from one chart series

`trperiod.tex` l.766–848 and 982–1013, `trmark.tex` l.119–141. On the arc the point `Q` of `A` is
recovered by the fixed étale inverse from the corrected designated coordinates
`q_{≤k²}(t) + e`. So a chart coordinate of the moving argument `T + l(Q_a(t, e) + ξ_A(Δ))` comes
from one fixed series `Φ(q, Δ)`, in the designated coordinates `q` (variables `P`) and the common
variables `B`, by substituting the corrected coordinates for `q`. These are series in the time
and error roots `A` (`liftSubst r B`). Putting the time and error roots equal to `a` is then the
same as putting `q` equal to the values of the corrected coordinates at `a` (`spec_run_lift`).
By the corrected equality these values are the designated coordinates of `Q_ϖ`, so the arc
increment specializes to `Φ` at `Q_ϖ` (`spec_eq_of_chart`). What remains of the input of
`spec_base_eq` for a moved coordinate is that `Φ` at `Q_ϖ` is `u(q_b) - u(q_a)` plus the common
increment. The construction of `Φ` and the convergent evaluations stay inputs.

* `sliceAt k f`: the coefficients of `f` with `B`-part `k`, a series in the `P`-variables.
  `coeff_spec_eq_eval`: a coefficient of a specialization is the value of a slice.
* `liftSubst r B`: the substitution `r` of the `P`-variables, with the `B`-variables kept.
  `sliceAt_run`: slices commute with it.
* `spec_run_lift`: **specializing after the lifted substitution is specializing at the
  substituted point**, from the convergence hypotheses `RunConv` of each slice.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds VolumeComparison Puiseux MarkedCharts
open MovingGates Specialize

/-! ## Slices -/

section Slice

variable {P B K : Type} [Field K]

/-- The coefficients of `f` whose exponent has `B`-part `k`, as a series in the `P`-variables. -/
def sliceAt (k : B → ℤ) (f : Puiseux (P ⊕ B) K) : Puiseux P K where
  coeff m := f.coeff (Sum.elim m k)
  isPWO_support' := (f.isPWO_support.image_of_monotone
    (f := fun (i : P ⊕ B → ℤ) (x : P) => i (Sum.inl x)) fun _ _ h x => h (Sum.inl x)).mono
    fun m hm => ⟨Sum.elim m k, hm, rfl⟩

@[simp] theorem coeff_sliceAt (k : B → ℤ) (f : Puiseux (P ⊕ B) K) (m : P → ℤ) :
    (sliceAt k f).coeff m = f.coeff (Sum.elim m k) := rfl

/-- A coefficient of a specialization is the value of a slice. -/
theorem coeff_spec_eq_eval [Fintype P] {W : Type} [NormedField W] (σ : K →+* W) (a : P → W)
    (f : Puiseux (P ⊕ B) K) (k : B → ℤ) : (spec σ a f).coeff k = eval σ a (sliceAt k f) := rfl

end Slice

/-! ## The substitution of the designated coordinates, keeping the common variables -/

section Lift

variable {P A K : Type} [Field K] (r : Subst P A K)

/-- The substitution `r` of the `P`-variables, keeping the `B`-variables. -/
def liftSubst (B : Type) : Subst (P ⊕ B) (A ⊕ B) K where
  moved := r.moved.map Function.Embedding.inl
  ι := Sum.map r.ι id
  ι_inj := by
    rintro (i | i) (j | j) hi hj h <;>
      simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, id] at h
    · exact congrArg Sum.inl (r.ι_inj i j (fun h' => hi ((Finset.mem_map' _).mpr h'))
        (fun h' => hj ((Finset.mem_map' _).mpr h')) h)
    · exact congrArg Sum.inr h
  new := r.new.map Function.Embedding.inl
  new_ι := by
    rintro (p | b) hj h
    · exact r.new_ι p (fun h' => hj ((Finset.mem_map' _).mpr h'))
        ((Finset.mem_map' Function.Embedding.inl).mp h)
    · simp [Finset.mem_map] at h
  U := Sum.elim (fun p => rename Function.Embedding.inl (r.U p)) 0
  U_supp := by
    rintro (p | b) hj a ha
    · have hp : p ∈ r.moved := (Finset.mem_map' _).mp hj
      simp only [Sum.elim_inl] at ha
      rw [support_rename] at ha
      obtain ⟨a', ha', rfl⟩ := ha
      obtain ⟨h0, hne, hnew⟩ := r.U_supp p hp a' ha'
      refine ⟨(pad_nonneg _ _).mpr h0,
        fun h => hne (pad_injective _ (h.trans (map_zero _).symm)), ?_⟩
      rintro (y | y) hy
      · exact (pad_apply Function.Embedding.inl a' y).trans
          (hnew y (fun h => hy ((Finset.mem_map' _).mpr h)))
      · exact pad_off _ _ (by rintro ⟨x, hx⟩; exact Sum.inl_ne_inr hx)
    · simp [Finset.mem_map] at hj

variable {B : Type}

theorem lift_moved_inl {p : P} : Sum.inl p ∈ (liftSubst r B).moved ↔ p ∈ r.moved :=
  Finset.mem_map' _

theorem lift_moved_inr {b : B} : Sum.inr b ∉ (liftSubst r B).moved := by
  simp [liftSubst, Finset.mem_map]

variable [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [Fintype A] in
/-- The lifted renaming keeps the `B`-part of the exponent. -/
theorem lift_rename (m : P → ℤ) (k : B → ℤ) :
    (liftSubst r B).rename (Sum.elim m k) = Sum.elim (r.rename m) k := by
  funext x
  rcases x with y | b
  · by_cases hy : ∃ p, p ∉ r.moved ∧ r.ι p = y
    · obtain ⟨p, hp, rfl⟩ := hy
      have hp' : Sum.inl p ∉ (liftSubst r B).moved := fun h => hp ((lift_moved_inl r).mp h)
      rw [Sum.elim_inl, r.rename_ι hp,
        show (Sum.inl (r.ι p) : A ⊕ B) = (liftSubst r B).ι (Sum.inl p) from rfl,
        (liftSubst r B).rename_ι hp', Sum.elim_inl]
    · simp only [not_exists, not_and] at hy
      rw [Sum.elim_inl, Subst.rename_apply, Subst.rename_apply, Finset.sum_eq_zero,
        Finset.sum_eq_zero]
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_compl] at hp
        exact absurd hp.2 (hy p hp.1)
      · rintro (p | b) hj
        · simp only [Finset.mem_filter, Finset.mem_compl] at hj
          exact absurd (Sum.inl.inj hj.2) (hy p (fun h => hj.1 ((lift_moved_inl r).mpr h)))
        · simp only [Finset.mem_filter, Finset.mem_compl] at hj
          exact absurd hj.2 (by simp [liftSubst])
  · rw [Sum.elim_inr, show (Sum.inr b : A ⊕ B) = (liftSubst r B).ι (Sum.inr b) from rfl,
      (liftSubst r B).rename_ι (lift_moved_inr r), Sum.elim_inr]

omit [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
/-- The lifted products of the substituted series are the original ones, renamed. -/
theorem lift_prodU (m : P → ℤ) (k : B → ℤ) :
    (liftSubst r B).prodU (Sum.elim m k) = rename Function.Embedding.inl (r.prodU m) := by
  rw [Subst.prodU, Subst.prodU, map_prod,
    show (liftSubst r B).moved = r.moved.map Function.Embedding.inl from rfl, Finset.prod_map]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [map_pow]
  rfl

omit [Fintype A] in
/-- The coefficients of a lifted term: only the `B`-part of the exponent survives. -/
theorem coeff_lift_term (F : Puiseux (P ⊕ B) K) (m : P → ℤ) (m'' : A → ℤ) (k k' : B → ℤ) :
    ((liftSubst r B).term F (Sum.elim m k')).coeff (Sum.elim m'' k) =
      if k' = k then (r.term (sliceAt k F) m).coeff m'' else 0 := by
  have hcond : (∀ j ∈ (liftSubst r B).moved, 0 ≤ (Sum.elim m k' : P ⊕ B → ℤ) j) ↔
      ∀ p ∈ r.moved, 0 ≤ m p := by
    constructor
    · intro h p hp
      exact h (Sum.inl p) ((lift_moved_inl r).mpr hp)
    · rintro h (p | b) hj
      · exact h p ((lift_moved_inl r).mp hj)
      · exact absurd hj (lift_moved_inr r)
  by_cases hm : ∀ p ∈ r.moved, 0 ≤ m p
  · rw [Subst.term, ite_eq_left (hcond.mpr hm), lift_rename, lift_prodU,
      HahnSeries.coeff_single_mul, elim_sub]
    by_cases hk : k' = k
    · subst hk
      rw [sub_self, ← pad_inl, coeff_rename, ite_eq_left rfl, Subst.term, ite_eq_left hm,
        HahnSeries.coeff_single_mul, coeff_sliceAt]
    · rw [ite_eq_right hk, coeff_rename_off _ _ ?_, mul_zero]
      rintro ⟨x, hx⟩
      rw [pad_inl] at hx
      refine hk (funext fun b => ?_)
      have := congrFun hx (Sum.inr b)
      simp only [Sum.elim_inr, Pi.zero_apply, Pi.sub_apply] at this
      omega
  · rw [Subst.term, ite_eq_right (mt hcond.mp hm), HahnSeries.coeff_zero]
    split_ifs
    · rw [Subst.term, ite_eq_right hm, HahnSeries.coeff_zero]
    · rfl

/-- **Slices commute with the lifted substitution.** -/
theorem sliceAt_run (F : Puiseux (P ⊕ B) K) (k : B → ℤ) :
    sliceAt k ((liftSubst r B).run F) = r.run (sliceAt k F) := by
  ext m''
  rw [coeff_sliceAt]
  let e : (P → ℤ) ↪ (P ⊕ B → ℤ) := ⟨fun m => Sum.elim m k, elim_injective_left k⟩
  have ht := (r.family (sliceAt k F)).finite_co_support m''
  have hR : (r.run (sliceAt k F)).coeff m'' =
      ∑ m ∈ ht.toFinset, (r.term (sliceAt k F) m).coeff m'' :=
    HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset fun m hm =>
      Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr hm)
  have hL : ((liftSubst r B).run F).coeff (Sum.elim m'' k) =
      ∑ i ∈ ht.toFinset.map e, ((liftSubst r B).term F i).coeff (Sum.elim m'' k) := by
    refine HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset fun i hi => ?_
    change ((liftSubst r B).term F i).coeff (Sum.elim m'' k) ≠ 0 at hi
    rw [← Sum.elim_comp_inl_inr i, coeff_lift_term] at hi
    split_ifs at hi with hk
    · rw [Finset.mem_coe, Finset.mem_map]
      refine ⟨i ∘ Sum.inl, (Set.Finite.mem_toFinset _).mpr hi, ?_⟩
      change Sum.elim (i ∘ Sum.inl) k = i
      rw [← hk]
      exact Sum.elim_comp_inl_inr i
    · exact absurd rfl hi
  rw [hL, hR, Finset.sum_map]
  refine Finset.sum_congr rfl fun m _ => ?_
  change ((liftSubst r B).term F (Sum.elim m k)).coeff (Sum.elim m'' k) = _
  rw [coeff_lift_term, ite_eq_left rfl]

omit [DecidableEq P] [Fintype A] [DecidableEq A] [DecidableEq B] in
/-- The slices of a series in the domain of the lifted substitution are in the domain of the
substitution. -/
theorem sliceAt_rooted {F : Puiseux (P ⊕ B) K} (hF : F ∈ (liftSubst r B).Rooted) (k : B → ℤ) :
    sliceAt k F ∈ r.Rooted :=
  fun m hm p hp => hF (Sum.elim m k) hm (Sum.inl p) ((lift_moved_inl r).mpr hp)

variable {W : Type} [NormedField W] [CompleteSpace W] (σ : K →+* W) (a : A → W)

/-- **Specializing after the lifted substitution is specializing at the substituted point.**
Putting the time and error roots equal to `a` after substituting the corrected coordinates for
the designated coordinates `P` is putting `P` equal to the values of the corrected coordinates at
`a`. The convergence hypotheses are those of `Specialize.eval_run` for each slice. -/
theorem spec_run_lift {F : Puiseux (P ⊕ B) K} (hF : F ∈ (liftSubst r B).Rooted)
    (hc : ∀ k, RunConv r σ a (sliceAt k F)) :
    spec σ a ((liftSubst r B).run F) = spec σ (subPt r σ a) F := by
  ext k
  rw [coeff_spec_eq_eval, coeff_spec_eq_eval, sliceAt_run, ((hc k).value (sliceAt_rooted r hF k)).2]

omit [Fintype P] [DecidableEq A] [Fintype B] [DecidableEq B] [CompleteSpace W] in
/-- When all designated coordinates are substituted, the substituted point is the point of the
values of the corrected coordinates; by the corrected equality, the designated coordinates `c`
of `Q_ϖ`. -/
theorem subPt_eq_of_corrected (hall : ∀ p, p ∈ r.moved) {c : P → K}
    (hcorr : ∀ p, eval σ a (r.U p) = σ (c p)) : subPt r σ a = σ ∘ c := by
  funext p
  change (if p ∈ r.moved then eval σ a (r.U p) else a (r.ι p)) = σ (c p)
  rw [ite_eq_left (hall p), hcorr p]

/-- **The arc increment of a moved coordinate from the chart series.** If the arc substitution
replaces the coordinate `v` by the chart series `Φ` with the corrected coordinates substituted
for all designated coordinates, and the corrected coordinates take the values `σ ∘ c` at `a`,
then the specialized arc increment is `Φ` specialized at `σ ∘ c`. -/
theorem spec_eq_of_chart {V : Type} (s : Subst V (A ⊕ B) K) (v : V)
    {Φ : Puiseux (P ⊕ B) K} (hsU : s.U v = (liftSubst r B).run Φ)
    (hΦ : Φ ∈ (liftSubst r B).Rooted) (hc : ∀ k, RunConv r σ a (sliceAt k Φ))
    (hall : ∀ p, p ∈ r.moved) {c : P → K} (hcorr : ∀ p, eval σ a (r.U p) = σ (c p)) :
    spec σ a (s.U v) = spec σ (σ ∘ c) Φ := by
  rw [hsU, spec_run_lift r σ a hΦ hc, subPt_eq_of_corrected r σ a hall hcorr]

end Lift

end SectionConjecture.LogBound.LocalSplitting
