import SectionConjecture.LogBound.JointPlan.Centres.Extension
import OAI.NumberTheory.Transcendence.Groups.Hodge.Split

/-!
# The dimensions of the dormant levels

Lemma 17.1 (`lem:table`, trrank 289–304), with the dormant flag of `Extension.dormant`: the Hodge
flag on `P` twisted by `R`, and the split centred flag on `D` with index `R + |ν|`
(`coefficientKernel`, Lemma 14.3 `lem:coefs`).

* `finrank_biSup_of_indep`: a supremum of an independent family over a finite set has the sum
  of the dimensions;
* `finrank_coefficient_F`: the Hodge flag of the coefficient space has `F^p` of dimension
  `#{ν | p ≤ H.p ν}`, from the Deligne splitting (`IsOpposed.F_eq_part`) and the types of the
  Hodge data;
* `finrank_coordSub`: the coordinates vanishing on a set leave the others free;
* `centredCoeff_injective`: the centred coefficients of the rows of `D` determine `D`, since
  recentring keeps the degree below `R` (`totalDegree_shift_le`) and can be undone
  (`shift_neg_shift`);
* `mem_dormantD_iff`, `finrank_dormantD`: the dormant level `t` on `D` (the condition in
  `Extension.dormant`) has dimension `#requests · #{ν | t ≤ R + |ν|}`.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence Groups Module

/-- A supremum of an independent family over a finite set has the sum of the dimensions. -/
theorem finrank_biSup_of_indep {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {A : ι → Submodule ℂ V} (hA : iSupIndep A) (s : Finset ι) :
    finrank ℂ (⨆ i ∈ s, A i : Submodule ℂ V) = ∑ i ∈ s, finrank ℂ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.sum_insert ha, ← ih]
    have hd : Disjoint (A a) (⨆ i ∈ s, A i) := by
      simpa using hA.disjoint_biSup (y := (s : Set ι)) (x := a) (by simpa using ha)
    have h := Submodule.finrank_sup_add_finrank_inf_eq (A a) (⨆ i ∈ s, A i)
    rw [hd.eq_bot, finrank_bot, add_zero] at h
    exact h

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}

/-- **The Hodge flag of the coefficient space.** `F^p` has one dimension for each request with
Hodge index at least `p`. -/
theorem finrank_coefficient_F (a : HodgeData S H) (arc : Bool) (p : ℤ) :
    finrank ℂ ((a.coefficient arc).F p) =
      (Finset.univ.filter fun ν : Request h d => p ≤ (H.p ν : ℤ)).card := by
  classical
  set M := a.coefficient arc
  have hop := M.opposed
  let T : Finset (ℤ × ℤ) := Finset.univ.image fun ν : Request h d => ((H.p ν : ℤ), (H.q ν : ℤ))
  have hzero : ∀ i ∉ T, M.piece i = ⊥ := by
    intro i hi
    have h0 := a.types arc i.1 i.2
    have hc : Nat.card {ν : Request h d // (H.p ν : ℤ) = i.1 ∧ (H.q ν : ℤ) = i.2} = 0 := by
      rw [Nat.card_eq_zero]
      left
      refine ⟨fun ⟨ν, h1, h2⟩ => hi (Finset.mem_image.2 ⟨ν, Finset.mem_univ _, ?_⟩)⟩
      exact Prod.ext h1 h2
    rw [hc] at h0
    exact Submodule.finrank_eq_zero.1 h0
  have hF : M.F p = ⨆ i ∈ T.filter (fun i => p ≤ i.1), M.piece i := by
    rw [hop.F_eq_part p]
    refine le_antisymm (iSup₂_le fun i hi => ?_) (iSup₂_le fun i hi => ?_)
    · by_cases hT : i ∈ T
      · exact le_iSup₂_of_le i (Finset.mem_filter.2 ⟨hT, hi⟩) le_rfl
      · change M.piece i ≤ _
        rw [hzero i hT]
        exact bot_le
    · exact DirectSum.le_part _ i (Finset.mem_filter.1 hi).2
  rw [hF, finrank_biSup_of_indep (A := M.piece) hop.independent_piece]
  have hcard : ∀ i ∈ T.filter (fun i => p ≤ i.1), finrank ℂ (M.piece i) =
      (Finset.univ.filter fun ν : Request h d =>
        ((H.p ν : ℤ), (H.q ν : ℤ)) = i).card := by
    intro i _
    rw [a.types arc i.1 i.2, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext ν
    simp [Prod.ext_iff]
  rw [Finset.sum_congr rfl hcard, ← Finset.card_biUnion]
  · congr 1
    ext ν
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, T,
      Finset.mem_image]
    constructor
    · rintro ⟨i, ⟨-, hi⟩, rfl⟩
      exact hi
    · intro hν
      exact ⟨_, ⟨⟨ν, rfl⟩, hν⟩, rfl⟩
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ν hi hj
    simp only [Finset.mem_filter] at hi hj
    exact hij (hi.2.symm.trans hj.2)

/-- The coordinates vanishing on a set: the others are free. -/
def coordSub {κ : Type} (P : κ → Prop) : Submodule ℂ (κ → ℂ) where
  carrier := {y | ∀ k, P k → y k = 0}
  add_mem' hy hy' k hk := by simp [hy k hk, hy' k hk]
  zero_mem' _ _ := rfl
  smul_mem' t y hy k hk := by simp [hy k hk]

theorem finrank_coordSub {κ : Type} [Fintype κ] (P : κ → Prop) [DecidablePred P] :
    finrank ℂ (coordSub P) = (Finset.univ.filter fun k => ¬P k).card := by
  let π : (κ → ℂ) →ₗ[ℂ] ({k // P k} → ℂ) := LinearMap.pi fun k => LinearMap.proj k.1
  have hker : coordSub P = LinearMap.ker π := by
    ext y
    simp only [LinearMap.mem_ker, funext_iff, π, LinearMap.pi_apply, LinearMap.proj_apply,
      Pi.zero_apply, Subtype.forall]
    rfl
  have hsurj : LinearMap.range π = ⊤ := by
    refine LinearMap.range_eq_top.2 fun v => ⟨fun k => if hk : P k then v ⟨k, hk⟩ else 0, ?_⟩
    funext k
    simp [π, k.2]
  have h := π.finrank_range_add_finrank_ker
  rw [hsurj, finrank_top, ← hker, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card,
    Fintype.card_subtype] at h
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  rw [Finset.card_univ] at hc
  change (Finset.univ.filter P).card + _ = _ at h
  omega

section Centred

variable {h d R : ℕ}

open MvPolynomial

/-- Recentring does not raise the total degree. -/
theorem totalDegree_shift_le (z : Fin h → ℂ) (p : MvPolynomial (Fin h) ℂ) :
    (Extension.shift z p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [Extension.shift, aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add, Finsupp.prod]
  have h1 : ∀ i, totalDegree (X i + C (z i) : MvPolynomial (Fin h) ℂ) ≤ 1 := fun i =>
    (totalDegree_add _ _).trans (by rw [totalDegree_X, totalDegree_C]; norm_num)
  calc totalDegree (∏ i ∈ m.support, (X i + C (z i)) ^ m i)
      ≤ ∑ i ∈ m.support, totalDegree ((X i + C (z i) : MvPolynomial (Fin h) ℂ) ^ m i) :=
        totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ =>
        (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (h1 i))
    _ ≤ p.totalDegree := le_totalDegree hm

/-- Recentring is undone by the opposite centre. -/
theorem shift_neg_shift (z : Fin h → ℂ) (p : MvPolynomial (Fin h) ℂ) :
    Extension.shift (-z) (Extension.shift z p) = p := by
  have hc : (Extension.shift (-z)).comp (Extension.shift z) = AlgHom.id ℂ _ := by
    refine MvPolynomial.algHom_ext fun j => ?_
    simp [Extension.shift]
  exact congrArg (fun φ : MvPolynomial (Fin h) ℂ →ₐ[ℂ] MvPolynomial (Fin h) ℂ => φ p) hc

theorem coeff_polynomial {e : ℕ} (c : Request h e → ℂ) (ν : Request h e) :
    (polynomial c).coeff (Finsupp.equivFunOnFinite.symm ν.exp) = c ν := by
  classical
  have hinj : ∀ x : Request h e, Finsupp.equivFunOnFinite.symm x.exp =
      Finsupp.equivFunOnFinite.symm ν.exp ↔ x = ν := fun x =>
    ⟨fun he => Request.ext fun i => by simpa using congrArg (fun f : Fin h →₀ ℕ => f i) he,
      fun hx => hx ▸ rfl⟩
  simp only [polynomial, coeff_sum, coeff_monomial, hinj, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

theorem totalDegree_polynomial {e : ℕ} (c : Request h e → ℂ) : (polynomial c).totalDegree ≤ e := by
  refine totalDegree_finsetSum_le fun ν _ => (totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simpa using ν.bound

/-- The centred coefficients of the rows of `D`. -/
def centredCoeff (z : Fin h → ℂ) : (Coeff h d R → ℂ) →ₗ[ℂ] (Coeff h d R → ℂ) where
  toFun D c := (Extension.shift z (Extension.row D c.1)).coeff
    (Finsupp.equivFunOnFinite.symm c.2.exp)
  map_add' D D' := by
    funext c
    have hr : Extension.row (D + D') c.1 = Extension.row D c.1 + Extension.row D' c.1 := by
      simp only [Extension.row, polynomial, Pi.add_apply, map_add, Finset.sum_add_distrib]
    simp [hr, MvPolynomial.coeff]
  map_smul' t D := by
    funext c
    have hr : Extension.row (t • D) c.1 = t • Extension.row D c.1 := by
      simp only [Extension.row, polynomial, Pi.smul_apply, map_smul, Finset.smul_sum]
    simp only [Pi.smul_apply, hr, map_smul, MvPolynomial.coeff_smul, smul_eq_mul,
      RingHom.id_apply]

/-- The centred coefficients determine `D`. -/
theorem centredCoeff_injective (z : Fin h → ℂ) :
    Function.Injective (centredCoeff (d := d) (R := R) z) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro D hD
  funext c
  have hzero : Extension.shift z (Extension.row D c.1) = 0 := by
    refine MvPolynomial.ext _ _ fun m => ?_
    by_contra hm'
    have hm : coeff m (Extension.shift z (Extension.row D c.1)) ≠ 0 := by simpa using hm'
    have hdeg : (m.sum fun _ e => e) ≤ R - 1 :=
      (le_totalDegree (mem_support_iff.2 hm)).trans
        ((totalDegree_shift_le z _).trans (totalDegree_polynomial _))
    have hb : ∑ i, (m : Fin h → ℕ) i ≤ R - 1 := by
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
    have h0 := congrFun hD (c.1, ⟨m, hb⟩)
    apply hm
    simpa [centredCoeff] using h0
  have hrow : Extension.row D c.1 = 0 := by
    rw [← shift_neg_shift z (Extension.row D c.1), hzero, map_zero]
  have := coeff_polynomial (fun ν => D (c.1, ν)) c.2
  change (Extension.row D c.1).coeff _ = _ at this
  rw [hrow] at this
  simpa using this.symm

/-- The condition on `D` in `Extension.dormant` at level `t`, as a subspace. -/
theorem mem_dormantD_iff (z : Fin h → ℂ) (t : ℤ) (D : Coeff h d R → ℂ) :
    D ∈ (coordSub fun c : Coeff h d R => (R : ℤ) + c.2.degree < t).comap (centredCoeff z) ↔
      ∀ μ (ν : Request h (R - 1)), (R : ℤ) + ν.degree < t →
        (Extension.shift z (Extension.row D μ)).coeff
          (Finsupp.equivFunOnFinite.symm ν.exp) = 0 :=
  ⟨fun hD μ ν hν => hD (μ, ν) hν, fun hD c hc => hD c.1 c.2 hc⟩

/-- **The dormant level on `D`.** The centred coefficients of degree `j` have dormant index
`R + j`, for every request. -/
theorem finrank_dormantD (z : Fin h → ℂ) (t : ℤ) :
    finrank ℂ ((coordSub fun c : Coeff h d R => (R : ℤ) + c.2.degree < t).comap
      (centredCoeff z)) =
      Fintype.card (Request h d) *
        (Finset.univ.filter fun ν : Request h (R - 1) => t ≤ (R : ℤ) + ν.degree).card := by
  classical
  let Ψ := LinearEquiv.ofInjectiveEndo (centredCoeff (d := d) (R := R) z)
    (centredCoeff_injective z)
  have hc : (coordSub fun c : Coeff h d R => (R : ℤ) + c.2.degree < t).comap (centredCoeff z) =
      (coordSub fun c : Coeff h d R => (R : ℤ) + c.2.degree < t).comap Ψ.toLinearMap := rfl
  rw [hc, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq, finrank_coordSub]
  rw [← Finset.card_univ, ← Finset.card_product]
  congr 1
  ext c
  simp

end Centred

end
end SectionConjecture.LogBound.JointPlan.Centres
