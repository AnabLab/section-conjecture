import SectionConjecture.LogBound.JointPlan.Centres.Counts

/-!
# The cumulative matching space

Lemma 17.1 (`lem:table`, trrank 289–304: "At steps 1 through R the rank of the zero-output
equations is the rank of the corresponding jets … On the constant line the lifts to `D_M` are
simply …"). The tape of a row before the jets uses the cumulative matching space
`M_j = Sq ∩ {matchesRows i for all i ≤ j}` (`matchSpace`). Here we compute its dimension.

* `antitone_of_simultaneous`: a flag with a simultaneous frame decreases;
* `Extension.exists_scalar`: the scalar equation can be solved in the output, since the output
  has all monomials of degree below `2R - 1`;
* `matchesRows_of_le`: hence matching at order `j` gives matching at every lower order, by the
  active flags of `CentralFlags`; so `M_j` is cut out by the matching at order `j` alone
  (`mem_matchSpace_iff`);
* `finrank_matchSpace`: if `Sq` contains all the `D` columns, the matching at order `j` has full
  rank, one jet of order `j + 1` for each request: `dim M_j + #requests · dim J_{j+1} = dim Sq`.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Equations.Jet MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds Groups FlagInterpolation
open Matrix Module

/-- A flag with a simultaneous frame decreases. -/
theorem antitone_of_simultaneous {S : MarkedWires.Shape} {K : Region} {h d R : ℕ} {L : FI}
    {c : MarkedWires.Central S K h d} {e : Presentation c L R} {arc : Bool}
    {F : Tape ℂ (ListIndex S)} {B : ℝ} (hS : Simultaneous e arc F B) : Antitone F := by
  obtain ⟨dd, M, hshow, -⟩ := hS
  rw [← hshow.eq]
  exact fun _ _ hpq => Submodule.map_mono (anti_std hpq)

section Taylor

variable {σ : Type}

/-- Every jet of order `n ≤ N` at any centre is the Taylor jet of a polynomial of degree
below `N`. -/
theorem taylor_span_top (n N : ℕ) (hn : n ≤ N) (z : σ → ℂ) :
    Submodule.span ℂ (Set.range fun m : {m : σ →₀ ℕ // m.degree < N} =>
      Ambient.taylor n z (monomial m.val (1 : ℂ))) = ⊤ := by
  have h := Ambient.ideal n N z (fun _ : Unit => (1 : MvPolynomial σ ℂ)) hn
  have h1 : Ideal.span (Set.range (Ambient.taylor n z ∘
      (fun _ : Unit => (1 : MvPolynomial σ ℂ)))) = ⊤ :=
    (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨(), map_one _⟩)
  rw [h1] at h
  have h2 : Ambient.span n N z (fun _ : Unit => (1 : MvPolynomial σ ℂ)) = ⊤ := by
    rw [h]
    rfl
  rw [← h2]
  unfold Ambient.span
  congr 1
  ext y
  simp only [Set.mem_range, Function.comp_apply, Equations.Jet.equations, mul_one]
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨(m, ()), rfl⟩
  · rintro ⟨⟨m, u⟩, rfl⟩
    exact ⟨m, rfl⟩

end Taylor

section Match

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R} {a : HodgeData S H}
  {arc : Bool} {b : Location a arc} (E : Extension b)

namespace Extension

/-- **The scalar equation can be solved in the output.** The output has all monomials of degree
below `2R - 1`, and their Taylor jets of order `j + 1 ≤ R` span. -/
theorem exists_scalar (j : Fin R) (P : Request h d → ℂ) (I : S.equations.α → ℂ) (c : ℂ)
    (x n : S.inputs.α → ℂ) : ∃ o, E.scalar j P I c x n o := by
  classical
  set y := (E.outputChange j).symm (-((E.ramp j).val * a.includeJet j (b.effect j P I c x n)))
  have hspan := taylor_span_top (j.val + 1) (2 * R - 1) (by omega) E.output
  have hy : y ∈ Submodule.span ℂ (Set.range fun l : S.output.α =>
      Ambient.taylor (j.val + 1) E.output (monomial (a.outputColumns l).val (1 : ℂ))) := by
    have hr : (Set.range fun l : S.output.α =>
        Ambient.taylor (j.val + 1) E.output (monomial (a.outputColumns l).val (1 : ℂ))) =
        Set.range fun m : {m : a.outputVariables.α →₀ ℕ // m.degree < 2 * R - 1} =>
          Ambient.taylor (j.val + 1) E.output (monomial m.val (1 : ℂ)) := by
      ext t
      constructor
      · rintro ⟨l, rfl⟩
        exact ⟨a.outputColumns l, rfl⟩
      · rintro ⟨m, rfl⟩
        exact ⟨a.outputColumns.symm m, by simp⟩
    rw [hr, hspan]
    trivial
  obtain ⟨o, ho⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hy
  refine ⟨o, ?_⟩
  unfold Extension.scalar
  have hout : Ambient.taylor (j.val + 1) E.output (out a o) = y := by
    rw [← ho, out, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show monomial (a.outputColumns l).val (o l) = o l • monomial (a.outputColumns l).val 1 by
      rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
  rw [hout, AlgEquiv.apply_symm_apply]
  ring

end Extension

/-- The matching equations at order `j`, as one linear map on the parameters. -/
def matchMap (j : Fin R) :
    (Param S h d R → ℂ) →ₗ[ℂ] (Request h d → Ambient.Space ℂ (Fin h) (j.val + 1)) where
  toFun q μ := E.inputChange j (Ambient.taylor (j.val + 1) E.endpoint
      (Extension.row (Param.D q) μ)) -
    ((b.relative j).rows (polynomial (Param.P q))).coeff (Finsupp.equivFunOnFinite.symm μ.exp)
  map_add' q q' := by
    funext μ
    have hr : Extension.row (Param.D (q + q')) μ =
        Extension.row (Param.D q) μ + Extension.row (Param.D q') μ := polynomial_add _ _
    simp only [Pi.add_apply]
    rw [hr, Param.P_add, polynomial_add]
    simp only [map_add]
    rw [coeff_add_apply]
    abel
  map_smul' t q := by
    funext μ
    have hr : Extension.row (Param.D (t • q)) μ = t • Extension.row (Param.D q) μ :=
      polynomial_smul _ _
    have hP : Param.P (t • q) = t • Param.P q := rfl
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [hr, hP, polynomial_smul]
    simp only [map_smul]
    rw [coeff_smul_apply, smul_sub]

theorem matchMap_eq_zero_iff (j : Fin R) (q : Param S h d R → ℂ) :
    matchMap E j q = 0 ↔ E.matchesRows j (Param.P q) (Param.D q) := by
  constructor
  · intro hq μ
    exact sub_eq_zero.1 (congrFun hq μ)
  · intro hq
    funext μ
    exact sub_eq_zero.2 (hq μ)

variable {K : Region} {L : FI} {c : MarkedWires.Central S K h d} {f : Display S} {energy : ℝ}
  {m : L.α → ℝ}

/-- **Matching is coherent across the orders.** Matching at order `j` gives matching at every
lower order: complete the parameters by an output solving the scalar equation, so that they are
active at `j + 1`; the active flag decreases. -/
theorem matchesRows_of_le (e : Presentation c L R) (g : CentralFlags e E f energy m)
    (hanti : Antitone f.active) {j i : Fin R} (hij : i ≤ j) {P : Request h d → ℂ}
    {D : Coeff h d R → ℂ} (hm : E.matchesRows j P D) : E.matchesRows i P D := by
  obtain ⟨o, ho⟩ := E.exists_scalar j P 0 0 0 0
  have hact : E.active ((j.val : ℤ) + 1) P D 0 0 0 0 o := by
    refine ⟨fun i' hi' => ?_, fun hR => absurd hR (by omega)⟩
    have : i' = j := Fin.ext (by omega)
    subst this
    exact ⟨hm, ho⟩
  obtain ⟨z, hz⟩ := (g.active _ _ _ _ _ _ _ _).2 hact
  have hi : E.active ((i.val : ℤ) + 1) P D 0 0 0 0 o :=
    (g.active _ _ _ _ _ _ _ _).1 ⟨z, hanti (by simpa using hij) hz⟩
  exact (hi.1 i rfl).1

/-- The cumulative matching space is cut out by the matching at its last order. -/
theorem mem_matchSpace_iff (e : Presentation c L R) (g : CentralFlags e E f energy m)
    (hanti : Antitone f.active) (Sq : Submodule ℂ (Param S h d R → ℂ)) (j : Fin R)
    (q : Param S h d R → ℂ) :
    q ∈ matchSpace E Sq j ↔ q ∈ Sq ∧ matchMap E j q = 0 := by
  rw [matchMap_eq_zero_iff]
  exact ⟨fun hq => ⟨hq.1, hq.2 j le_rfl⟩,
    fun hq => ⟨hq.1, fun i hi => matchesRows_of_le E e g hanti hi hq.2⟩⟩

/-- Every jet of order `j + 1` in the logarithms is the Taylor jet of a row of `D`. -/
theorem exists_row_taylor (j : Fin R) (z : Fin h → ℂ) (s : Ambient.Space ℂ (Fin h) (j.val + 1)) :
    ∃ D : Request h (R - 1) → ℂ, Ambient.taylor (j.val + 1) z (polynomial D) = s := by
  classical
  let T : (Request h (R - 1) → ℂ) →ₗ[ℂ] Ambient.Space ℂ (Fin h) (j.val + 1) :=
    (Ambient.taylor (j.val + 1) z).toLinearMap ∘ₗ
      { toFun := polynomial, map_add' := polynomial_add, map_smul' := polynomial_smul }
  have htop : LinearMap.range T = ⊤ := by
    rw [eq_top_iff, ← taylor_span_top (j.val + 1) R (by omega) z, Submodule.span_le]
    rintro _ ⟨⟨μ, hμ⟩, rfl⟩
    have hb : ∑ i, (μ : Fin h → ℕ) i ≤ R - 1 := by
      rw [← Finsupp.degree_eq_sum]
      omega
    refine ⟨Pi.single ⟨μ, hb⟩ 1, ?_⟩
    change Ambient.taylor (j.val + 1) z (polynomial (Pi.single ⟨μ, hb⟩ 1)) = _
    congr 1
    rw [polynomial, Finset.sum_eq_single ⟨μ, hb⟩ (fun ν _ hν => by
      rw [Pi.single_eq_of_ne hν, monomial_zero]) (fun h => absurd (Finset.mem_univ _) h),
      Pi.single_eq_same]
    exact congrArg (fun m => monomial m (1 : ℂ)) (Finsupp.equivFunOnFinite_symm_coe μ)
  obtain ⟨D, hD⟩ := (LinearMap.range_eq_top.1 htop) s
  exact ⟨D, hD⟩

/-- **The dimension of the cumulative matching space.** If the row space contains all the `D`
columns, the matching at order `j` has full rank: one jet of order `j + 1` for each request. -/
theorem finrank_matchSpace (e : Presentation c L R) (g : CentralFlags e E f energy m)
    (hanti : Antitone f.active) (Sq : Submodule ℂ (Param S h d R → ℂ)) (j : Fin R)
    (hD : ∀ D : Coeff h d R → ℂ, Param.mk 0 D 0 0 0 0 0 ∈ Sq) :
    finrank ℂ (matchSpace E Sq j) +
      Fintype.card (Request h d) * finrank ℂ (Ambient.Space ℂ (Fin h) (j.val + 1)) =
      finrank ℂ Sq := by
  classical
  have hM : matchSpace E Sq j = Sq ⊓ LinearMap.ker (matchMap E j) := by
    ext q
    rw [mem_matchSpace_iff E e g hanti Sq j q]
    rfl
  have htop : Sq.map (matchMap E j) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    choose D hD' using fun μ => exists_row_taylor j E.endpoint ((E.inputChange j).symm (y μ))
    refine ⟨Param.mk 0 (fun p => D p.1 p.2) 0 0 0 0 0, hD _, ?_⟩
    funext μ
    have hP : polynomial (0 : Request h d → ℂ) = 0 := by simp [polynomial]
    change E.inputChange j (Ambient.taylor (j.val + 1) E.endpoint
      (Extension.row (fun p => D p.1 p.2) μ)) -
        ((b.relative j).rows (polynomial 0)).coeff _ = y μ
    rw [hP, map_zero]
    change E.inputChange j (Ambient.taylor (j.val + 1) E.endpoint (polynomial (D μ))) - _ = _
    rw [hD' μ, AlgEquiv.apply_symm_apply]
    simp
  have := Ambient.finite (σ := Fin h) (d := j.val + 1)
  have hl := RankTests.rank_loss Sq (matchMap E j)
  rw [← hM, htop, finrank_top, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at hl
  omega

end Match

end
end SectionConjecture.LogBound.JointPlan.Centres
