import SectionConjecture.LogBound.MarkedCharts.Fourier
import SectionConjecture.LogBound.MarkedCharts.Restrict
import SectionConjecture.LogBound.MarkedCharts.UnitCentre
import SectionConjecture.LogBound.MarkedCharts.Uniform

/-!
# The mixed coefficients of a marked chart

The bounds (20.1) (`trmark.tex` l.222–256) in all the variables
`(u, σ, z^{1/e})` at once. Take one room lift of the centre: it gives one
mixed marking, and by restriction the markings on all the lines
`u = q + (1, ξ) t` through the centre, with the same cusp determination
(`Restrict`). On every line the uniform height principle (`Uniform`) bounds
the coefficients of `t^k z^{l/e}`, with constants that do not depend on the
direction. For directions `ξ` made of roots of unity the costs at the centre
of the line chart are those at `q` (`UnitCentre`). The coefficient of
`t^k z^{l/e}` is a polynomial in `ξ` whose coefficients are the mixed
coefficients of total order `k` in `u`, and Fourier extraction on a grid of
roots of unity of order prime to the residue characteristic (`Fourier`)
recovers each of them with no loss.

The slope is common to all marked charts over `S`, and the offset depends
on the chart and the element of the torsor algebra, but not on the room
lift, so one bound serves the whole orbit of markings.
-/

namespace SectionConjecture.LogBound.MarkedCharts

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Arith VolumeComparison

/-! ### Coefficients of a restriction as polynomials in the direction -/

section LinePoly

variable {g : ℕ} {K : Type} [Field K]

/-- The power of `z` in the restriction to a line. -/
theorem mapDomain_isSome_false (m : Option (Fin (g + 1)) →₀ ℕ) :
    Finsupp.mapDomain Option.isSome m false = m none := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_option]
  simp

/-- The power of `t` in the restriction to a line is the total order in `u`. -/
theorem mapDomain_isSome_true (m : Option (Fin (g + 1)) →₀ ℕ) :
    Finsupp.mapDomain Option.isSome m true = ∑ i, m (some i) := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_option]
  simp

/-- The exponents of the directions `ξ` in the monomial `u^m` restricted to a
line: the exponents of `u_1, …, u_g`. -/
def lineTail (m : Option (Fin (g + 1)) →₀ ℕ) : Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => m (some j.succ)

@[simp] theorem lineTail_apply (m : Option (Fin (g + 1)) →₀ ℕ) (j : Fin g) :
    lineTail m j = m (some j.succ) := rfl

/-- On a fibre of the restriction, a monomial is determined by its exponents in
the directions. -/
theorem eq_of_lineTail_eq {m m' : Option (Fin (g + 1)) →₀ ℕ}
    (h : Finsupp.mapDomain Option.isSome m = Finsupp.mapDomain Option.isSome m')
    (ht : lineTail m = lineTail m') : m = m' := by
  have h0 : m none = m' none := by
    rw [← mapDomain_isSome_false, ← mapDomain_isSome_false, h]
  have hs (j : Fin g) : m (some j.succ) = m' (some j.succ) := by
    simpa using DFunLike.congr_fun ht j
  have hsum : ∑ i, m (some i) = ∑ i, m' (some i) := by
    rw [← mapDomain_isSome_true, ← mapDomain_isSome_true, h]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ,
    Finset.sum_congr rfl fun j _ => hs j] at hsum
  have h1 : m (some 0) = m' (some 0) := by omega
  ext s
  rcases s with _ | i
  · exact h0
  · cases i using Fin.cases with
    | zero => exact h1
    | succ j => exact hs j

theorem prod_lineWeight (ξ : Fin g → K) (m : Option (Fin (g + 1)) →₀ ℕ) :
    (m.prod fun s e => lineWeight ξ s ^ e) = (lineTail m).prod fun j e => ξ j ^ e := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option, Fin.prod_univ_succ]
  simp [lineWeight]

/-- The fibre of the restriction over `t^k z^l`. -/
abbrev lineFibre (n : Bool →₀ ℕ) : Finset (Option (Fin (g + 1)) →₀ ℕ) :=
  (Filter.TendstoCofinite.finite_preimage_singleton (Finsupp.mapDomain Option.isSome) n).toFinset

theorem mem_lineFibre {n : Bool →₀ ℕ} {m : Option (Fin (g + 1)) →₀ ℕ} :
    m ∈ lineFibre n ↔ Finsupp.mapDomain Option.isSome m = n := by
  simp [lineFibre]

/-- The coefficient of `t^k z^l` of the restriction of `f` to the line in the
direction `(1, ξ)`, as a polynomial in `ξ`. -/
def linePoly (f : MvPowerSeries (Option (Fin (g + 1))) K) (n : Bool →₀ ℕ) :
    MvPolynomial (Fin g) K :=
  (lineFibre n).sum fun m => MvPolynomial.monomial (lineTail m) (MvPowerSeries.coeff m f)

theorem eval_linePoly (f : MvPowerSeries (Option (Fin (g + 1))) K) (n : Bool →₀ ℕ)
    (ξ : Fin g → K) :
    MvPolynomial.eval ξ (linePoly f n) = MvPowerSeries.coeff n (rest ξ f) := by
  rw [coeff_rest, linePoly, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval_monomial, prod_lineWeight, mul_comm]

/-- The coefficients of the polynomial are the coefficients of `f`. -/
theorem coeff_linePoly (f : MvPowerSeries (Option (Fin (g + 1))) K) {n : Bool →₀ ℕ}
    {m : Option (Fin (g + 1)) →₀ ℕ} (hm : Finsupp.mapDomain Option.isSome m = n) :
    (linePoly f n).coeff (lineTail m) = MvPowerSeries.coeff m f := by
  classical
  simp only [linePoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro m' hm' hne
    exact ite_eq_right_iff.mpr fun ht =>
      absurd (eq_of_lineTail_eq ((mem_lineFibre.1 hm').trans hm.symm) ht) hne
  · exact fun h => absurd (mem_lineFibre.2 hm) h

/-- The polynomial has degree at most `k` in each direction. -/
theorem linePoly_le (f : MvPowerSeries (Option (Fin (g + 1))) K) (n : Bool →₀ ℕ)
    {a : Fin g →₀ ℕ} (ha : a ∈ (linePoly f n).support) (j : Fin g) : a j ≤ n true := by
  classical
  obtain ⟨m, hm, ham⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum ha)
  have hma : a = lineTail m := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset ham)
  rw [hma, lineTail_apply, ← mem_lineFibre.1 hm, mapDomain_isSome_true]
  exact Finset.single_le_sum (f := fun i => m (some i)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ _)

end LinePoly

/-! ### The bound -/

namespace MarkedChart

variable {S : Bottom}

/-- The slope of the mixed bound at a place: a constant times the heights of
finitely many functions at the centre, the distances to the punctures and
the size of the level. -/
def mixedRate (M : MarkedChart S) (N : ℝ) (T : Finset S.A) (v : Emb qbar) : ℝ :=
  N * (start T M.q v + chord S.C S.c M.q v + fee v ((Nat.card M.G : qbar)⁻¹))

theorem mixedRate_nonneg (M : MarkedChart S) {N : ℝ} (hN : 0 ≤ N) (T : Finset S.A)
    (v : Emb qbar) : 0 ≤ M.mixedRate N T v :=
  mul_nonneg hN (add_nonneg (add_nonneg start_nn chord_nn) (toll ..))

end MarkedChart

namespace Coords

variable {S : Bottom} (U : Coords S)

/-- The exponent in (20.1): the total order in `u` plus the power of the
original line increment `z`. -/
def mixedWeight (e : ℕ+) (j : U.Var → ℤ) : ℝ :=
  ∑ i, (j (some i) : ℝ) + (j none : ℝ) / e.val


/-- **The mixed bound (20.1).** The slope constants `N, T` depend only on the
bottom data and the coordinates. The offset constants `B, V` depend in
addition on the marked chart and the element `y` of the torsor algebra, but
not on the room lift (so the same bound holds for all markings obtained
from room lifts) nor on the place. -/
theorem mixed_bound [DecidableEq S.A] :
    ∃ (N : ℝ) (T : Finset S.A), 0 ≤ N ∧ ∀ (M : MarkedChart S) (y : M.F.A),
      ∃ (B : ℝ) (V : Finset S.A), 0 ≤ B ∧ ∀ (L : M.RoomLift U) (v : Emb qbar)
        (j : U.Var → ℤ),
        v.abv ((L.marking y).coeff j) ≤ Real.exp (B * (start V M.q v + chord S.C S.c M.q v +
          M.mixedRate N T v / M.e.val) + M.mixedRate N T v * U.mixedWeight M.e j) := by
  classical
  obtain ⟨N₀, T₀, hN₀⟩ := voiceHeight_uniform (some U.sheet) (U.ι S.c) Nat.prime_two
    (Torsor.pull U.ι S.C S.F₀)
  have hK₀ := U.one_le_startFactor T₀
  refine ⟨N₀ * U.startFactor T₀, U.coefficients T₀, by positivity, fun M y => ?_⟩
  obtain ⟨B₀, V₀, hB₀⟩ := hN₀ (Torsor.pull U.ι S.C M.F) (Reduces.pull U.ι S.C M.reduces) M.e
    (Pitch.pull S.C U.ι_injective M.pitch) (Torsor.pullInc U.ι S.C M.F y)
  have hKV := U.one_le_startFactor V₀
  refine ⟨B₀ * U.startFactor V₀, U.coefficients V₀, by positivity, fun L v j => ?_⟩
  set a := M.mixedRate (N₀ * U.startFactor T₀) (U.coefficients T₀) v with ha_def
  have ha0 : 0 ≤ a := M.mixedRate_nonneg (by positivity) _ v
  obtain ⟨f, n, -, hm, hl⟩ := L.sweep y
  rw [hm j]
  by_cases hj : 0 ≤ j + Pi.single none (n : ℤ)
  swap
  · rw [coeff_sew_of_not_nonneg _ hj, map_zero]
    exact (Real.exp_pos _).le
  obtain ⟨m₀, hm₀⟩ := (Sew.mem_range_extend _).mpr hj
  rw [← hm₀, coeff_sew, ← coeff_linePoly f (rfl : Finsupp.mapDomain Option.isSome m₀ = _)]
  set nb := Finsupp.mapDomain Option.isSome m₀ with hnb
  obtain ⟨mm, hmm, -, hall⟩ := coefficient_bound (ι := Fin U.g) v (nb true)
  obtain ⟨x, hx1, -, hx⟩ := hall (linePoly f nb) fun b hb i => linePoly_le f nb hb i
  refine (hx _).trans ?_
  have hmm0 : mm ≠ 0 := by omega
  have hxv (i : Fin U.g) : v.abv (x i) ≤ 1 := by
    have h1 : v.abv (x i) ^ mm = 1 := by rw [← map_pow, hx1 i, map_one]
    exact ((pow_left_inj₀ (v.abv.nonneg _) zero_le_one hmm0).mp (h1.trans (one_pow mm).symm)).le
  have hline : MvPolynomial.eval x (linePoly f nb) =
      (L.lineVoice x (Torsor.pullInc U.ι S.C M.F y)).coeff
        (Sew.extend Bool nb - pair 0 (n : ℤ)) := by
    rw [eval_linePoly, L.lineVoice_pullInc, hl, sub_add_cancel, coeff_sew]
  rw [hline]
  have hrate : (N₀ : ℝ) * rate (some U.sheet) (S.C.map U.ι) (U.ι S.c) T₀ (U.centre M.q x)
      M.G v ≤ a := by
    rw [ha_def, MarkedChart.mixedRate, mul_assoc]
    exact mul_le_mul_of_nonneg_left (U.rate_centre_le T₀ M.q M.G v hxv) (Nat.cast_nonneg _)
  refine (hB₀ (U.centre M.q x) (U.clear_centre M.clear x) (L.isVoice_lineVoice x) v a hrate
    _).trans (Real.exp_le_exp.mpr ?_)
  -- the weights agree
  have hw : PuiseuxBounds.weight M.e (Sew.extend Bool nb - pair 0 (n : ℤ)) =
      U.mixedWeight M.e j := by
    have hjs (i : Fin (U.g + 1)) : j (some i) = m₀ (some i) := by
      have := congrFun hm₀ (some i)
      simpa [Sew.extend] using this.symm
    have hjn : j none = m₀ none - n := by
      have := congrFun hm₀ none
      simp [Sew.extend] at this
      omega
    simp only [PuiseuxBounds.weight, mixedWeight, Pi.sub_apply, pair, ite_true, Bool.false_eq_true, ite_false,
      Sew.extend, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hjs, hjn, hnb, mapDomain_isSome_true,
      mapDomain_isSome_false, sub_zero]
    push_cast
    ring
  rw [hw]
  have hst := U.start_centre_le V₀ M.q v hxv
  have hch : chord (S.C.map U.ι) (U.ι S.c) (U.centre M.q x) v = chord S.C S.c M.q v :=
    U.chord_centre M.q x v
  rw [hch]
  have hc0 : 0 ≤ chord S.C S.c M.q v := chord_nn
  have hs0 : 0 ≤ start (U.coefficients V₀) M.q v := start_nn
  have he0 : 0 ≤ a / (M.e.val : ℝ) := div_nonneg ha0 (Nat.cast_nonneg _)
  have key : start V₀ (U.centre M.q x) v + chord S.C S.c M.q v + a / (M.e.val : ℝ) ≤
      U.startFactor V₀ * (start (U.coefficients V₀) M.q v + chord S.C S.c M.q v +
        a / (M.e.val : ℝ)) := by
    nlinarith
  have hB0 : (0 : ℝ) ≤ B₀ := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left key hB0
  nlinarith

end Coords

end

end SectionConjecture.LogBound.MarkedCharts
