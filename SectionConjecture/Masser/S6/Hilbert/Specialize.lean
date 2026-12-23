import SectionConjecture.Masser.S6.Hilbert.Trunc
import SectionConjecture.Masser.S6.Hilbert.Noether
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Dynamics.Newton

/-!
# Specialization at a point and its infinitesimal neighbourhood

Let `y ∈ k^{r+1}` with `y₀ ≠ 0`. The map `φ : k[Y₀, …, Y_r] → k[t₁, …, t_r]/J^M` sends `Y₀` to
`y₀` and `Y_j` to `y_j + t_j`; composed with the constant term it is evaluation at `y`.

* If `F` is monic and `U F + V F' = s` with `s(y) ≠ 0`, the specialization `F_y` has
  `deg F` distinct simple roots `c_i` in the algebraically closed field `k`, and by Newton's
  method they lift to roots `ρ_i` of `φ(F)` with constant terms `c_i`.
* A form `n` of degree `< M` with `φ(n) = 0` is zero: `n(y₀, y + t)` has degree `< M` and lies
  in `J^M`, so it vanishes, and `n` vanishes on the open set `z₀ ≠ 0` by homogeneity.
-/

open MvPolynomial Finset

open scoped Polynomial

namespace SectionConjecture.Masser.Hilbert

noncomputable section

variable {k : Type*} [Field k] {r : ℕ}

lemma totalDegree_aeval_le {ι τ : Type*} {g : ι → MvPolynomial τ k}
    (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial ι k) :
    (aeval g p).totalDegree ≤ p.totalDegree := by
  rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine totalDegree_finsetSum_le fun α hα => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hα)
  refine Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans ?_
  calc α i * (g i).totalDegree ≤ α i * 1 := Nat.mul_le_mul_left _ (hg i)
    _ = α i := mul_one _

variable (y : Fin (r + 1) → k)

/-- The affine chart through `y`: `Y₀ ↦ y₀`, `Y_j ↦ y_j + t_j`. -/
def chartMap : MvPolynomial (Fin (r + 1)) k →ₐ[k] MvPolynomial (Fin r) k :=
  aeval (Fin.cons (C (y 0)) fun j => C (y j.succ) + X j)

lemma totalDegree_chartMap_le (p : MvPolynomial (Fin (r + 1)) k) :
    (chartMap y p).totalDegree ≤ p.totalDegree := by
  refine totalDegree_aeval_le (fun i => ?_) p
  induction i using Fin.cases with
  | zero => simp [totalDegree_C]
  | succ j =>
    simp only [Fin.cons_succ]
    refine (totalDegree_add _ _).trans (max_le (by simp [totalDegree_C]) ?_)
    by_cases h : (1 : k) = 0
    · simp [totalDegree_X]
    · rw [totalDegree_X]

lemma eval_chartMap (t : Fin r → k) (p : MvPolynomial (Fin (r + 1)) k) :
    eval t (chartMap y p) = eval (Fin.cons (y 0) fun j => y j.succ + t j) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [chartMap]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, eval_X]
    congr 1
    induction i using Fin.cases with
    | zero => simp [chartMap]
    | succ j => simp [chartMap]

/-- A form vanishing on the affine chart through `y` (with `y₀ ≠ 0`) is zero. -/
lemma eq_zero_of_chartMap [Infinite k] (hy : y 0 ≠ 0) {n : MvPolynomial (Fin (r + 1)) k}
    {D : ℕ} (hn : n.IsHomogeneous D) (h : chartMap y n = 0) : n = 0 := by
  have hz : ∀ z : Fin (r + 1) → k, z 0 ≠ 0 → eval z n = 0 := by
    intro z hz0
    set c := y 0 / z 0
    have hc : c ≠ 0 := div_ne_zero hy hz0
    have := eval_chartMap y (fun j => c * z j.succ - y j.succ) n
    rw [h, map_zero] at this
    have hpt : (Fin.cons (y 0) fun j => y j.succ + (c * z j.succ - y j.succ) :
        Fin (r + 1) → k) = c • z := by
      funext i
      induction i using Fin.cases with
      | zero => simp [c, hz0]
      | succ j => simp
    rw [hpt, eval_smul_of_isHomogeneous hn] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ hc)
  have h0 : X 0 * n = 0 := MvPolynomial.funext fun z => by
    rw [map_mul, eval_X, map_zero]
    by_cases hz0 : z 0 = 0
    · rw [hz0, zero_mul]
    · rw [hz z hz0, mul_zero]
  exact (mul_eq_zero.mp h0).resolve_left (X_ne_zero _)

variable (M : ℕ)

/-- The specialization `Y₀ ↦ y₀`, `Y_j ↦ y_j + t_j` into `k[t]/J^M`. -/
def specMap : MvPolynomial (Fin (r + 1)) k →ₐ[k] Trunc k r M :=
  (Ideal.Quotient.mkₐ k _).comp (chartMap y)

lemma truncEps_specMap (hM : M ≠ 0) (b : MvPolynomial (Fin (r + 1)) k) :
    truncEps hM (specMap y M b) = eval y b := by
  change ((truncEps hM).comp (specMap y M)) b = aeval y b
  congr 1
  refine MvPolynomial.algHom_ext fun i => ?_
  induction i using Fin.cases with
  | zero =>
    simp [specMap, chartMap, truncEps_mk]
  | succ j =>
    simp [specMap, chartMap, truncEps_mk, coeff_zero_X]

lemma eq_zero_of_specMap [Infinite k] (hy : y 0 ≠ 0) {n : MvPolynomial (Fin (r + 1)) k}
    {D : ℕ} (hn : n.IsHomogeneous D) (hD : D < M) (h : specMap y M n = 0) : n = 0 := by
  refine eq_zero_of_chartMap y hy hn ?_
  refine eq_zero_of_mem_pow (Ideal.Quotient.eq_zero_iff_mem.mp h) ?_
  calc (chartMap y n).totalDegree ≤ n.totalDegree := totalDegree_chartMap_le y n
    _ ≤ D := hn.totalDegree_le
    _ < M := hD

variable [IsAlgClosed k]

/-- The roots of the specialization of a polynomial with a Bezout relation. -/
lemma exists_roots {F : (MvPolynomial (Fin (r + 1)) k)[X]} (hF : F.Monic) {s : MvPolynomial _ k}
    {U V : (MvPolynomial (Fin (r + 1)) k)[X]}
    (hUV : U * F + V * Polynomial.derivative F = Polynomial.C s) (hs : eval y s ≠ 0) :
    ∃ c : Fin F.natDegree → k, Function.Injective c ∧
      ∀ i, (F.map (eval y)).eval (c i) = 0 ∧
        (Polynomial.derivative (F.map (eval y))).eval (c i) ≠ 0 := by
  classical
  set Fy := F.map (eval y)
  have hFy : Fy.Monic := hF.map _
  have hdeg : Fy.natDegree = F.natDegree := hF.natDegree_map _
  have hUVy : U.map (eval y) * Fy + V.map (eval y) * Polynomial.derivative Fy =
      Polynomial.C (eval y s) := by
    rw [Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, hUV, Polynomial.map_C]
  have hsep : Fy.Separable := by
    refine ⟨Polynomial.C (eval y s)⁻¹ * U.map (eval y),
      Polynomial.C (eval y s)⁻¹ * V.map (eval y), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, hUVy, ← Polynomial.C_mul, inv_mul_cancel₀ hs,
      Polynomial.C_1]
  have hnd := Polynomial.nodup_roots hsep
  have hcard : #Fy.roots.toFinset = F.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hdeg]
  let eqv := (Fy.roots.toFinset.equivFin).trans (finCongr hcard)
  refine ⟨fun i => (eqv.symm i).1, fun i j h => eqv.symm.injective (Subtype.ext h), fun i => ?_⟩
  have hmem := (eqv.symm i).2
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hFy.ne_zero, Polynomial.IsRoot] at hmem
  refine ⟨hmem, fun h0 => hs ?_⟩
  have := congrArg (Polynomial.eval (eqv.symm i).1) hUVy
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hmem, h0, mul_zero,
    mul_zero, add_zero, Polynomial.eval_C] at this
  exact this.symm

/-- Newton's method: a simple root of `F_y` lifts to a root of `φ(F)` in `k[t]/J^M`. -/
lemma exists_lift (hM : M ≠ 0) {F : (MvPolynomial (Fin (r + 1)) k)[X]} {c : k}
    (h0 : (F.map (eval y)).eval c = 0)
    (h1 : (Polynomial.derivative (F.map (eval y))).eval c ≠ 0) :
    ∃ ρ : Trunc k r M, F.eval₂ (specMap y M).toRingHom ρ = 0 ∧ truncEps hM ρ = c := by
  set φ := (specMap y M).toRingHom
  set P := F.map φ
  set x : Trunc k r M := algebraMap k _ c
  have hε : ∀ q : (MvPolynomial (Fin (r + 1)) k)[X],
      truncEps hM ((q.map φ).eval x) = (q.map (eval y)).eval c := by
    intro q
    rw [Polynomial.eval_map, Polynomial.eval_map, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext fun b => truncEps_specMap y M hM b
    · simp [x]
  have hn : IsNilpotent (Polynomial.aeval x P) := by
    rw [Polynomial.coe_aeval_eq_eval]
    exact isNilpotent_of_truncEps hM (by rw [hε, h0])
  have hu : IsUnit (Polynomial.aeval x (Polynomial.derivative P)) := by
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map]
    refine isUnit_of_truncEps hM ?_
    rw [hε, ← Polynomial.derivative_map]
    exact h1
  obtain ⟨ρ, ⟨hρn, hρ⟩, -⟩ := Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero hn hu
  refine ⟨ρ, ?_, ?_⟩
  · rw [Polynomial.coe_aeval_eq_eval, Polynomial.eval_map] at hρ
    exact hρ
  · have := truncEps_of_isNilpotent hM hρn
    rw [map_sub, sub_eq_zero] at this
    rw [← this]
    simp [x]

end

end SectionConjecture.Masser.Hilbert
