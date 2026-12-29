import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Operator
import SectionConjecture.LogBound.MovingGates.Route
import SectionConjecture.LogBound.TraceCharts.LineJets

/-!
# Operator bounds of complex steps and moving gates

Trmark 468–482, for `hb` of `SignedSamples.fibre_of_gates`. At complex markings the moving gate
(`MovingGates.gate`) is the doubled operator of the products `A₊`, `A₋` of steps and label
permutations. A step (`Jet.step` with `normalize = true`) multiplies the jet by the column frame
at the first endpoint, translates, multiplies by the row frame at the second endpoint and
translates back (`Lift.gate`).

The operator norms are bounded through Schur's test (`op_of_sums`): the row sums and the column
sums of the absolute entries. The frames act by sums of permutations, so their jet matrices are
bounded by the sum of the Taylor coefficients of the cut entries over the frame indices and the
group, with no factor for the number of labels (`op_jetMat_col`, `op_jetMat_row`). The
translations cost `(d + m) 2 ^ m` (`op_translateMat`). This bounds a step (`op_step`), the
products `A₊`, `A₋` (`op_forward`, `op_backward`) and the gate with its inverse (`op_gate`,
`op_gate_inv`). The line-jet bound (`LineSheet.norm_coeff_cut_le`) bounds the coefficients.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel.ThermalPrice
open PeriodBounds MarkedSystems HodgeBounds PowerSeries
open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

/-! ## Schur's test -/

section Schur

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- **Schur's test.** If every row and every column of `M` has absolute sum at most `b`, then
`b` bounds the operator norm of `M`. -/
theorem op_of_sums {M : Matrix X Y ℂ} {b : ℝ} (hb : 0 ≤ b)
    (hr : ∀ i, ∑ j, ‖M i j‖ ≤ b) (hc : ∀ j, ∑ i, ‖M i j‖ ≤ b) : Op M b := by
  refine Op.of_sq hb fun u => ?_
  have hi (i : X) : ‖(M *ᵥ u) i‖ ^ 2 ≤ b * ∑ j, ‖M i j‖ * ‖u j‖ ^ 2 := by
    have h1 : ‖(M *ᵥ u) i‖ ≤ ∑ j, ‖M i j‖ * ‖u j‖ := by
      simp only [Matrix.mulVec, dotProduct]
      exact (norm_sum_le _ _).trans_eq (by simp)
    calc ‖(M *ᵥ u) i‖ ^ 2 ≤ (∑ j, ‖M i j‖ * ‖u j‖) ^ 2 := by gcongr
      _ ≤ (∑ j, ‖M i j‖) * ∑ j, ‖M i j‖ * ‖u j‖ ^ 2 :=
          Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => norm_nonneg _)
            (fun j _ => by positivity) (fun j _ => le_of_eq (by ring))
      _ ≤ b * ∑ j, ‖M i j‖ * ‖u j‖ ^ 2 := by gcongr; exact hr i
  rw [eu_sq, eu_sq]
  calc ∑ i, ‖(M *ᵥ u) i‖ ^ 2 ≤ ∑ i, b * ∑ j, ‖M i j‖ * ‖u j‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hi i
    _ = b * ∑ j, (∑ i, ‖M i j‖) * ‖u j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        exact congrArg _ (Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm)
    _ ≤ b * ∑ j, b * ‖u j‖ ^ 2 := by gcongr with j; exact hc j
    _ = b ^ 2 * ∑ j, ‖u j‖ ^ 2 := by rw [← Finset.mul_sum]; ring

theorem op_add [DecidableEq Y] {M N : Matrix X Y ℂ} {a b : ℝ} (hM : Op M a) (hN : Op N b) :
    Op (M + N) (a + b) := by
  rw [op_iff] at *
  exact (norm_add_le _ _).trans (add_le_add hM hN)

theorem op_sub [DecidableEq Y] {M N : Matrix X Y ℂ} {a b : ℝ} (hM : Op M a) (hN : Op N b) :
    Op (M - N) (a + b) := by
  rw [op_iff] at *
  exact (norm_sub_le _ _).trans (add_le_add hM hN)

/-- A permutation matrix has operator norm at most one. -/
theorem op_perm [DecidableEq X] (e : Equiv.Perm X) : Op (e.toPEquiv.toMatrix : Matrix X X ℂ) 1 := by
  rw [PEquiv.toMatrix_toPEquiv_eq]
  exact Op.one.reindex e (Equiv.refl X)

/-- A product of matrices with operator norm at most `s` has operator norm at most
`s ^ length`. -/
theorem op_list_prod [DecidableEq X] {s : ℝ} (hs : 0 ≤ s) :
    ∀ l : List (Matrix X X ℂ), (∀ M ∈ l, Op M s) → Op l.prod (s ^ l.length)
  | [], _ => by simpa using Op.one
  | M :: l, h => by
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact (h M (by simp)).mul (op_list_prod hs l fun N hN => h N (by simp [hN]))

end Schur

/-! ## Jets and translations -/

section Jets

theorem sum_ite_sub_le {n : ℕ} (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (a : ℕ) (ha : a < n) :
    ∑ b : Fin n, (if (b : ℕ) ≤ a then f (a - b) else 0) ≤ ∑ k ∈ Finset.range n, f k := by
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn (fun b : Fin n => a - (b : ℕ))
      (Finset.univ.filter fun b : Fin n => (b : ℕ) ≤ a) := by
    intro b hb b' hb' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb hb'
    exact Fin.ext (by simp only at h; omega)
  rw [← Finset.sum_image (f := f) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => hf k)
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  obtain ⟨b, hb, rfl⟩ := hk
  simp only [Finset.mem_range]
  omega

theorem sum_ite_sub_le' {n : ℕ} (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (b : ℕ) :
    ∑ a : Fin n, (if b ≤ (a : ℕ) then f (a - b) else 0) ≤ ∑ k ∈ Finset.range n, f k := by
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn (fun a : Fin n => (a : ℕ) - b)
      (Finset.univ.filter fun a : Fin n => b ≤ (a : ℕ)) := by
    intro a ha a' ha' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ha'
    exact Fin.ext (by simp only at h; omega)
  rw [← Finset.sum_image (f := f) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => hf k)
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  obtain ⟨a, ha, rfl⟩ := hk
  simp only [Finset.mem_range]
  omega

variable {α β : Type} [Fintype α] [Fintype β]

/-- **The jet matrix.** If the first `n` Taylor coefficients of the entries of `A` have absolute
row and column sums at most `b`, then `b` bounds the operator norm of `jetMat n A`. -/
theorem op_jetMat (n : ℕ) (A : Matrix α β ℂ⟦X⟧) {b : ℝ} (hb : 0 ≤ b)
    (hr : ∀ i, ∑ j, ∑ k ∈ Finset.range n, ‖coeff k (A i j)‖ ≤ b)
    (hc : ∀ j, ∑ i, ∑ k ∈ Finset.range n, ‖coeff k (A i j)‖ ≤ b) : Op (jetMat n A) b := by
  have he (i : α × Fin n) (j : β × Fin n) : ‖jetMat n A i j‖ =
      if (j.2 : ℕ) ≤ i.2 then ‖coeff ((i.2 : ℕ) - j.2) (A i.1 j.1)‖ else 0 := by
    rw [jetMat_apply]
    split_ifs <;> simp
  refine op_of_sums hb (fun i => ?_) (fun j => ?_)
  · simp only [he, Fintype.sum_prod_type]
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hr i.1)
    exact sum_ite_sub_le (fun k => ‖coeff k (A i.1 j)‖) (fun _ => norm_nonneg _) i.2 i.2.2
  · simp only [he, Fintype.sum_prod_type]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hc j.1)
    exact sum_ite_sub_le' (fun k => ‖coeff k (A i j.1)‖) (fun _ => norm_nonneg _) j.2

/-- **The translation matrix** at a point of norm at most one. -/
theorem op_translateMat (m n : ℕ) {a : ℂ} (ha : ‖a‖ ≤ 1) :
    Op (translateMat m n a) ((m + n) * 2 ^ n) := by
  have he (i : Fin m) (j : Fin n) : ‖translateMat m n a i j‖ ≤ 2 ^ n := by
    rw [translateMat_apply, norm_mul, norm_pow, Complex.norm_natCast]
    calc ((j : ℕ).choose i : ℝ) * ‖a‖ ^ ((j : ℕ) - i) ≤ 2 ^ n * 1 := by
          gcongr
          · exact_mod_cast (Nat.choose_le_two_pow _ _).trans
              (Nat.pow_le_pow_right (by norm_num) j.2.le)
          · exact pow_le_one₀ (norm_nonneg _) ha
      _ = 2 ^ n := mul_one _
  refine op_of_sums (by positivity) (fun i => ?_) (fun j => ?_)
  · calc ∑ j, ‖translateMat m n a i j‖ ≤ ∑ _j : Fin n, (2 : ℝ) ^ n :=
          Finset.sum_le_sum fun j _ => he i j
      _ = n * 2 ^ n := by simp
      _ ≤ (m + n) * 2 ^ n := by gcongr; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  · calc ∑ i, ‖translateMat m n a i j‖ ≤ ∑ _i : Fin m, (2 : ℝ) ^ n :=
          Finset.sum_le_sum fun i _ => he i j
      _ = m * 2 ^ n := by simp
      _ ≤ (m + n) * 2 ^ n := by gcongr; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

/-- **The raw Cauchy step.** -/
theorem op_liftGate {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (d m : ℕ) {δ : ℂ} (hδ : ‖δ‖ ≤ 1) (A : Matrix V U ℂ⟦X⟧) (B : Matrix U V ℂ⟦X⟧) {a b : ℝ}
    (hA : Op (jetMat d A) a) (hB : Op (jetMat m B) b) :
    Op (Lift.gate d m δ A B) ((d + m) * 2 ^ m * (b * ((m + d) * 2 ^ d * a))) := by
  have h₁ : Op ((1 : Matrix U U ℂ) ⊗ₖ translateMat d m (-δ)) ((d + m) * 2 ^ m) :=
    (op_translateMat d m (by rwa [norm_neg])).one_kronecker
  have h₂ : Op ((1 : Matrix V V ℂ) ⊗ₖ translateMat m d δ) ((m + d) * 2 ^ d) :=
    (op_translateMat m d hδ).one_kronecker
  exact h₁.mul (hB.mul (h₂.mul hA))

end Jets

/-! ## Frames -/

section Frames

variable {G K U : Type} [Fintype G] [Fintype U] [DecidableEq U] (f : Jet.Parts G K)
  (ρ : G → Equiv.Perm U)

omit [Fintype U] in
theorem norm_coeff_col_le (ev : K → ℂ⟦X⟧) (i : f.I) (u v : U) (k : ℕ) :
    ‖coeff k (f.col ρ ev (i, u) v)‖ ≤
      ∑ g, if ρ g v = u then ‖coeff k (ev (f.F' i g))‖ else 0 := by
  simp only [Jet.Parts.col, Matrix.of_apply, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
  split_ifs <;> simp

omit [Fintype U] in
theorem norm_coeff_row_le (ev : K → ℂ⟦X⟧) (i : f.I) (u v : U) (k : ℕ) :
    ‖coeff k (f.row ρ ev u (i, v))‖ ≤
      ∑ g, if ρ g v = u then ‖coeff k (ev (f.F i g))‖ else 0 := by
  simp only [Jet.Parts.row, Matrix.of_apply, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => ?_)
  split_ifs <;> simp

/-- For each group element exactly one label is sent to a given label. -/
theorem sum_perm_ite (c : ℝ) (e : Equiv.Perm U) (u : U) :
    ∑ v, (if e v = u then c else 0) = c := by
  simp_rw [← e.eq_symm_apply]
  simp

theorem sum_perm_ite' (c : ℝ) (e : Equiv.Perm U) (v : U) :
    ∑ u, (if e v = u then c else 0) = c := by
  simp

/-- Summing a permutation pattern over the source labels. -/
theorem sum_sum_perm {G' : Type} [Fintype G'] (c : G' → ℕ → ℝ) (e : G' → Equiv.Perm U) (n : ℕ)
    (u : U) : ∑ v, ∑ k ∈ Finset.range n, ∑ g, (if e g v = u then c g k else 0) =
      ∑ g, ∑ k ∈ Finset.range n, c g k := by
  calc ∑ v, ∑ k ∈ Finset.range n, ∑ g, (if e g v = u then c g k else 0)
      = ∑ v, ∑ g, ∑ k ∈ Finset.range n, (if e g v = u then c g k else 0) :=
        Finset.sum_congr rfl fun v _ => Finset.sum_comm
    _ = ∑ g, ∑ v, ∑ k ∈ Finset.range n, (if e g v = u then c g k else 0) := Finset.sum_comm
    _ = ∑ g, ∑ k ∈ Finset.range n, ∑ v, (if e g v = u then c g k else 0) :=
        Finset.sum_congr rfl fun g _ => Finset.sum_comm
    _ = ∑ g, ∑ k ∈ Finset.range n, c g k :=
        Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun k _ => sum_perm_ite _ _ _

/-- Summing a permutation pattern over the target labels. -/
theorem sum_sum_perm' {G' : Type} [Fintype G'] (c : G' → ℕ → ℝ) (e : G' → Equiv.Perm U)
    (n : ℕ) (v : U) : ∑ u, ∑ k ∈ Finset.range n, ∑ g, (if e g v = u then c g k else 0) =
      ∑ g, ∑ k ∈ Finset.range n, c g k := by
  calc ∑ u, ∑ k ∈ Finset.range n, ∑ g, (if e g v = u then c g k else 0)
      = ∑ u, ∑ g, ∑ k ∈ Finset.range n, (if e g v = u then c g k else 0) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ g, ∑ u, ∑ k ∈ Finset.range n, (if e g v = u then c g k else 0) := Finset.sum_comm
    _ = ∑ g, ∑ k ∈ Finset.range n, ∑ u, (if e g v = u then c g k else 0) :=
        Finset.sum_congr rfl fun g _ => Finset.sum_comm
    _ = ∑ g, ∑ k ∈ Finset.range n, c g k :=
        Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun k _ => sum_perm_ite' _ _ _

/-- **The column frame acts by sums of permutations.** The operator norm of the jet matrix
of `f.col ρ ev` is at most the sum of the first `n` Taylor coefficients of the entries
`ev (f.F' i g)`, with no factor for the number of labels. -/
theorem op_jetMat_col (n : ℕ) (ev : K → ℂ⟦X⟧) {b : ℝ}
    (h : ∑ i, ∑ g, ∑ k ∈ Finset.range n, ‖coeff k (ev (f.F' i g))‖ ≤ b) :
    Op (jetMat n (f.col ρ ev)) b := by
  have hb : 0 ≤ b := (by positivity : (0 : ℝ) ≤ _).trans h
  refine op_jetMat n _ hb (fun iu => ?_) (fun v => ?_)
  · obtain ⟨i, u⟩ := iu
    calc ∑ v, ∑ k ∈ Finset.range n, ‖coeff k (f.col ρ ev (i, u) v)‖
        ≤ ∑ v, ∑ k ∈ Finset.range n, ∑ g,
            (if ρ g v = u then ‖coeff k (ev (f.F' i g))‖ else 0) :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun k _ =>
            norm_coeff_col_le f ρ ev i u v k
      _ = ∑ g, ∑ k ∈ Finset.range n, ‖coeff k (ev (f.F' i g))‖ :=
          sum_sum_perm (fun g k => ‖coeff k (ev (f.F' i g))‖) ρ n u
      _ ≤ ∑ i, ∑ g, ∑ k ∈ Finset.range n, ‖coeff k (ev (f.F' i g))‖ :=
          Finset.single_le_sum (f := fun i => ∑ g, ∑ k ∈ Finset.range n,
            ‖coeff k (ev (f.F' i g))‖) (fun _ _ => by positivity) (Finset.mem_univ i)
      _ ≤ b := h
  · rw [Fintype.sum_prod_type]
    calc ∑ i, ∑ u, ∑ k ∈ Finset.range n, ‖coeff k (f.col ρ ev (i, u) v)‖
        ≤ ∑ i, ∑ u, ∑ k ∈ Finset.range n, ∑ g,
            (if ρ g v = u then ‖coeff k (ev (f.F' i g))‖ else 0) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun u _ => Finset.sum_le_sum
            fun k _ => norm_coeff_col_le f ρ ev i u v k
      _ = ∑ i, ∑ g, ∑ k ∈ Finset.range n, ‖coeff k (ev (f.F' i g))‖ :=
          Finset.sum_congr rfl fun i _ =>
            sum_sum_perm' (fun g k => ‖coeff k (ev (f.F' i g))‖) ρ n v
      _ ≤ b := h

/-- **The row frame acts by sums of permutations.** -/
theorem op_jetMat_row (n : ℕ) (ev : K → ℂ⟦X⟧) {b : ℝ}
    (h : ∑ i, ∑ g, ∑ k ∈ Finset.range n, ‖coeff k (ev (f.F i g))‖ ≤ b) :
    Op (jetMat n (f.row ρ ev)) b := by
  have hb : 0 ≤ b := (by positivity : (0 : ℝ) ≤ _).trans h
  refine op_jetMat n _ hb (fun u => ?_) (fun iv => ?_)
  · rw [Fintype.sum_prod_type]
    calc ∑ i, ∑ v, ∑ k ∈ Finset.range n, ‖coeff k (f.row ρ ev u (i, v))‖
        ≤ ∑ i, ∑ v, ∑ k ∈ Finset.range n, ∑ g,
            (if ρ g v = u then ‖coeff k (ev (f.F i g))‖ else 0) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v _ => Finset.sum_le_sum
            fun k _ => norm_coeff_row_le f ρ ev i u v k
      _ = ∑ i, ∑ g, ∑ k ∈ Finset.range n, ‖coeff k (ev (f.F i g))‖ :=
          Finset.sum_congr rfl fun i _ =>
            sum_sum_perm (fun g k => ‖coeff k (ev (f.F i g))‖) ρ n u
      _ ≤ b := h
  · obtain ⟨i, v⟩ := iv
    calc ∑ u, ∑ k ∈ Finset.range n, ‖coeff k (f.row ρ ev u (i, v))‖
        ≤ ∑ u, ∑ k ∈ Finset.range n, ∑ g,
            (if ρ g v = u then ‖coeff k (ev (f.F i g))‖ else 0) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun k _ =>
            norm_coeff_row_le f ρ ev i u v k
      _ = ∑ g, ∑ k ∈ Finset.range n, ‖coeff k (ev (f.F i g))‖ :=
          sum_sum_perm' (fun g k => ‖coeff k (ev (f.F i g))‖) ρ n v
      _ ≤ ∑ i, ∑ g, ∑ k ∈ Finset.range n, ‖coeff k (ev (f.F i g))‖ :=
          Finset.single_le_sum (f := fun i => ∑ g, ∑ k ∈ Finset.range n,
            ‖coeff k (ev (f.F i g))‖) (fun _ _ => by positivity) (Finset.mem_univ i)
      _ ≤ b := h

end Frames

/-! ## Steps -/

section Step

variable {A G U : Type} [CommRing A] [Group G] [Fintype G] [Fintype U] [DecidableEq U]
  (D : PuncturedLineData A) (F : Torsor D.B G)

/-- **The operator norm of a normalized step.** With `δ = q(w) − p(w)`, bound the first `d`
Taylor coefficients of the column cuts at `p` by `a` and the first `m` of the row cuts at `q`
by `b`. -/
theorem op_step (fr : Jet.Kit D F) (σ : qbar →+* ℂ) (ρ : G → Equiv.Perm U) (p q : F →+* ℂ)
    (d m : ℕ) {a b : ℝ}
    (hp : ∑ i, ∑ g, ∑ k ∈ Finset.range d,
      ‖coeff k (Jet.cut D F σ p (q (Jet.coord D F) - p (Jet.coord D F)) (fr.F' i g))‖ ≤ a)
    (hq : ∑ i, ∑ g, ∑ k ∈ Finset.range m,
      ‖coeff k (Jet.cut D F σ q (q (Jet.coord D F) - p (Jet.coord D F)) (fr.F i g))‖ ≤ b) :
    Op (Jet.step D F fr σ ρ p q true d m) ((d + m) * 2 ^ m * (b * ((m + d) * 2 ^ d * a))) := by
  have h := op_liftGate d m (δ := 1) (by simp) _ _ (op_jetMat_col fr ρ d _ hp)
    (op_jetMat_row fr ρ m _ hq)
  simp only [Jet.step, ↓reduceIte]
  exact h

/-- The weight of the algebraic coefficients of a frame under `σ`: the sum of `‖σ c‖` over all
its entries. -/
def frameWeight (σ : qbar →+* ℂ) {I : Type} [Fintype I] (E : I → G → List (qbar × F)) : ℝ :=
  ∑ i, ∑ g, ((E i g).map fun c => ‖σ c.1‖).sum

omit [Fintype G] [Fintype U] [DecidableEq U] in
/-- **The first `n` coefficients of a cut**, from a line sheet over a disk of radius `r`. The
step `δ` may be longer than `r`: then it costs `max 1 (‖δ‖ / r) ^ n`, while the bound `M` and the
weight of the coefficients stay outside the power. -/
theorem sum_coeff_cut_le {x : F →+* ℂ} {s : ℂ → F →+* ℂ} (h : LineSheet D F x s)
    (σ : qbar →+* ℂ) (v : List (qbar × F)) {r M : ℝ} (hr : 0 < r) (hM0 : 0 ≤ M)
    (hd : ∀ c ∈ v, DifferentiableOn ℂ (fun t => s t c.2) (Metric.ball 0 r))
    (hM : ∀ c ∈ v, ∀ t ∈ Metric.ball (0 : ℂ) r, ‖s t c.2‖ ≤ M) (δ : ℂ) (n : ℕ) :
    ∑ k ∈ Finset.range n, ‖coeff k (Jet.cut D F σ x δ v)‖ ≤
      n * ((v.map fun c => ‖σ c.1‖).sum * M) * max 1 (‖δ‖ / r) ^ n := by
  have hW : 0 ≤ (v.map fun c => ‖σ c.1‖).sum :=
    List.sum_nonneg fun a ha => by
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
      exact norm_nonneg _
  have hq0 : 0 ≤ ‖δ‖ / r := by positivity
  have hH : 1 ≤ max 1 (‖δ‖ / r) := le_max_left _ _
  calc ∑ k ∈ Finset.range n, ‖coeff k (Jet.cut D F σ x δ v)‖
      ≤ ∑ _k ∈ Finset.range n, (v.map fun c => ‖σ c.1‖).sum * M * max 1 (‖δ‖ / r) ^ n := by
        refine Finset.sum_le_sum fun k hk => (h.norm_coeff_cut_le σ v hr hd hM δ k).trans ?_
        gcongr
        calc (‖δ‖ / r) ^ k ≤ max 1 (‖δ‖ / r) ^ k := by gcongr; exact le_max_right _ _
          _ ≤ max 1 (‖δ‖ / r) ^ n :=
              pow_le_pow_right₀ hH (Finset.mem_range.mp hk).le
    _ = n * ((v.map fun c => ‖σ c.1‖).sum * M) * max 1 (‖δ‖ / r) ^ n := by simp; ring

/-- **A normalized step between two line sheets** (trmark 437–483). Let the frame functions be
holomorphic on the sheets through `p` and `q` over disks of radii `rp` and `rq`, bounded there by
`Mp` and `Mq`. Then the step has operator norm at most
`(d + m) 2 ^ m · m W Mq Hq ^ m · (m + d) 2 ^ d · d W' Mp Hp ^ d`, where `W`, `W'` are the weights
of the row and column frames and `H = max 1 (‖q(w) − p(w)‖ / r)` at each end. No series has to
converge at the other endpoint. -/
theorem op_step_of_lineSheets (fr : Jet.Kit D F) (σ : qbar →+* ℂ) (ρ : G → Equiv.Perm U)
    {p q : F →+* ℂ} {sp sq : ℂ → F →+* ℂ} (hp : LineSheet D F p sp) (hq : LineSheet D F q sq)
    (d m : ℕ) {rp rq Mp Mq : ℝ} (hrp : 0 < rp) (hrq : 0 < rq) (hMp0 : 0 ≤ Mp) (hMq0 : 0 ≤ Mq)
    (hdp : ∀ i g, ∀ c ∈ fr.F' i g, DifferentiableOn ℂ (fun t => sp t c.2) (Metric.ball 0 rp))
    (hMp : ∀ i g, ∀ c ∈ fr.F' i g, ∀ t ∈ Metric.ball (0 : ℂ) rp, ‖sp t c.2‖ ≤ Mp)
    (hdq : ∀ i g, ∀ c ∈ fr.F i g, DifferentiableOn ℂ (fun t => sq t c.2) (Metric.ball 0 rq))
    (hMq : ∀ i g, ∀ c ∈ fr.F i g, ∀ t ∈ Metric.ball (0 : ℂ) rq, ‖sq t c.2‖ ≤ Mq) :
    Op (Jet.step D F fr σ ρ p q true d m)
      ((d + m) * 2 ^ m * (m * (frameWeight D F σ fr.F * Mq) *
          max 1 (‖q (Jet.coord D F) - p (Jet.coord D F)‖ / rq) ^ m *
        ((m + d) * 2 ^ d * (d * (frameWeight D F σ fr.F' * Mp) *
          max 1 (‖q (Jet.coord D F) - p (Jet.coord D F)‖ / rp) ^ d)))) := by
  refine op_step D F fr σ ρ p q d m ?_ ?_
  · calc _ ≤ ∑ i, ∑ g, (d : ℝ) * (((fr.F' i g).map fun c => ‖σ c.1‖).sum * Mp) *
            max 1 (‖q (Jet.coord D F) - p (Jet.coord D F)‖ / rp) ^ d :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun g _ =>
            sum_coeff_cut_le D F hp σ _ hrp hMp0 (hdp i g) (hMp i g) _ d
      _ = _ := by simp only [frameWeight, Finset.sum_mul, Finset.mul_sum]
  · calc _ ≤ ∑ i, ∑ g, (m : ℝ) * (((fr.F i g).map fun c => ‖σ c.1‖).sum * Mq) *
            max 1 (‖q (Jet.coord D F) - p (Jet.coord D F)‖ / rq) ^ m :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun g _ =>
            sum_coeff_cut_le D F hq σ _ hrq hMq0 (hdq i g) (hMq i g) _ m
      _ = _ := by simp only [frameWeight, Finset.sum_mul, Finset.mul_sum]

end Step

/-! ## Doubled operators -/

section Stack

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The inclusion of the block `b` of a doubled operator. -/
def blockIn (b : Bool) : Matrix (X × Bool × Y) (X × Y) ℂ :=
  Matrix.of fun p q => if p = (q.1, b, q.2) then 1 else 0

theorem op_blockIn_transpose (b : Bool) : Op (blockIn (X := X) (Y := Y) b)ᵀ 1 := by
  refine ⟨zero_le_one, fun u => ?_⟩
  have h : (blockIn b)ᵀ *ᵥ u = u ∘ fun q : X × Y => (q.1, b, q.2) := by
    ext q
    simp [blockIn, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [h, one_mul]
  refine eu_comp_le u fun q q' h => ?_
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 h.2.2

theorem op_blockIn (b : Bool) : Op (blockIn (X := X) (Y := Y) b) 1 := by
  simpa using (op_blockIn_transpose (X := X) (Y := Y) b).transpose

theorem stack_eq (P Q R T : Matrix (X × Y) (X × Y) ℂ) :
    CompositeHeights.stack P Q R T =
      blockIn false * P * (blockIn false)ᵀ + blockIn false * Q * (blockIn true)ᵀ +
        blockIn true * R * (blockIn false)ᵀ + blockIn true * T * (blockIn true)ᵀ := by
  ext ⟨x, b, y⟩ ⟨z, b', w⟩
  cases b <;> cases b' <;>
    simp [CompositeHeights.stack, blockIn, Matrix.mul_apply, Fintype.sum_prod_type, ite_and,
      Finset.sum_ite_eq]

/-- **A doubled operator** has operator norm at most the sum of those of its blocks. -/
theorem op_stack {P Q R T : Matrix (X × Y) (X × Y) ℂ} {a b c e : ℝ} (hP : Op P a)
    (hQ : Op Q b) (hR : Op R c) (hT : Op T e) :
    Op (CompositeHeights.stack P Q R T) (a + b + c + e) := by
  rw [stack_eq]
  have h (b₁ b₂ : Bool) {N : Matrix (X × Y) (X × Y) ℂ} {s : ℝ} (hN : Op N s) :
      Op (blockIn b₁ * N * (blockIn b₂)ᵀ) s := by
    simpa using ((op_blockIn b₁).mul hN).mul (op_blockIn_transpose b₂)
  exact op_add (op_add (op_add (h _ _ hP) (h _ _ hQ)) (h _ _ hR)) (h _ _ hT)

end Stack

/-! ## Moving gates at complex markings -/

section Moving

open MovingGates MarkedCharts

variable {S : Bottom} {M : MarkedChart S} {L : Type} [Fintype L] [DecidableEq L]
  (C : qbar →+* ℂ) (ρ : M.G → Equiv.Perm L) (D m : ℕ)

theorem op_shearMat (P : Equiv.Perm L) : Op (shearMat (R := ℂ) D P) 1 :=
  op_perm _

variable {n : ℕ} (shear : Fin (n + 1) → Equiv.Perm L) (γ : Fin (n + 1) → (M.F.A →+* ℂ))

/-- **`A₊` at complex markings.** -/
theorem op_forward {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (h : ∀ i : Fin n, Op (step C ρ D m (γ i.castSucc) (γ i.succ)) Γ) :
    Op (forward C ρ D m shear γ) (Γ ^ n) := by
  have hl := op_list_prod hΓ ((List.finRange n).map fun i =>
    shearMat D (shear i.succ) * step C ρ D m (γ i.castSucc) (γ i.succ)).reverse (by
      intro N hN
      simp only [List.mem_reverse, List.mem_map, List.mem_finRange, true_and] at hN
      obtain ⟨i, rfl⟩ := hN
      simpa using (op_shearMat D (shear i.succ)).mul (h i))
  have h' := hl.mul (op_shearMat D (shear 0))
  simp only [List.length_reverse, List.length_map, List.length_finRange, mul_one] at h'
  exact h'

/-- **`A₋` at complex markings.** -/
theorem op_backward {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (h : ∀ i : Fin n, Op (step C ρ D m (γ i.succ) (γ i.castSucc)) Γ) :
    Op (backward C ρ D m shear γ) (Γ ^ n) := by
  have hl := op_list_prod hΓ ((List.finRange n).map fun i =>
    shearMat D (shear i.castSucc)⁻¹ * step C ρ D m (γ i.succ) (γ i.castSucc)) (by
      intro N hN
      simp only [List.mem_map, List.mem_finRange, true_and] at hN
      obtain ⟨i, rfl⟩ := hN
      simpa using (op_shearMat D (shear i.castSucc)⁻¹).mul (h i))
  have h' := hl.mul (op_shearMat D (shear (Fin.last n))⁻¹)
  simp only [List.length_map, List.length_finRange, mul_one] at h'
  exact h'

/-- **The moving gate at complex markings.** -/
theorem op_gate {a b : ℝ} (hA : Op (forward C ρ D m shear γ) a)
    (hB : Op (backward C ρ D m shear γ) b) :
    Op (gate C ρ D m shear γ).val
      (a + a + a * b * a + (a * b + 1) + (1 + b * a) + b) := by
  rw [gate_val]
  exact op_stack (op_sub (op_add hA hA) ((hA.mul hB).mul hA)) (op_sub (hA.mul hB) Op.one)
    (op_sub Op.one (hB.mul hA)) hB

/-- **The inverse moving gate at complex markings.** -/
theorem op_gate_inv {a b : ℝ} (hA : Op (forward C ρ D m shear γ) a)
    (hB : Op (backward C ρ D m shear γ) b) :
    Op (gate C ρ D m shear γ)⁻¹.val
      (b + (1 + b * a) + (a * b + 1) + (a + a + a * b * a)) := by
  rw [gate_inv_val]
  exact op_stack hB (op_sub Op.one (hB.mul hA)) (op_sub (hA.mul hB) Op.one)
    (op_sub (op_add hA hA) ((hA.mul hB).mul hA))

end Moving

end
end SectionConjecture.LogBound.TraceCharts
