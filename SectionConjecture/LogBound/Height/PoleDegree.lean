import Mathlib.Algebra.Polynomial.Basis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AlgebraTower

/-!
# Pole degrees on a parameter curve

For the geometric term of Proposition 11.1, (11.2) `eq:qform6`, we bound the degree
of a sum or product using finite-dimensional subspaces of the function field.
Multiplication by `x` enlarges a subspace `V` to `V + xV`. The increase in dimension
is its boundary. On subspaces containing a suitable finite-dimensional core, this is
at least the pole degree. We attain the bound for two multipliers simultaneously in
the proof of `finrank_add_mul_le`.
-/

namespace SectionConjecture.LogBound.PoleDegree

open Module IntermediateField

noncomputable section

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

/-- The translate `aV` under scalar multiplication in the ambient field. -/
private abbrev dilate (a : M) (V : Submodule K M) :=
  V.map (LinearMap.mul K M a)

/-- One step in the filtration by powers of `x`. -/
private abbrev step (x : M) (V : Submodule K M) := V ⊔ dilate x V

/-- Number of new dimensions contributed by multiplication by `x`. -/
private def boundary (x : M) (V : Submodule K M) : ℕ :=
  finrank K (step x V) - finrank K V

/-- The filtration is increasing. -/
private theorem le_step (x : M) (V : Submodule K M) : V ≤ step x V :=
  le_sup_left

/-- One step adds the translate of every vector already present. -/
private theorem mul_mem_step (x : M) {V : Submodule K M} {v : M} (hv : v ∈ V) :
    x * v ∈ step x V :=
  (show dilate x V ≤ step x V from le_sup_right) ⟨v, hv, rfl⟩

/-- Enlarging the starting space enlarges its next step. -/
private theorem step_mono (x : M) {U V : Submodule K M} (h : U ≤ V) :
    step x U ≤ step x V :=
  sup_le_sup h (Submodule.map_mono h)

/-- Multiplication by a nonzero field element preserves dimension. -/
private theorem finrank_dilate {a : M} (ha : a ≠ 0) (V : Submodule K M) :
    finrank K (dilate a V) = finrank K V :=
  (Submodule.equivMapOfInjective (LinearMap.mul K M a)
    (fun _ _ h => mul_left_cancel₀ ha h) V).finrank_eq.symm

/-- The boundary is the exact dimension increment for a finite space. -/
private theorem finrank_step (x : M) (V : Submodule K M) [FiniteDimensional K V] :
    finrank K (step x V) = finrank K V + boundary x V :=
  (Nat.add_sub_of_le (Submodule.finrank_mono (le_step x V))).symm

/-- Commutativity lets us translate before or after taking a step. -/
private theorem step_dilate (x a : M) (V : Submodule K M) :
    step x (dilate a V) = dilate a (step x V) := by
  unfold step dilate
  rw [Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 2
  ext v
  exact mul_left_comm x a v

/-- A nonzero translate has the same boundary for every multiplier. -/
private theorem boundary_dilate (x : M) {a : M} (ha : a ≠ 0) (V : Submodule K M) :
    boundary x (dilate a V) = boundary x V := by
  rw [boundary, step_dilate, finrank_dilate ha, finrank_dilate ha, boundary]

/-- Submodularity follows from preservation of sums and monotonicity on intersections. -/
private theorem boundary_submodular (x : M) (U V : Submodule K M)
    [FiniteDimensional K U] [FiniteDimensional K V] :
    boundary x (U ⊔ V) + boundary x (U ⊓ V) ≤ boundary x U + boundary x V := by
  have hs : step x (U ⊔ V) = step x U ⊔ step x V := by
    unfold step dilate
    rw [Submodule.map_sup, sup_sup_sup_comm]
  have hi : step x (U ⊓ V) ≤ step x U ⊓ step x V :=
    le_inf (step_mono x inf_le_left) (step_mono x inf_le_right)
  have h := (step x U).finrank_sup_add_finrank_inf_eq (step x V)
  rw [← hs, finrank_step, finrank_step, finrank_step] at h
  have h' := Submodule.finrank_mono hi
  rw [finrank_step] at h'
  have := U.finrank_sup_add_finrank_inf_eq V
  omega

/-- At successive steps the new dimensions can only decrease. -/
private theorem boundary_step_le (x : M) (V : Submodule K M) [FiniteDimensional K V] :
    boundary x (step x V) ≤ boundary x V := by
  by_cases hx : x = 0
  · subst x
    have hz : step (0 : M) V = V := by
      unfold step dilate
      rw [map_zero, Submodule.map_zero, sup_bot_eq]
    rw [hz]
  have hi : dilate x V ≤ step x V ⊓ dilate x (step x V) :=
    le_inf le_sup_right (Submodule.map_mono (le_step x V))
  have h := (step x V).finrank_sup_add_finrank_inf_eq (dilate x (step x V))
  have h' := Submodule.finrank_mono hi
  rw [finrank_dilate hx] at h'
  change finrank K (step x (step x V)) + _ = _ at h
  rw [finrank_dilate hx, finrank_step, finrank_step] at h
  omega

/-- For sums the two enlarged spaces have at least `V` in common. -/
private theorem boundary_add_le (x y : M) (V : Submodule K M) [FiniteDimensional K V] :
    boundary (x + y) V ≤ boundary x V + boundary y V := by
  have hs : step (x + y) V ≤ step x V ⊔ step y V := by
    refine sup_le ((le_step x V).trans le_sup_left) ?_
    rintro _ ⟨v, hv, rfl⟩
    change (x + y) * v ∈ _
    rw [add_mul]
    exact Submodule.add_mem_sup (mul_mem_step x hv) (mul_mem_step y hv)
  have hi := le_inf (le_step x V) (le_step y V)
  have h := (step x V).finrank_sup_add_finrank_inf_eq (step y V)
  have h' := Nat.add_le_add (Submodule.finrank_mono hs) (Submodule.finrank_mono hi)
  rw [h, finrank_step, finrank_step, finrank_step] at h'
  omega

/-- For products we use the overlap `xV` of `V + xV` and `x(V + yV)`. -/
private theorem boundary_mul_le (x y : M) (V : Submodule K M) [FiniteDimensional K V] :
    boundary (x * y) V ≤ boundary x V + boundary y V := by
  by_cases hx : x = 0
  · subst x
    rw [zero_mul]
    exact Nat.le_add_right _ _
  have hs : step (x * y) V ≤ step x V ⊔ dilate x (step y V) := by
    refine sup_le ((le_step x V).trans le_sup_left) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (show dilate x (step y V) ≤ step x V ⊔ dilate x (step y V) from le_sup_right)
      ⟨y * v, mul_mem_step y hv, (mul_assoc x y v).symm⟩
  have hi : dilate x V ≤ step x V ⊓ dilate x (step y V) :=
    le_inf le_sup_right (Submodule.map_mono (le_step y V))
  have h := (step x V).finrank_sup_add_finrank_inf_eq (dilate x (step y V))
  have h' := Nat.add_le_add (Submodule.finrank_mono hs) (Submodule.finrank_mono hi)
  rw [h, finrank_dilate hx, finrank_dilate hx, finrank_step, finrank_step, finrank_step] at h'
  omega

/-- After `n` steps the space contains all the translates by powers through `x ^ n`. -/
private def window (x : M) (V : Submodule K M) : ℕ → Submodule K M
  | 0 => V
  | n + 1 => step x (window x V n)

/-- Passing to the next window adds its translate by `x`. -/
private theorem window_succ (x : M) (V : Submodule K M) (n : ℕ) :
    window x V (n + 1) = step x (window x V n) := by rw [window]

/-- Every finite stage starting from a finite-dimensional space is finite-dimensional. -/
local instance window_finite (x : M) (V : Submodule K M) [FiniteDimensional K V] (n : ℕ) :
    FiniteDimensional K (window x V n) := by
  induction n with
  | zero => rw [window]; infer_instance
  | succ n ih => rw [window_succ]; infer_instance

/-- Nested initial spaces give nested windows at each stage. -/
private theorem window_mono (x : M) {U V : Submodule K M} (h : U ≤ V) (n : ℕ) :
    window x U n ≤ window x V n := by
  induction n with
  | zero => simpa only [window] using h
  | succ n ih => rw [window_succ, window_succ]; exact step_mono x ih

/-- Every window contains the initial space. -/
private theorem le_window (x : M) (V : Submodule K M) (n : ℕ) :
    V ≤ window x V n := by
  induction n with
  | zero => rw [window]
  | succ n ih => rw [window_succ]; exact ih.trans (le_step _ _)

/-- A vector multiplied by `x ^ i` occurs by the `i`-th step. -/
private theorem pow_mul_mem_window (x : M) {V : Submodule K M} {v : M} (hv : v ∈ V)
    {i n : ℕ} (hi : i ≤ n) : x ^ i * v ∈ window x V n := by
  induction n generalizing i with
  | zero => simp [Nat.eq_zero_of_le_zero hi, window, hv]
  | succ n ih =>
    cases i with
    | zero => simpa using le_window x V (n + 1) hv
    | succ i =>
      rw [window_succ, pow_succ', mul_assoc]
      exact mul_mem_step _ (ih (Nat.le_of_succ_le_succ hi))

/-- The initial boundary bounds each successive increment and hence the total growth. -/
private theorem window_growth (x : M) (V : Submodule K M) [FiniteDimensional K V] (n : ℕ) :
    finrank K (window x V n) ≤ finrank K V + n * boundary x V ∧
      boundary x (window x V n) ≤ boundary x V := by
  induction n with
  | zero => rw [window, zero_mul, add_zero]; exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    rw [window_succ, finrank_step, Nat.succ_mul]
    exact ⟨by omega, (boundary_step_le _ _).trans ih.2⟩

open Polynomial in
/-- Evaluation at a transcendental element preserves independence of monomials. -/
private theorem independent_powers {x : M} (hx : Transcendental K x) (n : ℕ) :
    LinearIndependent K (fun i : Fin n => x ^ (i : ℕ)) := by
  have h := (basisMonomials K).linearIndependent.map' (aeval (R := K) x).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx))
  simpa [Function.comp_def, monomial_one_right_eq_X_pow] using
    h.comp (Fin.val : Fin n → ℕ) Fin.val_injective

/-- Each vector independent over `K(x)` supplies one new dimension per step on average. -/
private theorem card_le_boundary {x : M} (hx : Transcendental K x)
    {r : ℕ} {b : Fin r → M} (hb : LinearIndependent (adjoin K {x}) b)
    (V : Submodule K M) [FiniteDimensional K V] (hV : ∀ i, b i ∈ V) :
    r ≤ boundary x V := by
  let E := adjoin K {x}
  let t : E := ⟨x, mem_adjoin_simple_self K x⟩
  have ht : Transcendental K t :=
    (transcendental_algebraMap_iff (algebraMap E M).injective).mp hx
  let n := finrank K V + 1
  let f : Fin n × Fin r → M := fun p => t ^ (p.1 : ℕ) • b p.2
  have hf : LinearIndependent K f := linearIndependent_smul (independent_powers ht n) hb
  have hs : Submodule.span K (Set.range f) ≤ window x V n := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    change (t ^ (i : ℕ)) • b j ∈ _
    rw [IntermediateField.smul_def, IntermediateField.coe_pow, smul_eq_mul]
    exact pow_mul_mem_window x (hV j) i.isLt.le
  have h := (Submodule.finrank_mono hs).trans (window_growth x V n).1
  rw [finrank_span_eq_card hf, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  by_contra! hlt
  have h' : n * (boundary x V + 1) ≤ n * r := Nat.mul_le_mul_left n hlt
  rw [Nat.mul_succ] at h'
  omega

/-- A finite core above which the boundary dominates the degree. A transcendental
witness ensures that algebraic elements have natural-number degree zero. -/
private theorem exists_core {t : M} (ht : Transcendental K t) (x : M) :
    ∃ U : Submodule K M, FiniteDimensional K U ∧
      ∀ V : Submodule K M, FiniteDimensional K V → U ≤ V →
        finrank (adjoin K {x}) M ≤ boundary x V := by
  by_cases h : finrank (adjoin K {x}) M = 0
  · exact ⟨⊥, inferInstance, fun _ _ _ => h.trans_le (Nat.zero_le _)⟩
  have : FiniteDimensional (adjoin K {x}) M :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h)
  have hx : Transcendental K x := by
    intro ha
    have := adjoin.finiteDimensional ha.isIntegral
    have : FiniteDimensional K M := Module.Finite.trans (adjoin K {x}) M
    exact ht (IsIntegral.isAlgebraic (IsIntegral.of_finite K t))
  let b := Module.finBasis (adjoin K {x}) M
  refine ⟨Submodule.span K (Set.range b), FiniteDimensional.span_of_finite K (Set.finite_range b),
    fun V hV hUV => ?_⟩
  exact card_le_boundary hx b.linearIndependent V fun i =>
    hUV (Submodule.subset_span (Set.mem_range_self i))

/-- A finite space with the desired upper bound for a single multiplier. -/
private def SmallBoundary (x : M) (V : Submodule K M) : Prop :=
  FiniteDimensional K V ∧ boundary x V ≤ finrank (adjoin K {x}) M

/-- Enlarge a space of small boundary to contain its translate by an arbitrary
rational function of `x`. For an inverse, first include `aV`, then scale by `a⁻¹`.
This handles common denominators without choosing polynomial representatives. -/
private theorem extend_scalar {x a : M} (ha : a ∈ adjoin K {x}) :
    ∀ V : Submodule K M, SmallBoundary x V →
      ∃ W : Submodule K M, SmallBoundary x W ∧ V ≤ W ∧ ∀ v ∈ V, a * v ∈ W := by
  induction ha using IntermediateField.adjoin_induction with
  | mem a ha =>
    have hax : a = x := ha
    subst a
    intro V hV
    have := hV.1
    exact ⟨step x V, ⟨inferInstance, (boundary_step_le x V).trans hV.2⟩,
      le_step _ _, fun _ hv => mul_mem_step x hv⟩
  | algebraMap c =>
    intro V hV
    refine ⟨V, hV, le_rfl, fun v hv => ?_⟩
    rw [← Algebra.smul_def]
    exact V.smul_mem c hv
  | add a b _ _ ia ib =>
    intro V hV
    obtain ⟨U, hU, hVU, ha⟩ := ia V hV
    obtain ⟨W, hW, hUW, hb⟩ := ib U hU
    refine ⟨W, hW, hVU.trans hUW, fun v hv => ?_⟩
    rw [add_mul]
    exact W.add_mem (hUW (ha v hv)) (hb v (hVU hv))
  | inv a _ ia =>
    intro V hV
    by_cases h : a = 0
    · exact ⟨V, hV, le_rfl, fun v _ => by rw [h, inv_zero, zero_mul]; exact V.zero_mem⟩
    obtain ⟨U, hU, hVU, ha⟩ := ia V hV
    have := hU.1
    refine ⟨dilate a⁻¹ U, ⟨inferInstance, ?_⟩, ?_, fun v hv => ⟨v, hVU hv, rfl⟩⟩
    · rw [boundary_dilate _ (inv_ne_zero h)]
      exact hU.2
    · exact fun v hv => ⟨a * v, ha v hv, inv_mul_cancel_left₀ h v⟩
  | mul a b _ _ ia ib =>
    intro V hV
    obtain ⟨U, hU, hVU, hb⟩ := ib V hV
    obtain ⟨W, hW, hUW, ha⟩ := ia U hU
    refine ⟨W, hW, hVU.trans hUW, fun v hv => ?_⟩
    rw [mul_assoc]
    exact ha _ (hb v hv)

/-- The rational span of a space of small boundary can be covered one vector at a time. -/
private theorem extend_vector {x : M} {s : Set M} {v : M}
    (hv : v ∈ Submodule.span (adjoin K {x}) s) :
    ∀ V : Submodule K M, SmallBoundary x V → s ⊆ V →
      ∃ W : Submodule K M, SmallBoundary x W ∧ V ≤ W ∧ v ∈ W := by
  induction hv using Submodule.span_induction with
  | mem v hv => exact fun V hV hs => ⟨V, hV, le_rfl, hs hv⟩
  | zero => exact fun V hV _ => ⟨V, hV, le_rfl, V.zero_mem⟩
  | add v w _ _ iv iw =>
    intro V hV hs
    obtain ⟨U, hU, hVU, hv⟩ := iv V hV hs
    obtain ⟨W, hW, hUW, hw⟩ := iw U hU (fun _ hz => hVU (hs hz))
    exact ⟨W, hW, hVU.trans hUW, W.add_mem (hUW hv) hw⟩
  | smul a v _ iv =>
    intro V hV hs
    obtain ⟨U, hU, hVU, hv⟩ := iv V hV hs
    obtain ⟨W, hW, hUW, ha⟩ := extend_scalar a.property U hU
    exact ⟨W, hW, hVU.trans hUW, ha v hv⟩

/-- Starting with a basis over `K(x)`, include any prescribed finite set of vectors. -/
private theorem exists_small_of_finite (x : M) [FiniteDimensional (adjoin K {x}) M]
    (V : Submodule K M) (hV : V.FG) :
    ∃ W : Submodule K M, SmallBoundary x W ∧ V ≤ W := by
  let b := Module.finBasis (adjoin K {x}) M
  let B := Submodule.span K (Set.range b)
  suffices ∃ W : Submodule K M, SmallBoundary x W ∧ V ≤ W ∧ B ≤ W by
    obtain ⟨W, hW, h, _⟩ := this
    exact ⟨W, hW, h⟩
  induction V, hV using Submodule.fg_sup_span_induction with
  | bot =>
    have hB : FiniteDimensional K B := FiniteDimensional.span_of_finite K (Set.finite_range b)
    refine ⟨B, ⟨hB, ?_⟩, bot_le, le_rfl⟩
    have hb : finrank K B ≤ finrank (adjoin K {x}) M := by
      simpa only [B, Set.finrank, Fintype.card_fin] using finrank_range_le_card (R := K) b
    have h := B.finrank_add_le_finrank_add_finrank (dilate x B)
    have h' := Submodule.finrank_map_le (LinearMap.mul K M x) B
    unfold boundary step dilate
    unfold dilate at h
    omega
  | sup U v _ ih =>
    obtain ⟨W, hW, hU, hB⟩ := ih
    have hv : v ∈ Submodule.span (adjoin K {x}) (Set.range b) := by
      rw [b.span_eq]
      exact Submodule.mem_top
    obtain ⟨Z, hZ, hWZ, hvZ⟩ := extend_vector hv W hW (Submodule.span_le.mp hB)
    exact ⟨Z, hZ, sup_le (hU.trans hWZ) ((Submodule.span_singleton_le_iff_mem _ _).mpr hvZ),
      hB.trans hWZ⟩

/-- In the algebraic case the `K(x)`-span itself is finite over `K` and stable under `x`. -/
private theorem exists_small {x : M}
    (hx : Transcendental K x → FiniteDimensional (adjoin K {x}) M)
    (V : Submodule K M) [FiniteDimensional K V] :
    ∃ W : Submodule K M, SmallBoundary x W ∧ V ≤ W := by
  have hV : V.FG := Module.Finite.iff_fg.mp inferInstance
  by_cases ha : IsAlgebraic K x
  · have := adjoin.finiteDimensional ha.isIntegral
    let E := adjoin K {x}
    let U := Submodule.span E (V : Set M)
    have hU : U.FG := hV.span
    let W := U.restrictScalars K
    have hle : dilate x W ≤ W := by
      rintro _ ⟨v, hv, rfl⟩
      exact U.smul_mem (⟨x, mem_adjoin_simple_self K x⟩ : E) hv
    refine ⟨W, ⟨?_, ?_⟩, ?_⟩
    · exact Module.Finite.iff_fg.mpr hU.restrictScalars
    · rw [boundary, step, sup_eq_left.mpr hle, Nat.sub_self]
      exact Nat.zero_le _
    · exact fun _ hv => Submodule.subset_span hv
  · have := hx ha
    exact exists_small_of_finite x V hV

/-- Each of the first `n` steps adds at least as many dimensions as the next step. -/
private theorem window_lower (x : M) (V : Submodule K M) [FiniteDimensional K V] (n : ℕ) :
    n * boundary x (window x V n) ≤ finrank K (window x V n) := by
  induction n with
  | zero => rw [zero_mul]; exact Nat.zero_le _
  | succ n ih =>
    rw [window_succ, finrank_step]
    refine (Nat.mul_le_mul_left (n + 1) (boundary_step_le x (window x V n))).trans ?_
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right ih _

/-- An iterate attains the upper bound. Compare its growth with that of an
enlargement of small boundary, taking more steps than the initial dimension gap. -/
private theorem exists_small_window {x : M}
    (hx : Transcendental K x → FiniteDimensional (adjoin K {x}) M)
    (V : Submodule K M) [FiniteDimensional K V] :
    ∃ n : ℕ, boundary x (window x V n) ≤ finrank (adjoin K {x}) M := by
  obtain ⟨W, ⟨hW, hb⟩, hVW⟩ := exists_small hx V
  let n := finrank K W + 1
  refine ⟨n, le_trans ?_ hb⟩
  have h := (window_lower x V n).trans
    ((Submodule.finrank_mono (window_mono x hVW n)).trans (window_growth x W n).1)
  by_contra! hlt
  have h' : n * (boundary x W + 1) ≤ n * boundary x (window x V n) :=
    Nat.mul_le_mul_left n hlt
  rw [Nat.mul_succ] at h'
  omega

/-- If `W` and `yW` contain the core for `x`, so does their intersection.
Submodularity then preserves the upper bound for `x` along all the `y`-steps. -/
private theorem simultaneous {t x y : M} (ht : Transcendental K t)
    (hx : Transcendental K x → FiniteDimensional (adjoin K {x}) M)
    (hy : Transcendental K y → FiniteDimensional (adjoin K {y}) M) (hy0 : y ≠ 0)
    (V : Submodule K M) [FiniteDimensional K V] :
    ∃ Z : Submodule K M, FiniteDimensional K Z ∧ V ≤ Z ∧
      boundary x Z ≤ finrank (adjoin K {x}) M ∧ boundary y Z ≤ finrank (adjoin K {y}) M := by
  obtain ⟨U, hU, hcore⟩ := exists_core ht x
  obtain ⟨W, ⟨hW, hb⟩, h⟩ := exists_small hx (V ⊔ (U ⊔ dilate y⁻¹ U))
  obtain ⟨hVW, h⟩ := sup_le_iff.mp h
  obtain ⟨hUW, hi⟩ := sup_le_iff.mp h
  have hUy : U ≤ dilate y W := fun v hv =>
    ⟨y⁻¹ * v, hi ⟨v, hv, rfl⟩, mul_inv_cancel_left₀ hy0 v⟩
  obtain ⟨n, hn⟩ := exists_small_window hy W
  refine ⟨window y W n, inferInstance, hVW.trans (le_window _ _ _), ?_, hn⟩
  clear hn
  induction n with
  | zero => rw [window]; exact hb
  | succ n ih =>
    let A := window y W n
    have hWA : W ≤ A := le_window y W n
    have hmeet : U ≤ A ⊓ dilate y A :=
      le_inf (hUW.trans hWA) (hUy.trans (Submodule.map_mono hWA))
    have hlo := hcore _ inferInstance hmeet
    have hsub := boundary_submodular x A (dilate y A)
    rw [boundary_dilate _ hy0] at hsub
    rw [window_succ]
    change boundary x (A ⊔ dilate y A) ≤ _
    change boundary x A ≤ _ at ih
    omega

/-- Scalar degree inequality for Proposition 11.1, (11.2) `eq:qform6`.
If the sum or product `z` is transcendental, its degree `[M : K(z)]` is at most
the sum of the two input degrees. Only transcendental inputs need to have finite
degree. An algebraic input contributes zero by the convention for `finrank`. -/
theorem finrank_add_mul_le {x y z : M}
    (hx : Transcendental K x → FiniteDimensional (adjoin K {x}) M)
    (hy : Transcendental K y → FiniteDimensional (adjoin K {y}) M)
    (hz : z = x + y ∨ z = x * y) (ht : Transcendental K z) :
    finrank (adjoin K {z}) M ≤ finrank (adjoin K {x}) M + finrank (adjoin K {y}) M := by
  by_cases hy0 : y = 0
  · subst y
    rcases hz with rfl | rfl
    · rw [add_zero]
      exact Nat.le_add_right _ _
    · exact (ht.ne_zero (mul_zero x)).elim
  obtain ⟨V, hV, hcore⟩ := exists_core ht z
  obtain ⟨Z, hZ, hVZ, hX, hY⟩ := simultaneous ht hx hy hy0 V
  refine (hcore Z hZ hVZ).trans (le_trans ?_ (Nat.add_le_add hX hY))
  rcases hz with rfl | rfl
  · exact boundary_add_le x y Z
  · exact boundary_mul_le x y Z

end

end SectionConjecture.LogBound.PoleDegree
