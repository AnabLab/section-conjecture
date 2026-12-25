import SectionConjecture.LogBound.MovingGates.Vertex
import SectionConjecture.LogBound.MovingGates.Meter
import SectionConjecture.LogBound.FullRows.Interface

/-!
# The price of a moving leaf gate

The coefficient budget of the doubled transport along a path (`trchoice.tex` §23.1 item 1,
[M] "Transport of jets around a loop"), from the prices of the markings at its vertices.

* `tag_stack`: a block matrix `[[A, B], [C, E]]` costs four ticks more than its blocks.
* `Lights w e j₀ γ`: at every vertex, the line coordinate and the Taylor coefficients of the
  marking `γ i : M.F.A →+* Puiseux J qbar` are priced (`Spot`, `Runs`), with root orders `e` and
  poles in the variable `j₀` only. For the markings of a route in the mixed variables this is
  `Lit w r γ`, with the root order `e` of the cusp variable (`rootOrders`). Markings in other
  variables arise from these by substitution.
* `tag_gate`: then the gate with `D` modes and intermediate jets of length `C₁ D` and its
  inverse cost `f + w.tick (30 n (C₁ + 1) D)`, with `f` independent of `D` and `n` the number
  of steps.
* `stored_gate`: over every number field `K` containing the coefficients of the markings, the
  gate is `FullRows.Stored` for the budget `paid (mint w φ b …)`. The slopes are the main slope
  of `w` pressed down to `K` and the offsets a summable envelope `b` of `f.2` (independent of
  `D`). The pole allowance in the variable `j₀` is `2 · 30 n (C₁ + 1) D + f.1`, linear in `D`.
* `tag_gate_allLabels`, `stored_gate_allLabels`, `stored_gate_zero_allLabels`: one price `f`
  for every label type, action of the group on the labels and label permutations. The rows
  choose the price before the labels, which vary with the replicas ([M] l.7219–7226).
-/

namespace SectionConjecture.LogBound.MovingGates

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith Filter
open CompositeHeights (Airy Fare totalCharge_nonneg Wage)
open MarkedCharts

local instance : IsDirectedOrder Fare :=
  ⟨fun a b => ⟨a + b, le_add_of_nonneg_right (totalCharge_nonneg _),
    le_add_of_nonneg_left (totalCharge_nonneg _)⟩⟩

local instance : Nonempty Fare := ⟨0⟩

/-! ## Blocks and products -/

section Blocks

variable {J : Type} [Fintype J] [DecidableEq J] {w : Ink J} {e : J → ℕ+} {j₀ : J} {f : Fare}
  {X Y : Type} [Fintype X] [Fintype Y]

/-- Bring the block index of a doubled operator to the front. -/
def blockFront (X Y : Type) : X × Bool × Y ≃ Bool × (X × Y) where
  toFun p := (p.2.1, (p.1, p.2.2))
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- A block matrix of a doubled operator costs four ticks more than its blocks. -/
theorem tag_stack {A B C E : Matrix (X × Y) (X × Y) (Puiseux J qbar)}
    (hA : Tag w e j₀ f A) (hB : Tag w e j₀ f B) (hC : Tag w e j₀ f C) (hE : Tag w e j₀ f E) :
    Tag w e j₀ (f + w.tick 4) (CompositeHeights.stack A B C E) := by
  refine upcharge 4 fun v => ?_
  have H := quote_block (Z := Bool) (W := Bool)
    (A := (CompositeHeights.stack A B C E).reindex (blockFront X Y) (blockFront X Y))
    (fun i j => by
      cases i <;> cases j
      · exact hA v
      · exact hB v
      · exact hC v
      · exact hE v)
  have H' := H.reindex (blockFront X Y).symm (blockFront X Y).symm
  rw [Fintype.card_bool] at H'
  convert H' using 2
  · norm_num
  · ext i j
    simp [Matrix.reindex_apply]

omit [Fintype X] in
/-- A product of priced matrices costs the sum of the prices. -/
theorem tag_list_prod [Fintype X] [DecidableEq X] {l : List (Matrix X X (Puiseux J qbar))}
    (h : ∀ A ∈ l, Tag w e j₀ f A) : Tag w e j₀ (l.length • f) l.prod := by
  induction l with
  | nil => exact tag_one
  | cons A l ih =>
    rw [List.prod_cons, List.length_cons, succ_nsmul']
    exact (h A List.mem_cons_self).mul (ih fun B hB => h B (List.mem_cons_of_mem _ hB))

omit [Fintype J] [DecidableEq J] in
theorem nsmul_tick (w : Ink J) (n k : ℕ) : n • w.tick k = w.tick (n * k) := by
  induction n with
  | zero => simp only [zero_smul, zero_mul]; exact Prod.ext rfl (by simp [Ink.tick])
  | succ n ih => rw [succ_nsmul, ih, ← tick_add, Nat.succ_mul]

end Blocks

/-! ## The gate -/

section Gate

variable {S : Bottom} {M : MarkedChart S} {L : Type} [Fintype L] [DecidableEq L]
  (ρ : M.G → Equiv.Perm L) {J : Type} [Fintype J] [DecidableEq J] (w : Ink J) (e : J → ℕ+)
  (j₀ : J)

/-- At every vertex, the line coordinate and the Taylor coefficients of the marking are priced,
with poles in the variable `j₀` only. -/
def Lights {n : ℕ} (γ : Fin (n + 1) → (M.F.A →+* Puiseux J qbar)) : Prop :=
  ∀ i, Spot w e (γ i) ∧ Runs w e j₀ (γ i)

variable {w e j₀} {n : ℕ} (shear : Fin (n + 1) → Equiv.Perm L)
  {γ : Fin (n + 1) → (M.F.A →+* Puiseux J qbar)}

/-- **The price of the gate, for all labels at once.** If the markings at the vertices are
priced, there is one price `f` such that, for every label type `L`, every action `ρ` of the group
on the labels, all label permutations `shear` and every number `D` of modes, the moving leaf gate
with jets of length `C₁ D`, and its inverse, cost `f + w.tick (30 n (C₁ + 1) D)`. The price `f`
depends only on the markings, the number `n` of steps and the chart: the labels enter the gate
only through permutation matrices, which cost nothing (`tag_toMatrix`), and the step prices of
`tag_step` hold for every label type. -/
theorem tag_gate_allLabels (hγ : Lights w e j₀ γ) (C₁ : ℕ) :
    ∃ f : Fare, ∀ {L : Type} [Fintype L] [DecidableEq L] (ρ : M.G → Equiv.Perm L)
      (shear : Fin (n + 1) → Equiv.Perm L) (D : ℕ),
      Tag w e j₀ (f + w.tick (30 * n * ((C₁ + 1) * D)))
        (gate HahnSeries.C ρ D (C₁ * D) shear γ).val ∧
      Tag w e j₀ (f + w.tick (30 * n * ((C₁ + 1) * D)))
        (gate HahnSeries.C ρ D (C₁ * D) shear γ)⁻¹.val := by
  obtain ⟨f, hf⟩ := (eventually_all.mpr fun i : Fin n =>
    (tag_step (hγ i.castSucc) (hγ i.succ) M.frame.kit).and
      (tag_step (hγ i.succ) (hγ i.castSucc) M.frame.kit)).exists
  refine ⟨3 • (n • f) + w.tick 6, fun {L} _ _ ρ shear D => ?_⟩
  let g : Fare := f + w.tick (10 * ((C₁ + 1) * D))
  have hD : D + C₁ * D ≤ (C₁ + 1) * D := by rw [add_mul, one_mul, add_comm]
  have hstep (i : Fin n) :
      Tag w e j₀ g (step HahnSeries.C ρ D (C₁ * D) (γ i.castSucc) (γ i.succ)) ∧
      Tag w e j₀ g (step HahnSeries.C ρ D (C₁ * D) (γ i.succ) (γ i.castSucc)) :=
    ⟨(hf i).1 ρ true _ D (C₁ * D) hD, (hf i).2 ρ true _ D (C₁ * D) hD⟩
  let a : Fare := n • g
  have ha : Tag w e j₀ a (forward HahnSeries.C ρ D (C₁ * D) shear γ) := by
    have hl := tag_list_prod (w := w) (e := e) (j₀ := j₀) (f := 0 + g)
      (l := ((List.finRange n).map fun i =>
        shearMat D (shear i.succ) *
          step HahnSeries.C ρ D (C₁ * D) (γ i.castSucc) (γ i.succ)).reverse)
      (fun A hA => by
        simp only [List.mem_reverse, List.mem_map] at hA
        obtain ⟨i, -, rfl⟩ := hA
        exact (tag_toMatrix _).mul (hstep i).1)
    simp only [List.length_reverse, List.length_map, List.length_finRange, zero_add] at hl
    have := hl.mul (tag_toMatrix (f := 0) (Equiv.prodCongr (shear 0) (Equiv.refl (Fin D))))
    rw [add_zero] at this
    exact this
  have hb : Tag w e j₀ a (backward HahnSeries.C ρ D (C₁ * D) shear γ) := by
    have hl := tag_list_prod (w := w) (e := e) (j₀ := j₀) (f := 0 + g)
      (l := (List.finRange n).map fun i =>
        shearMat D (shear i.castSucc)⁻¹ *
          step HahnSeries.C ρ D (C₁ * D) (γ i.succ) (γ i.castSucc))
      (fun A hA => by
        simp only [List.mem_map] at hA
        obtain ⟨i, -, rfl⟩ := hA
        exact (tag_toMatrix _).mul (hstep i).2)
    simp only [List.length_map, List.length_finRange, zero_add] at hl
    have := hl.mul (tag_toMatrix (f := 0)
      (Equiv.prodCongr (shear (Fin.last n))⁻¹ (Equiv.refl (Fin D))))
    rw [add_zero] at this
    exact this
  -- a common price for the four blocks
  let c : Fare := a + a + a
  have hac : a ≤ c := by
    show a ≤ a + a + a
    rw [add_assoc]; exact le_add_of_nonneg_right (totalCharge_nonneg _)
  have haac : a + a ≤ c := by
    show a + a ≤ a + a + a
    exact le_add_of_nonneg_right (totalCharge_nonneg _)
  let c₂ : Fare := c + w.tick 1 + w.tick 1
  have hc₁ : c ≤ c + w.tick 1 := le_add_of_nonneg_right (totalCharge_nonneg _)
  have hc₂ : c + w.tick 1 ≤ c₂ := le_add_of_nonneg_right (totalCharge_nonneg _)
  have hA := ha.mono hac
  have hB := hb.mono hac
  have hAB : Tag w e j₀ c (forward HahnSeries.C ρ D (C₁ * D) shear γ *
      backward HahnSeries.C ρ D (C₁ * D) shear γ) := (ha.mul hb).mono haac
  have hBA : Tag w e j₀ c (backward HahnSeries.C ρ D (C₁ * D) shear γ *
      forward HahnSeries.C ρ D (C₁ * D) shear γ) := (hb.mul ha).mono haac
  have hABA : Tag w e j₀ c (forward HahnSeries.C ρ D (C₁ * D) shear γ *
      backward HahnSeries.C ρ D (C₁ * D) shear γ *
      forward HahnSeries.C ρ D (C₁ * D) shear γ) := (ha.mul hb).mul ha
  have b₁ := ((hA.add hA).sub (hABA.mono hc₁)).mono le_rfl
  have b₂ := (hAB.sub tag_one).mono hc₂
  have b₃ := (tag_one.sub hBA).mono hc₂
  have b₄ := hB.mono (hc₁.trans hc₂)
  have price : c₂ + w.tick 4 = 3 • (n • f) + w.tick 6 + w.tick (30 * n * ((C₁ + 1) * D)) := by
    simp only [c₂, c, a, g, nsmul_add, nsmul_tick]
    rw [show (30 * n * ((C₁ + 1) * D)) = n * (10 * ((C₁ + 1) * D)) +
        n * (10 * ((C₁ + 1) * D)) + n * (10 * ((C₁ + 1) * D)) by ring,
      show (6 : ℕ) = 1 + 1 + 4 by rfl, tick_add, tick_add, tick_add, tick_add, three_nsmul]
    abel
  constructor
  · rw [gate_val, ← price]
    exact tag_stack b₁ b₂ b₃ b₄
  · rw [gate_inv_val, ← price]
    exact tag_stack b₄ b₃ b₂ b₁

/-- **The price of the gate.** If the markings at the vertices are priced, the moving leaf gate
with `D` modes and jets of length `C₁ D`, and its inverse, cost `f + w.tick (30 n (C₁ + 1) D)`,
with `f` independent of `D`. -/
theorem tag_gate (hγ : Lights w e j₀ γ) (C₁ : ℕ) :
    ∃ f : Fare, ∀ D : ℕ,
      Tag w e j₀ (f + w.tick (30 * n * ((C₁ + 1) * D)))
        (gate HahnSeries.C ρ D (C₁ * D) shear γ).val ∧
      Tag w e j₀ (f + w.tick (30 * n * ((C₁ + 1) * D)))
        (gate HahnSeries.C ρ D (C₁ * D) shear γ)⁻¹.val := by
  obtain ⟨f, hf⟩ := tag_gate_allLabels hγ C₁
  exact ⟨f, hf ρ shear⟩

/-- **The budget of the moving leaf gate, for all labels at once.** As `stored_gate`, with one
price `f` for every label type `L`, every action `ρ` and all label permutations `shear`
(`tag_gate_allLabels`). -/
theorem stored_gate_allLabels (hγ : Lights w e j₀ γ) (C₁ : ℕ) :
    ∃ f : Fare, ∀ {L : Type} [Fintype L] [DecidableEq L] (ρ : M.G → Equiv.Perm L)
      (shear : Fin (n + 1) → Equiv.Perm L) (D : ℕ) {K : Type} [Field K] [NumberField K]
      (φ : K →+* qbar), (∀ i y j, (γ i y).coeff j ∈ Set.range φ) →
      ∀ (b : Option Nat.Primes → ℝ) (nn : ∀ p, 0 ≤ b p) (sm : Summable b),
        (∀ v : Emb qbar, f.2 v ≤ b v.base) →
        FullRows.Stored φ
          (paid (mint w φ b nn sm) e j₀ (2 * (30 * n * ((C₁ + 1) * D)) + f.1))
          (gate HahnSeries.C ρ D (C₁ * D) shear γ) := by
  obtain ⟨f, hf⟩ := tag_gate_allLabels hγ C₁
  refine ⟨f, fun {L} _ _ ρ shear D K _ _ φ hφ b nn sm top => ?_⟩
  have on := onM_gate ρ D (C₁ * D) shear φ hφ
  have on_inv := onM_gate_inv ρ D (C₁ * D) shear φ hφ
  obtain ⟨-, hv, hi⟩ := downU_spec φ _ on on_inv
  refine ⟨on, on_inv, ?_, ?_⟩
  · rw [hv]
    exact minted (hf ρ shear D).1 on top le_rfl
  · rw [hi]
    exact minted (hf ρ shear D).2 on_inv top le_rfl

/-- **The budget of the moving leaf gate** (`trchoice.tex` §23.1 item 1). If the markings at the
vertices are priced, there is a price `f` independent of the number `D` of modes such that, over
every number field `K` containing the coefficients of the markings, the gate is stored for the
budget with the slopes of `w` pressed down to `K`, any summable envelope `b` of the offsets
`f.2`, and `2 · 30 n (C₁ + 1) D + f.1` units of pole allowance in the variable `j₀`. -/
theorem stored_gate (hγ : Lights w e j₀ γ) (C₁ : ℕ) :
    ∃ f : Fare, ∀ (D : ℕ) {K : Type} [Field K] [NumberField K] (φ : K →+* qbar),
      (∀ i y j, (γ i y).coeff j ∈ Set.range φ) →
      ∀ (b : Option Nat.Primes → ℝ) (nn : ∀ p, 0 ≤ b p) (sm : Summable b),
        (∀ v : Emb qbar, f.2 v ≤ b v.base) →
        FullRows.Stored φ
          (paid (mint w φ b nn sm) e j₀ (2 * (30 * n * ((C₁ + 1) * D)) + f.1))
          (gate HahnSeries.C ρ D (C₁ * D) shear γ) := by
  obtain ⟨f, hf⟩ := stored_gate_allLabels hγ C₁
  exact ⟨f, hf ρ shear⟩

/-- **The budget of a moving leaf gate keeping zero slopes, for all labels at once.** As
`stored_gate_zero`, with one price `f` for every label type `L`, every action `ρ` and all label
permutations `shear` (`tag_gate_allLabels`). -/
theorem stored_gate_zero_allLabels (hγ : Lights w e j₀ γ) (C₁ : ℕ)
    (T : Option Nat.Primes → Finset J) (hz : ∀ v : Emb qbar, ∀ j ∈ T v.base, w.h v j = 0)
    (h₀ : ∀ p, j₀ ∉ T p) :
    ∃ f : Fare, ∀ {L : Type} [Fintype L] [DecidableEq L] (ρ : M.G → Equiv.Perm L)
      (shear : Fin (n + 1) → Equiv.Perm L) (D : ℕ) {K : Type} [Field K] [NumberField K]
      (φ : K →+* qbar), (∀ i y j, (γ i y).coeff j ∈ Set.range φ) →
      ∀ (b : Option Nat.Primes → ℝ) (nn : ∀ p, 0 ≤ b p) (sm : Summable b),
        (∀ v : Emb qbar, f.2 v ≤ b v.base) →
        FullRows.Stored φ
          (paidZero (mint w φ b nn sm) e j₀ (2 * (30 * n * ((C₁ + 1) * D)) + f.1) T)
          (gate HahnSeries.C ρ D (C₁ * D) shear γ) := by
  obtain ⟨f, hf⟩ := tag_gate_allLabels hγ C₁
  refine ⟨f, fun {L} _ _ ρ shear D K _ _ φ hφ b nn sm top => ?_⟩
  have on := onM_gate ρ D (C₁ * D) shear φ hφ
  have on_inv := onM_gate_inv ρ D (C₁ * D) shear φ hφ
  obtain ⟨-, hv, hi⟩ := downU_spec φ _ on on_inv
  refine ⟨on, on_inv, ?_, ?_⟩
  · rw [hv]
    exact minted_zero T (hf ρ shear D).1 on top le_rfl hz h₀
  · rw [hi]
    exact minted_zero T (hf ρ shear D).2 on_inv top le_rfl hz h₀

/-- **The budget of a moving leaf gate, keeping zero slopes.** As `stored_gate`, when the
slopes of `w` vanish on slots `T v.base` that depend only on the place and never contain `j₀`:
then the gate is stored for `paidZero …`, which keeps these slopes `0` over `K`
(trchoice §23.1 item 1, the slope of `t` at the places over `p`). -/
theorem stored_gate_zero (hγ : Lights w e j₀ γ) (C₁ : ℕ) (T : Option Nat.Primes → Finset J)
    (hz : ∀ v : Emb qbar, ∀ j ∈ T v.base, w.h v j = 0) (h₀ : ∀ p, j₀ ∉ T p) :
    ∃ f : Fare, ∀ (D : ℕ) {K : Type} [Field K] [NumberField K] (φ : K →+* qbar),
      (∀ i y j, (γ i y).coeff j ∈ Set.range φ) →
      ∀ (b : Option Nat.Primes → ℝ) (nn : ∀ p, 0 ≤ b p) (sm : Summable b),
        (∀ v : Emb qbar, f.2 v ≤ b v.base) →
        FullRows.Stored φ
          (paidZero (mint w φ b nn sm) e j₀ (2 * (30 * n * ((C₁ + 1) * D)) + f.1) T)
          (gate HahnSeries.C ρ D (C₁ * D) shear γ) := by
  obtain ⟨f, hf⟩ := stored_gate_zero_allLabels hγ C₁ T hz h₀
  exact ⟨f, hf ρ shear⟩

/-! ### The markings of a route -/

variable {U : Coords S}

variable (M U) in
/-- The root orders of the mixed variables: `e` for `z^{1/e}`, `1` for the étale
coordinates. -/
def rootOrders : U.Var → ℕ+ := fun j => j.elim M.e fun _ => 1

/-- At every vertex of the route, the line coordinate and the Taylor coefficients of the marking
are priced, in the mixed variables, with poles in the cusp variable. -/
abbrev Lit (w : Ink U.Var) (r : Route S L) (γ : r.Markings M U) : Prop :=
  Lights w (rootOrders M U) none fun i => (γ i).1

end Gate

end

end SectionConjecture.LogBound.MovingGates
