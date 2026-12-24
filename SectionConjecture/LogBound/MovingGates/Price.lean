import SectionConjecture.LogBound.MovingGates.Vertex
import SectionConjecture.LogBound.MovingGates.Meter
import SectionConjecture.LogBound.FullRows.Interface

/-!
# The price of a moving leaf gate

The coefficient budget of the doubled transport along a path (`trchoice.tex` §23.1 item 1,
[M] "Transport of jets around a loop"), from the prices of the markings at its vertices.

* `tag_stack`: a block matrix `[[A, B], [C, E]]` costs four ticks more than its blocks.
* `Lit w r γ`: at every vertex of the route, the line coordinate and the Taylor coefficients of
  the marking are priced (`Spot`, `Runs`), in the mixed variables with the root order `e` of the
  cusp variable.
* `tag_gate`: then the gate with `D` modes and intermediate jets of length `C₁ D` and its
  inverse cost `f + w.tick (30 n (C₁ + 1) D)`, with `f` independent of `D` and `n` the number
  of steps.
* `stored_gate`: over every number field `K` containing the coefficients of the markings, the
  gate is `FullRows.Stored` for the budget `paid (mint w φ b …)`. The slopes are the main slope
  of `w` pressed down to `K`, the offsets a summable envelope `b` of `f.2` (independent of `D`),
  and the poles in the cusp variable `2 · 30 n (C₁ + 1) D + f.1` (linear in `D`).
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

variable {S : Bottom} {M : MarkedChart S} {U : Coords S} {L : Type} [Fintype L] [DecidableEq L]
  (ρ : M.G → Equiv.Perm L)

variable (M U) in
/-- The root orders of the mixed variables: `e` for `z^{1/e}`, `1` for the étale
coordinates. -/
def rootOrders : U.Var → ℕ+ := fun j => j.elim M.e fun _ => 1

variable (w : Ink U.Var)

/-- At every vertex of the route, the line coordinate and the Taylor coefficients of the marking
are priced, in the mixed variables, with poles in the cusp variable. -/
def Lit (r : Route S L) (γ : r.Markings M U) : Prop :=
  ∀ i, Spot w (rootOrders M U) (γ i).1 ∧ Runs w (rootOrders M U) none (γ i).1

variable {w} {r : Route S L} {γ : r.Markings M U}

/-- **The price of the gate.** The moving leaf gate with `D` modes and jets of length `C₁ D`,
and its inverse, cost `f + w.tick (30 n (C₁ + 1) D)`, with `f` independent of `D`. -/
theorem tag_gate (hγ : Lit w r γ) (C₁ : ℕ) :
    ∃ f : Fare, ∀ D : ℕ,
      Tag w (rootOrders M U) none (f + w.tick (30 * r.n * ((C₁ + 1) * D)))
        (gate ρ D (C₁ * D) r γ).val ∧
      Tag w (rootOrders M U) none (f + w.tick (30 * r.n * ((C₁ + 1) * D)))
        (gate ρ D (C₁ * D) r γ)⁻¹.val := by
  obtain ⟨f, hf⟩ := (eventually_all.mpr fun i : Fin r.n =>
    (tag_step (hγ i.castSucc) (hγ i.succ) M.frame.kit).and
      (tag_step (hγ i.succ) (hγ i.castSucc) M.frame.kit)).exists
  refine ⟨3 • (r.n • f) + w.tick 6, fun D => ?_⟩
  let g : Fare := f + w.tick (10 * ((C₁ + 1) * D))
  have hD : D + C₁ * D ≤ (C₁ + 1) * D := by rw [add_mul, one_mul, add_comm]
  have hstep (i : Fin r.n) :
      Tag w (rootOrders M U) none g (step ρ D (C₁ * D) (γ i.castSucc).1 (γ i.succ).1) ∧
      Tag w (rootOrders M U) none g (step ρ D (C₁ * D) (γ i.succ).1 (γ i.castSucc).1) :=
    ⟨(hf i).1 ρ true _ D (C₁ * D) hD, (hf i).2 ρ true _ D (C₁ * D) hD⟩
  let a : Fare := r.n • g
  have ha : Tag w (rootOrders M U) none a (forward ρ D (C₁ * D) r γ) := by
    have hl := tag_list_prod (w := w) (e := rootOrders M U) (j₀ := none) (f := 0 + g)
      (l := ((List.finRange r.n).map fun i =>
        shearMat D (r.shear i.succ) * step ρ D (C₁ * D) (γ i.castSucc).1 (γ i.succ).1).reverse)
      (fun A hA => by
        simp only [List.mem_reverse, List.mem_map] at hA
        obtain ⟨i, -, rfl⟩ := hA
        exact (tag_toMatrix _).mul (hstep i).1)
    simp only [List.length_reverse, List.length_map, List.length_finRange, zero_add] at hl
    have := hl.mul (tag_toMatrix (f := 0) (Equiv.prodCongr (r.shear 0) (Equiv.refl (Fin D))))
    rw [add_zero] at this
    exact this
  have hb : Tag w (rootOrders M U) none a (backward ρ D (C₁ * D) r γ) := by
    have hl := tag_list_prod (w := w) (e := rootOrders M U) (j₀ := none) (f := 0 + g)
      (l := (List.finRange r.n).map fun i =>
        shearMat D (r.shear i.castSucc)⁻¹ * step ρ D (C₁ * D) (γ i.succ).1 (γ i.castSucc).1)
      (fun A hA => by
        simp only [List.mem_map] at hA
        obtain ⟨i, -, rfl⟩ := hA
        exact (tag_toMatrix _).mul (hstep i).2)
    simp only [List.length_map, List.length_finRange, zero_add] at hl
    have := hl.mul (tag_toMatrix (f := 0)
      (Equiv.prodCongr (r.shear (Fin.last r.n))⁻¹ (Equiv.refl (Fin D))))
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
  have hAB : Tag w (rootOrders M U) none c (forward ρ D (C₁ * D) r γ *
      backward ρ D (C₁ * D) r γ) := (ha.mul hb).mono haac
  have hBA : Tag w (rootOrders M U) none c (backward ρ D (C₁ * D) r γ *
      forward ρ D (C₁ * D) r γ) := (hb.mul ha).mono haac
  have hABA : Tag w (rootOrders M U) none c (forward ρ D (C₁ * D) r γ *
      backward ρ D (C₁ * D) r γ * forward ρ D (C₁ * D) r γ) := (ha.mul hb).mul ha
  have b₁ := ((hA.add hA).sub (hABA.mono hc₁)).mono le_rfl
  have b₂ := (hAB.sub tag_one).mono hc₂
  have b₃ := (tag_one.sub hBA).mono hc₂
  have b₄ := hB.mono (hc₁.trans hc₂)
  have price : c₂ + w.tick 4 = 3 • (r.n • f) + w.tick 6 + w.tick (30 * r.n * ((C₁ + 1) * D)) := by
    simp only [c₂, c, a, g, nsmul_add, nsmul_tick]
    rw [show (30 * r.n * ((C₁ + 1) * D)) = r.n * (10 * ((C₁ + 1) * D)) +
        r.n * (10 * ((C₁ + 1) * D)) + r.n * (10 * ((C₁ + 1) * D)) by ring,
      show (6 : ℕ) = 1 + 1 + 4 by rfl, tick_add, tick_add, tick_add, tick_add, three_nsmul]
    abel
  constructor
  · rw [gate_val, ← price]
    exact tag_stack b₁ b₂ b₃ b₄
  · rw [gate, CompositeHeights.double_inv_eq, ← price]
    exact tag_stack b₄ b₃ b₂ b₁

/-- **The budget of the moving leaf gate** (`trchoice.tex` §23.1 item 1). If the markings along
the route are priced, there is a price `f` independent of the number `D` of modes such that,
over every number field `K` containing the coefficients of the markings, the gate is stored for
the budget with the slopes of `w` pressed down to `K`, any summable envelope `b` of the offsets
`f.2`, and `2 · 30 n (C₁ + 1) D + f.1` units of pole allowance in the cusp variable. -/
theorem stored_gate (hγ : Lit w r γ) (C₁ : ℕ) :
    ∃ f : Fare, ∀ (D : ℕ) {K : Type} [Field K] [NumberField K] (φ : K →+* qbar),
      (∀ i y j, ((γ i).1 y).coeff j ∈ Set.range φ) →
      ∀ (b : Option Nat.Primes → ℝ) (nn : ∀ p, 0 ≤ b p) (sm : Summable b),
        (∀ v : Emb qbar, f.2 v ≤ b v.base) →
        FullRows.Stored φ
          (paid (mint w φ b nn sm) (rootOrders M U) none
            (2 * (30 * r.n * ((C₁ + 1) * D)) + f.1))
          (gate ρ D (C₁ * D) r γ) := by
  obtain ⟨f, hf⟩ := tag_gate ρ hγ C₁
  refine ⟨f, fun D K _ _ φ hφ b nn sm top => ?_⟩
  have on := onM_gate ρ D (C₁ * D) φ hφ
  have on_inv := onM_gate_inv ρ D (C₁ * D) φ hφ
  obtain ⟨-, hv, hi⟩ := downU_spec φ _ on on_inv
  refine ⟨on, on_inv, ?_, ?_⟩
  · rw [hv]
    exact minted (hf D).1 on top le_rfl
  · rw [hi]
    exact minted (hf D).2 on_inv top le_rfl

end Gate

end

end SectionConjecture.LogBound.MovingGates
