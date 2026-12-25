import SectionConjecture.LogBound.MovingGates.Lit
import SectionConjecture.LogBound.MovingGates.Substituted
import SectionConjecture.LogBound.TateSeeds.Rename

/-!
# The Tate seed gates and their cusp budget

`trchoice.tex` §23.1 item 4: "Take the original cusp estimates for the Tate seeds"
([S] `seeds:tate`, l.8260; the arithmetic bounds for the cusp parameter, l.8502–8543; their use
in the rows, l.13293–13310).

The seed expressions of [S] have the cusp parameter `w_c` as their only series variable. Their
gates are the transport loops of [Arithmetic estimates] §11.1 on fixed charts: determinant-one
products of block shears and a signed interchange, with Taylor modes. These are the gates of
the moving leaf gates (`MovingGates.gate`, `CompositeHeights.double`) for a family with no
movement, at the cusp. Here they are taken over any bottom data and marked chart. The family
of [S] (the Legendre family `y² = x(x-1)(x+w_c)` with its level torsors) is one instance; it
is supplied where the seeds are realized.

* `fibre U`: the substitution to the fibre over the centre. `σ` and the chart coordinates are
  set to zero, and the cusp root `w_c^{1/e}` becomes the only variable (`Unit`).
* `seedGate`: the gate of the route with the markings restricted to that fibre.
* `stored_seed`: **the cusp budget.** Over every number field containing the coefficients of
  the markings, the seed gate is `FullRows.Stored` for a budget in the cusp variable alone. Its
  pole allowance is linear in the number `D` of modes, `2 · 30 n (C₁ + 1) D + f.1`, so
  `m_c = O(D_*) + O_k(1)`. Its offsets do not depend on `D` (`[S]` l.8519–8525). Its slope is
  the main slope of `MovingGates.lit_route`.
* `stored_seed_allLabels`: one price `f` for the seed gates of the routes `r.withShear shear`
  with the centres and arcs of `r`, for every label type, action and label permutations.
* `stored_seed_rename`: in any larger variable type with the cusp root at one index, the budget
  has slope and pole zero in all other variables, at every place. In particular the seed
  gates add nothing to the slope in the arc parameter `t` or in the error variables
  ([S] l.13306–13310: "the cusp slope contributes neither to the slope in `t` nor to any slope
  in an error variable"). The seed budget is kept apart from the arc budgets until the rows
  merge them (`GrowthBudget.merge` takes the maximum of the slopes in each variable).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TateSeeds

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith Real
open CompositeHeights (Airy Fare arcSlope)
open MarkedCharts MovingGates

variable {S : Bottom} (U : Coords S)

/-! ## The fibre over the centre -/

/-- The substitution to the fibre over the centre: `σ` and the chart coordinates
(`some j`) are set to zero, and the cusp root (`none`) becomes the seed variable. -/
def fibre : Subst U.Var Unit qbar where
  moved := Finset.univ.filter fun j => j.isSome
  ι _ := ()
  ι_inj i j hi hj _ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_ne_none,
      not_not] at hi hj
    rw [hi, hj]
  new := ∅
  new_ι _ _ := Finset.notMem_empty _
  U _ := 0
  U_supp _ _ a ha := by simp at ha

@[simp]
theorem mem_fibre_moved (j : U.Var) : j ∈ (fibre U).moved ↔ j.isSome := by
  simp [fibre]

/-- The slopes of the cusp variable, as an `Ink` in that variable alone. -/
def seedInk (w : Ink U.Var) : Ink Unit where
  s := w.s
  h v _ := w.h v none
  h_nonneg v _ := w.h_nonneg v none
  hs v _ := w.hs v none
  lamp := w.lamp

variable {U}

/-- The restriction to the fibre fits the prices: the cusp variable keeps its root order and
its slopes, and the zero series pay for every replaced coordinate. -/
theorem fibre_fits (M : MarkedChart S) (w : Ink U.Var) :
    (fibre U).Fits (rootOrders M U) (fun _ => M.e) none w (seedInk U w) where
  kept := by simp
  root_kept j hj := by
    simp only [mem_fibre_moved, Option.isSome_iff_ne_none, not_not] at hj
    subst hj
    rfl
  root_moved j hj := by
    simp only [mem_fibre_moved] at hj
    obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.mp hj
    rfl
  slope_kept v j hj := by
    simp only [mem_fibre_moved, Option.isSome_iff_ne_none, not_not] at hj
    subst hj
    rfl
  main _ := le_rfl
  pays _ _ _ := bill_zero

/-! ## The seed gate -/

variable {L : Type} [Fintype L] [DecidableEq L] {M : MarkedChart S}

omit [Fintype L] [DecidableEq L] in
/-- The values of a priced marking lie in the domain of the restriction to the fibre. -/
theorem rooted_of_lit {w : Ink U.Var} {r : Route S L} {γ : r.Markings M U} (h : Lit w r γ)
    (i : Fin (r.n + 1)) (y : M.F.A) : (γ i).1 y ∈ (fibre U).Rooted :=
  (h i).2.rooted (fibre U) (by simp) y

/-- **The seed gate**: the transport loop along the route `r` with `D` modes and
intermediate jets of length `m`, for the markings restricted to the fibre over the centre. Its
only series variable is the cusp root. -/
def seedGate (ρ : M.G → Equiv.Perm L) (D m : ℕ) (r : Route S L) (γ : r.Markings M U)
    (hγ : ∀ i y, (γ i).1 y ∈ (fibre U).Rooted) :
    (Matrix (L × Bool × Fin D) (L × Bool × Fin D) (Puiseux Unit qbar))ˣ :=
  gate HahnSeries.C ρ D m r.shear fun i => substMarking (fibre U) (γ i).1 (hγ i)

/-- The seed gate has determinant one ([S] l.8508–8510). -/
theorem det_seedGate (ρ : M.G → Equiv.Perm L) (D m : ℕ) (r : Route S L)
    (γ : r.Markings M U) (hγ : ∀ i y, (γ i).1 y ∈ (fibre U).Rooted) :
    (seedGate ρ D m r γ hγ).val.det = 1 :=
  det_gate ..

/-- **The cusp budget of the Tate seeds** ([S] l.8502–8543). There are a constant `K` and a
finite set `T` of functions, depending only on the bottom data, the coordinates and the route,
such that for every marked chart `M` that the route fits there is one `Ink` in the cusp
variable, with main slope `K · (start + Σ chord + fee |G|⁻¹ + wild e + arcSlope)`, and:
for all markings and every `C₁` there is `f`, independent of `D`, such that over every number
field `K'` containing the coefficients of the markings the seed gate with `D` modes is stored
for the budget in the cusp variable with pole allowance `2 · 30 n (C₁ + 1) D + f.1` and
offsets any summable envelope of `f.2`. -/
theorem stored_seed [DecidableEq S.A] (U : Coords S) (r : Route S L) :
    ∃ (K : ℝ) (T : Finset S.A), 1 ≤ K ∧ ∀ M : MarkedChart S, r.Fit M →
      ∃ w : Ink Unit,
        (∀ v, w.s v = K * (start T M.q v + ∑ i, chord S.C (r.centre i) M.q v +
          fee v ((Nat.card M.G : qbar)⁻¹) + wild v.base M.e + arcSlope r.arc v)) ∧
        (∀ v j, w.h v j = w.s v) ∧
        ∀ (ρ : M.G → Equiv.Perm L) (γ : r.Markings M U) (C₁ : ℕ),
          ∃ (hγ : ∀ i y, (γ i).1 y ∈ (fibre U).Rooted) (f : Fare),
          ∀ (D : ℕ) {K' : Type} [Field K'] [NumberField K'] (φ : K' →+* qbar),
            (∀ i y j, ((γ i).1 y).coeff j ∈ Set.range φ) →
            ∀ (b : Option Nat.Primes → ℝ) (nn : ∀ p, 0 ≤ b p) (sm : Summable b),
              (∀ v : Emb qbar, f.2 v ≤ b v.base) →
              FullRows.Stored φ
                (paid (mint w φ b nn sm) (fun _ => M.e) () (2 * (30 * r.n * ((C₁ + 1) * D)) + f.1))
                (seedGate ρ D (C₁ * D) r γ hγ) := by
  obtain ⟨K, T, hK, H⟩ := lit_route U r
  refine ⟨K, T, hK, fun M fit => ?_⟩
  obtain ⟨w, hs, hh, hlit⟩ := H M fit
  refine ⟨seedInk U w, hs, fun v _ => hh v none, fun ρ γ C₁ => ?_⟩
  obtain ⟨f, hf⟩ := stored_gate_subst (s := fibre U) (ρ := ρ) (shear := r.shear) (hlit γ)
    (fibre_fits M w) C₁
  refine ⟨rooted_of_lit (hlit γ), f, fun D K' _ _ φ hφ b nn sm top => ?_⟩
  have hU : ∀ j ∈ (fibre U).moved, ∀ a, ((fibre U).U j).coeff a ∈ Set.range φ :=
    fun _ _ _ => ⟨0, by simp [fibre]⟩
  exact hf D φ hφ hU b nn sm top

/-- **The cusp budget of the Tate seeds, for all labels at once.** As `stored_seed`, with the
centres and the arcs of the route `r` and any labels: one price `f` serves the seed gates of the
routes `r.withShear shear` for every label type `L`, every action `ρ` and all label permutations
`shear` (`MovingGates.stored_gate_subst_allLabels`). The constant `K`, the set `T`, the `Ink`
and the markings see only the centres and the arcs, so the labels of `r` play no role; any
`r : Route S Unit` with the right centres and arcs serves. -/
theorem stored_seed_allLabels [DecidableEq S.A] (U : Coords S) (r : Route S Unit) :
    ∃ (K : ℝ) (T : Finset S.A), 1 ≤ K ∧ ∀ M : MarkedChart S, r.Fit M →
      ∃ w : Ink Unit,
        (∀ v, w.s v = K * (start T M.q v + ∑ i, chord S.C (r.centre i) M.q v +
          fee v ((Nat.card M.G : qbar)⁻¹) + wild v.base M.e + arcSlope r.arc v)) ∧
        (∀ v j, w.h v j = w.s v) ∧
        ∀ (γ : r.Markings M U) (C₁ : ℕ),
          ∃ (hγ : ∀ i y, (γ i).1 y ∈ (fibre U).Rooted) (f : Fare),
          ∀ {L : Type} [Fintype L] [DecidableEq L] (ρ : M.G → Equiv.Perm L)
            (shear : Fin (r.n + 1) → Equiv.Perm L) (D : ℕ) {K' : Type} [Field K']
            [NumberField K'] (φ : K' →+* qbar),
            (∀ i y j, ((γ i).1 y).coeff j ∈ Set.range φ) →
            ∀ (b : Option Nat.Primes → ℝ) (nn : ∀ p, 0 ≤ b p) (sm : Summable b),
              (∀ v : Emb qbar, f.2 v ≤ b v.base) →
              FullRows.Stored φ
                (paid (mint w φ b nn sm) (fun _ => M.e) () (2 * (30 * r.n * ((C₁ + 1) * D)) + f.1))
                (seedGate ρ D (C₁ * D) (r.withShear shear) γ hγ) := by
  obtain ⟨K, T, hK, H⟩ := lit_route U r
  refine ⟨K, T, hK, fun M fit => ?_⟩
  obtain ⟨w, hs, hh, hlit⟩ := H M fit
  refine ⟨seedInk U w, hs, fun v _ => hh v none, fun γ C₁ => ?_⟩
  obtain ⟨f, hf⟩ := stored_gate_subst_allLabels (s := fibre U) (hlit γ) (fibre_fits M w) C₁
  refine ⟨rooted_of_lit (hlit γ), f, fun {L} _ _ ρ shear D K' _ _ φ hφ b nn sm top => ?_⟩
  have hU : ∀ j ∈ (fibre U).moved, ∀ a, ((fibre U).U j).coeff a ∈ Set.range φ :=
    fun _ _ _ => ⟨0, by simp [fibre]⟩
  exact hf ρ shear D φ hφ hU b nn sm top

/-! ## In the common variables -/

/-- **The seed budget in the common variables.** Put the cusp root at the index `ψ ()` of a
larger variable type, with the same root order. The renamed seed gate is stored for the renamed
budget. -/
theorem stored_seed_rename {J : Type} [Fintype J] {e : J → ℕ+} (ψ : Unit ↪ J) (he : e (ψ ()) = M.e)
    {X : Type} [Fintype X] [DecidableEq X] {K' : Type} [Field K'] [NumberField K']
    {φ : K' →+* qbar} {s : GrowthBudget K' fun _ : Unit => M.e} {g : Air Unit qbar X}
    (h : FullRows.Stored φ s g) :
    FullRows.Stored φ (s.rename ψ e) (FullRows.renameGate ψ g) :=
  h.rename ψ (funext fun _ => he)

/-- In the common variables the seed budget has slope zero, at every place, in every variable
other than the cusp root, in particular in the arc parameter and the error variables
([S] l.13306–13310). -/
theorem seed_rename_h {J : Type} [Fintype J] {e : J → ℕ+} (ψ : Unit ↪ J) {K' : Type} [Field K']
    [NumberField K'] (s : GrowthBudget K' fun _ : Unit => M.e) {j : J} (hj : j ≠ ψ ())
    (v : Option Nat.Primes) (σ : K' →+* completedAt v) : (s.rename ψ e).h v σ j = 0 := by
  rw [GrowthBudget.rename_h, pad_off]
  rintro ⟨⟨⟩, rfl⟩
  exact hj rfl

/-- In the common variables the seed budget has no pole allowance in any variable other than
the cusp root. -/
theorem seed_rename_m {J : Type} [Fintype J] {e : J → ℕ+} (ψ : Unit ↪ J) {K' : Type} [Field K']
    [NumberField K'] (s : GrowthBudget K' fun _ : Unit => M.e) {j : J} (hj : j ≠ ψ ()) :
    (s.rename ψ e).m j = 0 := by
  rw [GrowthBudget.rename_m, pad_off]
  rintro ⟨⟨⟩, rfl⟩
  exact hj rfl

end

end SectionConjecture.LogBound.TateSeeds
