import SectionConjecture.LogBound.TateSeeds.Gate

/-!
# One budget for finitely many markings

`MovingGates.stored_gate_subst_zero` and `TateSeeds.stored_seed` give each family of markings
its own price `f : Fare`. A block of marks uses one budget for all of its marks
(`PriceRows.Suite.s`). Finitely many prices have a common upper bound (`exists_fare_ge`), and a
larger price gives a larger budget (`paid_mono`, `paidZero_mono`, `Stored.up`). So the moving
gates and the seed gates of finitely many families of markings are stored for one budget:

* `stored_gate_subst_zero_uniform`: the substituted moving gates;
* `stored_seed_uniform`: the seed gates along the centres and arcs of one route;
* `stored_seed_cusp`: the target variables of the substitution serve as common variables, with
  the seed variable at the image of the cusp root (`cusp_root`: same root order).

The price is chosen before the labels, the action of the group on them and the label
permutations, which vary with the replicas (`MovingGates.stored_gate_subst_zero_allLabels`,
`TateSeeds.stored_seed_allLabels`). The pole allowance, the slopes and the offset envelope are
those of the single statements. Only the price `f` is replaced by a common upper bound.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith Filter
open CompositeHeights (Airy Fare totalCharge_nonneg Wage)
open MarkedCharts MovingGates TateSeeds

local instance : IsDirectedOrder Fare :=
  ⟨fun a b => ⟨a + b, le_add_of_nonneg_right (totalCharge_nonneg _),
    le_add_of_nonneg_left (totalCharge_nonneg _)⟩⟩

local instance : Nonempty Fare := ⟨0⟩

/-- Finitely many prices have a common upper bound. -/
theorem exists_fare_ge {ι : Type} [Finite ι] (f : ι → Fare) : ∃ F : Fare, ∀ i, f i ≤ F :=
  (eventually_all.mpr fun i => eventually_ge_atTop (f i)).exists

section Budget

variable {K : Type} [Field K] [NumberField K] {J : Type} [DecidableEq J] {e : J → ℕ+} {j₀ : J}

/-- More pole allowance, larger budget. -/
theorem paid_mono (f : Wage K) {m m' : ℕ} (h : m ≤ m') : paid f e j₀ m ≤ paid f e j₀ m' :=
  ⟨pin_mono e j₀ h, le_rfl, le_rfl⟩

/-- More pole allowance, larger budget, keeping the zero slopes. -/
theorem paidZero_mono (f : Wage K) (T : Option Nat.Primes → Finset J) {m m' : ℕ} (h : m ≤ m') :
    paidZero f e j₀ m T ≤ paidZero f e j₀ m' T :=
  ⟨pin_mono e j₀ h, le_rfl, le_rfl⟩

end Budget

section Gate

variable {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
  {s : Subst J J' qbar} {S : Bottom} {M : MarkedChart S} {n : ℕ} {e : J → ℕ+} {e' : J' → ℕ+}
  {j₀ : J} {w : Ink J} {w' : Ink J'} {ι : Type} [Finite ι]
  {γ : ι → Fin (n + 1) → (M.F.A →+* Puiseux J qbar)}

/-- **One budget for finitely many substituted moving gates.** As
`MovingGates.stored_gate_subst_zero_allLabels`, for a finite family of marking families `γ t`:
one price `f`, chosen before the labels and independent of `D` and of `t`, serves all of them,
for every label type `L`, every action `ρ` and all label permutations `shear t`. -/
theorem stored_gate_subst_zero_uniform (hγ : ∀ t, Lights w e j₀ (γ t))
    (hs : s.Fits e e' j₀ w w') (C₁ : ℕ) (T : Option Nat.Primes → Finset J')
    (hz : ∀ v : Emb qbar, ∀ j ∈ T v.base, w'.h v j = 0) (h₀ : ∀ p, s.ι j₀ ∉ T p) :
    ∃ f : Fare, ∀ {L : Type} [Fintype L] [DecidableEq L] (ρ : M.G → Equiv.Perm L)
      (shear : ι → Fin (n + 1) → Equiv.Perm L) (D : ℕ) {K : Type} [Field K] [NumberField K]
      (φ : K →+* qbar), (∀ t i y j, (γ t i y).coeff j ∈ Set.range φ) →
      (∀ j ∈ s.moved, ∀ a, (s.U j).coeff a ∈ Set.range φ) →
      ∀ (b : Option Nat.Primes → ℝ) (nn : ∀ p, 0 ≤ b p) (sm : Summable b),
        (∀ v : Emb qbar, f.2 v ≤ b v.base) → ∀ t,
        Stored φ
          (paidZero (mint w' φ b nn sm) e' (s.ι j₀) (2 * (30 * n * ((C₁ + 1) * D)) + f.1) T)
          (gate HahnSeries.C ρ D (C₁ * D) (shear t)
            fun i => substMarking s (γ t i) ((hγ t i).2.rooted s hs.kept)) := by
  choose f hf using fun t => stored_gate_subst_zero_allLabels (hγ t) hs C₁ T hz h₀
  obtain ⟨F, hF⟩ := exists_fare_ge f
  refine ⟨F, fun {L} _ _ ρ shear D K _ _ φ hφ hU b nn sm top t => ?_⟩
  exact (hf t ρ (shear t) D φ (hφ t) hU b nn sm fun v => ((hF t).2 v).trans (top v)).up
    (paidZero_mono _ T (Nat.add_le_add_left (hF t).1 _))

end Gate

section Seed

variable {S : Bottom}

/-- **One budget for the seed gates of finitely many markings.** As
`TateSeeds.stored_seed_allLabels`, for a finite family `γ` of markings along the centres and arcs
of `r`: one price `f`, chosen before the labels and independent of `D` and of the marking, serves
the seed gates of the routes `r.withShear (shear t)` for every label type `L`, every action `ρ`
and all label permutations `shear t`. -/
theorem stored_seed_uniform [DecidableEq S.A] (U : Coords S) (r : Route S Unit) :
    ∃ (K : ℝ) (T : Finset S.A), 1 ≤ K ∧ ∀ M : MarkedChart S, r.Fit M →
      ∃ w : Ink Unit,
        (∀ v, w.s v = K * (start T M.q v + ∑ i, chord S.C (r.centre i) M.q v +
          fee v ((Nat.card M.G : qbar)⁻¹) + wild v.base M.e + CompositeHeights.arcSlope r.arc v)) ∧
        (∀ v j, w.h v j = w.s v) ∧
        ∀ {ι : Type} [Finite ι] (γ : ι → r.Markings M U) (C₁ : ℕ),
          ∃ (hγ : ∀ t i y, (γ t i).1 y ∈ (fibre U).Rooted) (f : Fare),
          ∀ {L : Type} [Fintype L] [DecidableEq L] (ρ : M.G → Equiv.Perm L)
            (shear : ι → Fin (r.n + 1) → Equiv.Perm L) (D : ℕ) {K' : Type} [Field K']
            [NumberField K'] (φ : K' →+* qbar),
            (∀ t i y j, ((γ t i).1 y).coeff j ∈ Set.range φ) →
            ∀ (b : Option Nat.Primes → ℝ) (nn : ∀ p, 0 ≤ b p) (sm : Summable b),
              (∀ v : Emb qbar, f.2 v ≤ b v.base) → ∀ t,
              Stored φ
                (paid (mint w φ b nn sm) (fun _ => M.e) () (2 * (30 * r.n * ((C₁ + 1) * D)) + f.1))
                (seedGate ρ D (C₁ * D) (r.withShear (shear t)) (γ t) (hγ t)) := by
  obtain ⟨K, T, hK, H⟩ := stored_seed_allLabels U r
  refine ⟨K, T, hK, fun M fit => ?_⟩
  obtain ⟨w, hs, hh, hst⟩ := H M fit
  refine ⟨w, hs, hh, fun {ι} _ γ C₁ => ?_⟩
  choose hγ f hf using fun t => hst (γ t) C₁
  obtain ⟨F, hF⟩ := exists_fare_ge f
  refine ⟨hγ, F, fun {L} _ _ ρ shear D K' _ _ φ hφ b nn sm top t => ?_⟩
  exact (hf t ρ (shear t) D φ (hφ t) b nn sm fun v => ((hF t).2 v).trans (top v)).up
    (paid_mono _ (Nat.add_le_add_left (hF t).1 _))

/-! ### The common variables -/

variable {U : Coords S} {M : MarkedChart S} {J' : Type} [Fintype J']
  {s : Subst U.Var J' qbar} {e' : J' → ℕ+} {w : Ink U.Var} {w' : Ink J'}

variable (s) in
/-- The seed variable placed at the image of the cusp root under the substitution. -/
def cuspEmb : Unit ↪ J' := ⟨fun _ => s.ι none, fun _ _ _ => rfl⟩

/-- A substitution that fits keeps the cusp root with its root order `e`. -/
theorem cusp_root (hs : s.Fits (rootOrders M U) e' none w w') : e' (cuspEmb s ()) = M.e :=
  hs.root_kept none hs.kept

/-- **The seed gate in the variables of the substituted moving gate.** The target variables
`J'` of the substitution are common variables for the moving gate and the seed gate: the seed
variable goes to the image of the cusp root, which has the same root order. -/
theorem stored_seed_cusp (hs : s.Fits (rootOrders M U) e' none w w') {X : Type} [Fintype X]
    [DecidableEq X] {K : Type} [Field K] [NumberField K] {φ : K →+* qbar}
    {t : GrowthBudget K fun _ : Unit => M.e} {g : Air Unit qbar X} (h : Stored φ t g) :
    Stored φ (t.rename (cuspEmb s) e') (renameGate (cuspEmb s) g) :=
  stored_seed_rename (cuspEmb s) (cusp_root hs) h

end Seed

end
end SectionConjecture.LogBound.FullRows
