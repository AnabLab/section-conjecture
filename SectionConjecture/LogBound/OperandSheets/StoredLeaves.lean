import SectionConjecture.LogBound.TorusLevels.HProgram

/-!
# The moving leaves of an H expansion are paid for by its budget

Doubt 4b in #3672, step 2 (P4); part of #2101 and #2130, rows F9/G9 at H of #2098. Statement by
logbound-helper-3.

trchoice 351–360 and §23.1 items 1–4, addendum item (W1). Every moving leaf of an expansion of
the H program (`OperandSheets.HExpansion`) is the point gate of a moving point leaf
(`FullRows.PointLeaf.moving`): the leaf gate of the moving gate of the substituted markings and of
the Tate seed gate. If these two gates are stored over the coefficient field of the expansion,
for budgets whose renamed merge lies below the budget of the expansion, and the root orders agree,
then the budget of the expansion carries every moving leaf. For the common expansion this is the
hypothesis `motion` of `HProgram.internal_fits`; for the arc expansion it is the motion part of
`Window.Paid` of the lead bank (`HExpansion.banks_motion`).

* `HExpansion.carries_leaves`: the statement.
* `MovingLeaf.stored_moving_gate`, `MovingLeaf.stored_seed_gate`: the hypotheses on the two
  gates, at one leaf, over every number field containing the coefficients
  (`MovingGates.stored_gate_subst_zero`, `TateSeeds.stored_seed`), when the jet lengths are
  `C₁ · D`.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.OperandSheets

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith
open CompositeHeights (Fare arcSlope)
open MarkedCharts MovingGates TateSeeds FullRows OperandLetters
open scoped Classical

namespace HExpansion

variable {D : Design} {h o n d : ℕ} [NeZero n] [NeZero d] {F : HFrame D h}
  (x : HExpansion F o n d)

/-- **The budget of an H expansion carries its moving leaves** (P4 of doubt 4b). At every window
`i` and letter `c`, let the moving gate and the seed gate of the moving leaf `x.leaf i c` be
stored over the coefficient field of `x` for the budgets `sM i c` (root orders `e' i c`) and
`sS i c` (root order `M.e` of the chart at the cusp root). If the root orders of the expansion
agree with these at the renamed variables, and the merged renamed budgets lie below the budget
`x.s`, then `x.s` carries the point gate over `K` of every moving leaf. -/
theorem carries_leaves {e' : ∀ i c, (x.leaf i c).J' → ℕ+}
    (sM : ∀ i c, GrowthBudget x.K (e' i c))
    (sS : ∀ i c, GrowthBudget x.K fun _ : Unit => (x.leaf i c).M.e)
    (hM : ∀ i c, Stored x.ι (sM i c)
      (MovingGates.gate HahnSeries.C (x.leaf i c).ρ (x.leaf i c).D (x.leaf i c).m
        (x.leaf i c).shear fun t =>
          substMarking (x.leaf i c).s ((x.leaf i c).γ t) ((x.leaf i c).hγ t)))
    (hS : ∀ i c, Stored x.ι (sS i c)
      (seedGate (x.leaf i c).ρS (x.leaf i c).DS (x.leaf i c).mS (x.leaf i c).r
        (x.leaf i c).γS (x.leaf i c).hγS))
    (heM : ∀ i c, x.e ∘ (x.leaf i c).ψM = e' i c)
    (heS : ∀ i c, x.e ((x.leaf i c).ψS ()) = (x.leaf i c).M.e)
    (hle : ∀ i c, ((sM i c).rename (x.leaf i c).ψM x.e).merge
      ((sS i c).rename (x.leaf i c).ψS x.e) ≤ x.s) :
    ∀ i c, x.s.Carries ((x.leaf i c).leaf.point x.js x.jc n d x.ι x.hζ) := by
  intro i c
  have hs := (PointLeaf.stored_moving (A := (x.leaf i c).Sp) (U := (x.leaf i c).U)
    (eM := (x.leaf i c).eM) (τ := (x.leaf i c).τ) (js := x.js) (jc := x.jc) (h := x.hζ)
    (heM i c) (heS i c) (hM i c) (hS i c)).up (hle i c)
  exact hs.carries

end HExpansion

namespace MovingLeaf

variable {n d : ℕ} {L P : Type} (l : MovingLeaf n d L P)

/-- **The moving gate of one leaf is stored** over every number field containing the
coefficients of its markings and of the series of its substitution, when the jets have length
`C₁ · D` (`MovingGates.stored_gate_subst_zero`). -/
theorem stored_moving_gate {e : l.J → ℕ+} {e' : l.J' → ℕ+} {j₀ : l.J} {w : Ink l.J}
    {w' : Ink l.J'} (hL : Lights w e j₀ l.γ) (hs : l.s.Fits e e' j₀ w w') (C₁ : ℕ)
    (hm : l.m = C₁ * l.D) (T : Option Nat.Primes → Finset l.J')
    (hz : ∀ v : Emb qbar, ∀ j ∈ T v.base, w'.h v j = 0) (h₀ : ∀ p, l.s.ι j₀ ∉ T p) :
    ∃ f : Fare, ∀ {K : Type} [Field K] [NumberField K] (ι : K →+* qbar),
      (∀ t y j, (l.γ t y).coeff j ∈ Set.range ι) →
      (∀ j ∈ l.s.moved, ∀ a, (l.s.U j).coeff a ∈ Set.range ι) →
      ∀ (b : Option Nat.Primes → ℝ) (nn : ∀ p, 0 ≤ b p) (sm : Summable b),
        (∀ v : Emb qbar, f.2 v ≤ b v.base) →
        Stored ι
          (paidZero (mint w' ι b nn sm) e' (l.s.ι j₀) (2 * (30 * l.k * ((C₁ + 1) * l.D)) + f.1) T)
          (MovingGates.gate HahnSeries.C l.ρ l.D l.m l.shear fun t =>
            substMarking l.s (l.γ t) (l.hγ t)) := by
  obtain ⟨f, hf⟩ := stored_gate_subst_zero (ρ := l.ρ) (shear := l.shear) hL hs C₁ T hz h₀
  refine ⟨f, fun {K} _ _ ι hc hU b nn sm top => ?_⟩
  rw [hm]
  exact hf l.D ι hc hU b nn sm top

/-- **The seed gate of one leaf is stored** over every number field containing the coefficients
of its seed markings, when the route fits the chart and the seed jets have length `C₁ · DS`
(`TateSeeds.stored_seed`). -/
theorem stored_seed_gate [DecidableEq l.S.A] (hfit : l.r.Fit l.M) (C₁ : ℕ)
    (hm : l.mS = C₁ * l.DS) :
    ∃ (w : Ink Unit) (f : Fare), ∀ {K : Type} [Field K] [NumberField K] (ι : K →+* qbar),
      (∀ t y j, ((l.γS t).1 y).coeff j ∈ Set.range ι) →
      ∀ (b : Option Nat.Primes → ℝ) (nn : ∀ p, 0 ≤ b p) (sm : Summable b),
        (∀ v : Emb qbar, f.2 v ≤ b v.base) →
        Stored ι
          (paid (mint w ι b nn sm) (fun _ => l.M.e) () (2 * (30 * l.r.n * ((C₁ + 1) * l.DS)) + f.1))
          (seedGate l.ρS l.DS l.mS l.r l.γS l.hγS) := by
  obtain ⟨_, _, _, H⟩ := stored_seed (L := l.LS) l.U l.r
  obtain ⟨w, _, _, H⟩ := H l.M hfit
  obtain ⟨_, f, hf⟩ := H l.ρS l.γS C₁
  refine ⟨w, f, fun {K} _ _ ι hc b nn sm top => ?_⟩
  rw [hm]
  exact hf l.DS ι hc b nn sm top

end MovingLeaf

end OperandSheets

end SectionConjecture.LogBound
