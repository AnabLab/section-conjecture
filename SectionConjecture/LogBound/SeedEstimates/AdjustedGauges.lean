import SectionConjecture.LogBound.JointPlan.Centres.AdjustedDisplay
import SectionConjecture.LogBound.SeedEstimates.DisplayGauges

/-!
# The two gauge comparisons in the adjusted marking

For #2720 and #3672, doubt 5. Use the cut equalities from the marked
restriction to supply the adapted matrix and recover the unshifted
half weights. The root match in the initial adjusted coordinates
is still an input.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard Grid PadCalculus FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation hiding ht
open ScalarCopy.Labels (columns)
open JointPlan.Centres.ClearedLattice

variable {m : FI}

local notation "J" => Ix.E (columns m)

set_option maxHeartbeats 400000 in
/-- The adjusted basis carries the root weights to the displayed weights.
The comparisons in both directions and the markers use the very same
unimodular matrix and the same ordering of the columns. -/
theorem adjusted_display_gauges {S Q V L : Type} [AddCommGroup S] [AddCommGroup Q]
    [AddCommGroup V] (i : S →ₗ[ℤ] (L → ℚ)) (hi : Function.Injective i)
    (full : Submodule.span ℚ (Set.range i) = ⊤) (p : S →ₗ[ℤ] Q) (f : p.ker →ₗ[ℤ] V)
    {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (a b : Module.Basis m.α ℤ (model p f d n)) (R : ℕ) (W : ModuleFlag ℚ L)
    (w : m.α → ℝ) (hw : ∀ j, ∃ z : ℤ, w j = R + (z : ℝ) / 2)
    (adapt : ∀ t : ℝ,
      ((((W (-⌊2 * (t - R)⌋)).restrictScalars ℤ).comap i).comap
        (model p f d n).subtype).map b.equivFun.toLinearMap =
          Submodule.pi {j | t < w j} ⊥) :
    let C := displayColumns (i.comp (model p f d n).subtype) a
    let g := displayChange a b
    Function.Bijective C.mulVec ∧
    ∃ wt : m.α → ℤ, (∀ j, w j = R + (wt j : ℝ) / 2) ∧
      (W.comap C).map (g.val.map (Int.castRingHom ℚ)) = std (-wt) ∧
      ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [Fintype J] [DecidableEq J] {I : Type}
        [Fintype I] [DecidableEq I] {k : ★ℝ} (j : m.α ≃ J) (e : m.α ≃ I), Coordinates m j →
        ∀ D : GL I (★ℝ), Huge k →
          Matches (Subpower k) (rootK k) ((W.comap C).map (basisMap ℚ e)) D →
        let u := toTable (m := m) g (j.symm.trans e).symm
        let v := fromTable (m := m) g (j.symm.trans e).symm
        let μ := fun l => (wt (j.symm l) : ℝ) / 2
        ∃ H : GL J (★ℝ), ∃ E : Case J,
          ComparisonGauge (Subpower k) D H (u.map zReal) ∧
          ComparisonGauge (Subpower k) H D (v.map zReal) ∧
          Active.Markers k E μ ∧ GaugeClose (Subpower k) H E.D := by
  intro C g
  choose wt hwt using hw
  have eq : (W.comap C).map (g.val.map (Int.castRingHom ℚ)) = std (-wt) := by
    apply JointPlan.Centres.ClearedLattice.display_weight
      (i.comp (model p f d n).subtype) a b R W wt
    intro t
    simp only [← hwt]
    exact adapt t
  have inj : Function.Injective (i.comp (model p f d n).subtype) :=
    fun _ _ h => Subtype.ext (hi h)
  exact ⟨displayColumns_bijective (i.comp (model p f d n).subtype) inj
      (model_full i full p f hd hn) a, wt, hwt, eq,
    display_gauges (m := m) (W.comap C) wt g eq⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
