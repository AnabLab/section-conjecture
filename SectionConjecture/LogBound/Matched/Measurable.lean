import SectionConjecture.LogBound.Matched.Expansion

/-!
# Measurability of prices in the lifted field

Section 23.4 and [S], lines 6640–6797. Use the countable
sequence giving the generic phase to compute a measurable supremum.
-/

namespace SectionConjecture.LogBound.Matched

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Presentation Schanuel.ThermalPrice PeriodBounds Tensor
open VolumeComparison VolumeComparison.GaussNorm VolumeComparison.PriceSelection
open VolumeComparison.Puiseux PadicSchanuel.LocalWeights
open Filter Topology MeasureTheory

open scoped PeriodBounds.ExactCosts

/-- The ultrafilter limit in the generic evaluation is a countable
supremum. No measurability of general ultrafilter limits is needed. -/
theorem supremum {I X : Type} {u : Ultrafilter I} {s : Set X} {x : I → X}
    {f : X → ℝ} {r : ℝ} (h : Hit u s x f r) : r = ⨆ i, f (x i) := by
  have hb : ∀ i, f (x i) ≤ r := fun i => h.upper _ (h.mem i)
  have hn : Nonempty I := Filter.nonempty_of_neBot u.toFilter
  apply le_antisymm _ (ciSup_le hb)
  exact le_of_tendsto h.lim (.of_forall fun i =>
    le_ciSup (show BddAbove (Set.range (fun j => f (x j))) from
      ⟨r, Set.forall_mem_range.mpr hb⟩) i)

variable {Ω : Type 1} [MeasurableSpace Ω] {p : ℕ} [Fact p.Prime]
  {J K : Type} [Fintype J] [Field K] {t : ℝ}
local instance : MeasurableSpace ℂ_[p] := borel _
local instance : BorelSpace ℂ_[p] := ⟨rfl⟩

/-- The ordinary evaluation in the complete algebraic closure is
measurable, with sums totalized in the same way as in the lift. -/
theorem evaluation {σ : Ω → K →+* ℂ_[p]} {x : Ω → J → ℂ_[p]}
    (h : ∀ k, Measurable fun z => σ z k) (hx : Measurable x) (F : Puiseux J K) :
    Measurable fun z => eval (σ z) (x z) F := by
  unfold eval term mon
  fun_prop

variable {M : PortLayout} {Y : Finset ℝ} {Q C : Type}
  [Fintype Q] [Fintype C] [Nonempty C] (T : Test M Y Q C J K)

/-- Each ordinary phase gives a measurable price with all the
embedding, scalar and radius inputs varying. -/
theorem at_unit [Nonempty Q] (y : Y) (wind : J → ℕ) (a : J → ℂ_[p])
    {σ : Ω → K →+* ℂ_[p]} {P : Ω → NonarchimedeanPrice ℂ_[p] t}
    {w : Ω → C → ℂ_[p]} {x : Ω → J → ℂ_[p]}
    (hs : ∀ k, Measurable fun z => σ z k) (hP : Measurable P)
    (hw : Measurable w) (hx : Measurable x) (L : Layout Plane _) :
    Measurable fun z => (P z).ρ L
      (panel T y (σ z) (w z) (fun j => x z j * a j ^ wind j)) := by
  refine (NonarchimedeanPrice.continuous_ρ continuous_fst L continuous_snd).measurable.comp
    (hP.prodMk (Measurable.of_eval fun i => ?_))
  exact ((measurable_pi_apply _).comp hw).mul (evaluation hs
    (x := fun z j => x z j * a j ^ wind j) (by fun_prop) _)


variable [HasFullValueGroup]
  {I : Type} {u : Ultrafilter I} {seq : I → J → ℂ_[p]}
  {D : LocalUltralimit p u} {phase : J → SpreadDescent}

/-- Joint measurability of the row fee, then of its limit. -/
theorem seen (h : Ringlet seq D phase) (wind : J → ℕ) :
    Seen T seq D phase wind := by
  refine ⟨fun y => attained T h wind y, ?_⟩
  intro _ Ω inst t σ P w x hs hP hw hx arg
  have hm (b : ℝ) :
      Measurable fun z => T.fee (arg z) (D.ι ∘ w z) (D.lift.up (P z)) b := by
    unfold Test.fee
    cases isEmpty_or_nonempty Q with
    | inl hem =>
      have he : ¬ Nonempty (Q × M.port) := fun ⟨q⟩ => hem.false q.1
      simp only [water, dite_eq_right he]
      exact measurable_const
    | inr =>
      obtain ⟨y, hy⟩ := T.nonempty
      let L := berth (bands M Y C) (Q × M.port) b
      let f i z := (P z).ρ L
        (panel T ⟨y,hy⟩ (σ z) (w z) (fun j => x z j * seq i j ^ wind j))
      have hm : Measurable fun z => ⨆ i, f i z :=
        Measurable.iSup fun i => at_unit T ⟨y,hy⟩ wind (seq i) hs hP hw hx L
      simp_rw [water_eq]
      refine Measurable.sub (Measurable.log ?_) measurable_const
      convert hm using 1
      ext z
      have hu := supremum ((attained T h wind ⟨y,hy⟩ (σ z) (w z) (x z)).2 L (P z))
      exact hu
  refine ⟨hm, fun hn => measurable_of_tendsto_metrizable' atTop hm ?_⟩
  exact tendsto_pi_nhds.mpr fun z =>
    T.tends (arg z) _ _ (fun c => (map_ne_zero_iff _ D.ι.injective).mpr (hn z c))

omit [HasFullValueGroup] in
/-- Generic phase attainment and measurability for all the common
rows. The same pool may serve all the injections of variable sets. -/
theorem watch : Watch :=
  ⟨fun g slot hs => ringlet g slot hs, fun h => by
    intro _ _ _ _ _ _ _ _ _ T wind
    exact seen T h wind⟩


end
end SectionConjecture.LogBound.Matched
