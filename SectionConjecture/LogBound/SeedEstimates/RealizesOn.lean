import SectionConjecture.LogBound.SeedEstimates.MarkedPullback
import SectionConjecture.LogBound.SeedEstimates.OrdinaryCategory

/-!
# Realization on every later refinement

For step 4 of #2721, trperiod 1129–1155. Refining the desk preserves
the exact generic flag and rational weight witness. Only the admissibility
condition on the input occurrences has to be stable under refinement.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Filter
open scoped LaurentSeries

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {I : Type} [DecidableEq I] [Fintype I]

/-- Each admissible occurrence remains admissible after refinement. -/
def Inputs.Stable (ok : Inputs P) : Prop :=
  ∀ {D E : Subtype P} (i : D ≤ E) {s : Input D.1.A (EmbeddingReturn D.1)}, ok D s →
    ok E (s.pullMarked (Desk.arrow (show D.1 ≤ E.1 from i)))

/-- A witness of `Realizes` on the specified desk. -/
def RealizesOn (ok : Inputs P) (X : Object P I) (F : ModuleFlag K⸨X⸩ I) (D : Subtype P) : Prop :=
  F.Good ∧ ∃ (h : X.D ≤ D)
    (Y : ∀ (L : Type) [Field L], (D.1.A →+* L) → ModuleFlag L⸨X⸩ I)
    (d : Plan (fun p : EmbeddingReturn D.1 => D.1.eval p.y) (FI.of I)
      (fun p => p.shot (X.atDesk h)) Y) (W : ModuleFlag ℚ I),
    Y K D.1.val = F ∧ d.Strict W ∧ ∀ s ∈ d.inputs, ok D s

variable {ok : Inputs P} {X : Object P I} {F : ModuleFlag K⸨X⸩ I} {D E : Subtype P}

theorem RealizesOn.realizes (h : RealizesOn ok X F D) : Realizes ok X F := by
  obtain ⟨g, h⟩ := h
  exact ⟨g, D, h⟩

/-- Pass every input and every marked arrow to one and the same desk. -/
theorem RealizesOn.mono (h : RealizesOn ok X F D) (stable : ok.Stable) (i : D ≤ E) :
    RealizesOn ok X F E := by
  obtain ⟨good, a, Y, d, W, e, strict, hs⟩ := h
  have j : D.1 ≤ E.1 := i
  let f := Desk.arrow j
  refine ⟨good, a.trans i, (fun L _ ψ => Y L (ψ.comp f.ψ)), ?_⟩
  rw [X.atDesk_trans a i]
  have shots : (fun p : EmbeddingReturn E.1 => p.shot ((X.atDesk a).pull f)) =
      (fun p => (p.pass f).shot (X.atDesk a)) :=
    funext fun p => (p.pass_shot f _).symm
  rw [shots]
  refine ⟨d.pullMarked f, W, ?_, strict.pullMarked f, ?_⟩
  · change Y K (E.1.val.comp (Desk.arrow j).ψ) = F
    rw [Desk.val_comp]
    exact e
  · intro s h
    rw [Plan.inputs_pullMarked, List.mem_map] at h
    obtain ⟨t, ht, rfl⟩ := h
    exact stable i (hs t ht)

/-- A realized generic flag is realized on every sufficiently small open. -/
theorem Realizes.eventually (h : Realizes ok X F) (stable : ok.Stable) :
    ∀ᶠ D in atTop, RealizesOn ok X F D := by
  obtain ⟨g, D, h⟩ := h
  have a : RealizesOn ok X F D := ⟨g, h⟩
  exact (eventually_ge_atTop D).mono fun _ i => a.mono stable i

theorem realizes_of_eventually [IsDirectedOrder (Subtype P)]
    (h : ∀ᶠ D in atTop, RealizesOn ok X F D) : Realizes ok X F := by
  have : Nonempty (Subtype P) := ⟨X.D⟩
  obtain ⟨_, h⟩ := h.exists
  exact h.realizes

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
