import SectionConjecture.LogBound.ProductDisks.Book
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.InnovationProof

/-!
# Realizing a finite diagram in a single tray

Appendix A (`eq:realucal`). Apply the density result of [M]
on finite products. Reuse the representative of a vertex wherever
it occurs and allow a prescribed set of slots to be retained.
-/

namespace SectionConjecture.LogBound.FinitePanels

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks

local instance : InterpolationSystem := recovery.sky

variable {ι : Type} {F : Pod ι} {c : Pitch F}
    {s v u : c.Stock} {X Y : Safe F.C.mood}

open Filter Topology
variable {J : Type*} [Finite J] {Z : J → Safe F.C.mood}

/-- Meet an open requirement on a finite list, on a common
tray containing all previously prescribed slots. -/
theorem stage (x : ∀ j, s.P (Z j)) (t₀ : s.Tray)
    {E : Set (∀ j, s.P (Z j))} (he : E ∈ 𝓝 x) :
    ∃ t : s.Tray, t₀ ≤ t ∧ ∃ a : ∀ j, Hall F.C (Z j ◇ t.reg),
      (fun j => s.place t (a j)) ∈ E := by
  obtain ⟨G, hG, ho, hx⟩ := mem_nhds_iff.mp he
  by_contra h
  refine (Whole.induction_pi F.C c.l (p := fun y => y ∉ G)
    ho.isClosed_compl ?_ x) hx
  intro t a ha
  obtain ⟨v, ht, h₀⟩ := exists_ge_ge t t₀
  refine h ⟨v, h₀, fun j => thru ht (a j), hG ?_⟩
  have eq : (fun j => s.place v (thru ht (a j))) = fun j => s.place t (a j) :=
    funext fun _ => place_thru _ _
  rwa [eq]

/-- The same representatives work against every old reference.
There is no price in the error for the number of tests. -/
theorem approximate (x : ∀ j, s.P (Z j)) (t₀ : s.Tray) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : s.Tray) (ht : t₀ ≤ t) (a : ∀ j, Hall F.C (Z j ◇ t.reg)), ∀ j,
      dist (s.place t (a j)) (x j) < ε ∧
      ∀ y : Hall F.C (Z j ◇ t₀.reg),
        |dist (a j) (thru ht y) - dist (x j) (s.place t₀ y)| < ε := by
  have he : ∀ᶠ y in 𝓝 x, ∀ j, dist (y j) (x j) < ε := by
    rw [Filter.eventually_all]
    intro j
    exact (continuous_apply j).continuousAt.eventually
      (Metric.ball_mem_nhds (x j) hε)
  obtain ⟨t, ht, a, ha⟩ := stage x t₀ he
  refine ⟨t, ht, a, fun j => ⟨ha j, fun y => ?_⟩⟩
  refine lt_of_le_of_lt ?_ (ha j)
  have e : dist (s.place t (a j)) (s.place t₀ y) = dist (a j) (thru ht y) := by
    rw [← place_thru ht y]
    exact (Whole.iso_place F.C c.l t).dist_eq _ _
  rw [← e]
  exact abs_dist_sub_le _ _ _

end
end SectionConjecture.LogBound.FinitePanels
