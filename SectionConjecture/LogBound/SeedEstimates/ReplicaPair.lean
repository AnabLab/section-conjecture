import SectionConjecture.LogBound.SeedEstimates.ReplicaRate
import SectionConjecture.LogBound.SeedEstimates.RoutePair
import SectionConjecture.LogBound.SeedEstimates.StepSchedule

/-!
# Paired evaluations with one bound for the entire family

Bound the recipe depths of all gates before choosing the script or
the replica. At each sufficiently late index the same paired unit
accounts for both evaluations of the whole script.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds CompositeHeights
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter Puiseux MarkedCharts MovingGates ArchTransfer
open scoped Grid Alphabet Matrix.Norms.L2Operator

variable {k η : ℝ} {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (r : Family ι p ℓ σ) (g : ∀ z, (r z).Slice) (a : ThermalData k)

local notation "idC" => RingHom.id ℂ

private theorem leaf (room : ∀ z, (r z).Room)
    {H D s K : ℝ} {i n l : ℕ} {θ φ : Spin}
    (height : ∀ z, 1 + (r z).r.n + 1 + 8 ≤ l)
    (h : ∀ z, (r z).StepBound H D s K (TensorBand.tone k η n i) θ φ)
    (X : Reg ℕ) (A : Fleet Bool ℂ X) (ha : Letter r g k η n X A) :
    Paired (pairedLeaves H D s K) l (ℓ.port idC θ) (ℓ.port idC φ) (A i) := by
  cases ha with
  | wire z =>
    obtain ⟨U,u,h₁,h₂⟩ := (r z).paired_gate (g z) ((r z).wet_of_room (room z))
      (h z) (TensorBand.span n) i
    exact ⟨U,u.mono (height z),h₁,h₂⟩

/-- The exponent and the depth overhead precede both accuracies. -/
theorem paired_schedule (hk : 1 < k) (he : 0 < η) (room : ∀ z, (r z).Room) :
    ∃ l : ℕ, ∃ H ≥ 0, ∀ s : ℝ, 0 < s → ∀ K : ℝ, ∃ δ > 0,
      ∀ n : ℕ, ∀ (X : Reg ℕ) (t : Script (Fleet Bool ℂ) X), t.All (Letter r g k η n) →
        ∀ u v : ℕ → Spin, (∀ᶠ i in a.c.pod.b.U, dist (u i) (v i) ≤ δ) →
        ∀ᶠ i in a.c.pod.b.U,
          let D := signal k n / a.c.pod.b.t i
          1 ≤ D ∧ ∃ U : GL (X i) (ℂ × ℂ),
            Splice (pairedLeaves H D s K) (l + t.depth) U ∧
            U⁻¹.val.map (RingHom.fst ℂ ℂ) = (t.eval (ℓ.play a.c.pod.b idC u)).back i ∧
            U.val.map (RingHom.snd ℂ ℂ) = (t.eval (ℓ.play a.c.pod.b idC v)).mat i := by
  obtain ⟨l,hl⟩ := (Set.finite_range (fun z => 1 + (r z).r.n + 1 + 8)).bddAbove
  obtain ⟨H,hH,h⟩ := step_schedule r a hk he room
  refine ⟨l,H,hH,fun s hs K => ?_⟩
  obtain ⟨δ,hδ,step⟩ := h s hs K
  refine ⟨δ,hδ,fun n X t ht u v near => ?_⟩
  have action := paired_action (uniform_rate r g a hk he room) t ht u v l
    (fun i => pairedLeaves H (signal k n / a.c.pod.b.t i) s K) (by
      intro Y b hb
      filter_upwards [step n,near] with i good hi
      exact leaf r g room (fun z => hl (Set.mem_range_self z))
        (fun z => good.2 z _ _ hi) Y b hb)
  filter_upwards [step n,action] with i good hact
  exact ⟨good.1,hact⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
