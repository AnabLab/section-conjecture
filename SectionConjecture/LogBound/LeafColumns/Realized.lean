import SectionConjecture.LogBound.LeafColumns.Array
import SectionConjecture.LogBound.LeafGates.Sample

/-!
# The sampled moving tree at the exact input

Trwindow 209–221, trcal 153–189, and Proof-NativePanel §4.
The whole moving letter before applying its gate lives in the unpadded
hall. Choose the unused tray slots at the origin. This gives the actual
target after placing the column, simultaneously for every angle.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafColumns

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky

open SeedEstimates

variable [OriginalSpaceLaws] [Arena.Facts] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} (v : Paired a I w η J ε e)
    (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))

open PriceBounds FinitePanels BoundaryCosts.Physical LeafPlacement
open SurfaceEnergy.JetCost JointPlan Flags ProductDisks

variable {r n : ℕ} (cal : WindowCalendar w k e)
    {b : (fest I (melodies k η)).Cast} (hb : b.n = r + 3)
    (φ : Phases n) {W : Rope Unit Unit} (h : layout v.moving.prep.meal = W)
    (z : UnitAddTorus (Fin n))

local notation "mark" => SamplingData.sample (Paired.sampling v he inner) cal r b hb φ

open LeafGates

/-- At every angle the moving tree equals the boundary function of
the chart. Use the actual sampled array as the finite operand. The
comparison also fixes the phase function for every reference. -/
theorem physical {R : Type} (x : R → Hall (mark).v.F.C (mark).v.X)
    (D : (v.seed he inner).Disk b) (q : Factors ((mark).chart D)) :
    let src : Slot W ⊕ R → LeafColumns.Source (mark).v.F (mark).v.X := Sum.elim
      (fun l => LeafColumns.moving (c := a.c) (L := v.moving.K) (g := v.moving.gates)
        (rates v he inner b.n) (v.moving.mesh.modulus (retained a) v.move.field)
        (atSlot v.moving.prep.meal h l)) (fun j => LeafColumns.Source.fixed (x j))
    let θ := fun u : Circle => angles (mark).u (mark).j (z, u)
    let f := LeafColumns.phase (c := (mark).chart D) src θ q.t
    q.x = LeafColumns.array (c := (mark).chart D) src θ z (LeafPlacement.left W R) q.t →
      Nonempty (q.TreeSamples z (LeafPlacement.left W R) f) ∧
      (∀ u, (LeafPlacement.left W R).value (fun l => f l u) = ((mark).chart D).f z u) ∧
      (mark).v.s.bends q.t q.x = ((mark).chart D).A z := by
  intro src θ f hx
  have hs : Continuous θ :=
    (continuous_angles φ.u φ.j φ.shift).comp (continuous_const.prodMk continuous_id)
  let S := LeafColumns.samples (c := (mark).chart D) src θ z (LeafPlacement.left W R) q hs hx
  have hm (l : Slot W) (u : Circle) : f (.inl l) u = LeafPlacement.ideal (mark) h z l u := by
    unfold f LeafColumns.phase
    rw [column_place]
    rfl
  have ht (u : Circle) :
      (LeafPlacement.left W R).value (fun l => f l u) = ((mark).chart D).f z u := by
    rw [LeafPlacement.left, PlacementMean.blocks]
    exact (congrArg (LeafPlacement.tree W).value (funext fun l => hm l u)).trans
      (LeafPlacement.target (mark) h z u)
  exact ⟨⟨S⟩, ht, q.bends_eq_of_array z (S.exact_array ht)⟩

end
end SectionConjecture.LogBound.LeafColumns
