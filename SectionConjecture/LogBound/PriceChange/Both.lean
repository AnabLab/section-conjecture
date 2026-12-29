import SectionConjecture.LogBound.PriceChange.Registers
import SectionConjecture.LogBound.PriceChange.Joint
import SectionConjecture.LogBound.LeafLinks.Inputs

/-!
# Template charts of the retained physical sample

Trmean 53–58 and trwindow 209–221. The moving leaves remain those of
the issued sample. Use its supported companion for the template estimate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open scoped Grid Alphabet

local instance bothSky : InterpolationSystem := recovery.sky

open SeedEstimates LeafLinks PeriodBounds.ExactCosts Arith

variable [OriginalSpaceLaws] [Arena.Facts] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [laws : Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} (v : Paired a I w η J ε e)
    (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))

open PriceBounds FinitePanels BoundaryCosts.Physical LeafPlacement
open SurfaceEnergy.JetCost JointPlan Flags ProductDisks

variable {r n : ℕ} (cal : WindowCalendar w k e)
    {b : (fest I (melodies k η)).Cast} (hb : b.n = r + 3)
    (φ : Phases n) {m : Menu} (h : v.moving.prep.meal.menu = m)
    (D : (v.seed he inner).Disk b)

local notation "mark" => SamplingData.sample (Paired.sampling v he inner) cal r b hb φ

open LeafTemplates ArchProducts LeafGates

local notation "occ" => Slot (LeafPlacement.layout m)

variable {R : Type} {t C ζ : ℝ} {u : R → List ℝ}
    (hf : Fits (Sum.elim (sites k m) u) t)
    (E : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)

local notation "design₀" => padMoving (design hf E q hc K hz)

variable {R₀ : Roof qbar Set.univ} (d : ThermalSamples.Companion R₀ a)

local notation "send" => PriceChange.cell (W := a.c.pod.W) (p' := d.price) d.agree

include D in
/-- Digit witnesses for the actual sampled leaves, with the original
hall and the supported system in the same assertion. -/
theorem inputs (G : GHZ.System d.sample.c.pod.W)
    (DR : ∀ l, Fin (u l).length → ThermalReg (mark).v.F.W.thermalScale)
    (hR : ∀ l j, (DR l j).Warm)
    (πR : ∀ l i, (mark).v.X.post i ≃ ∀ j, DR l j i) :
    ∃ x : R → Hall (mark).v.F.C (mark).v.X,
      let src : occ ⊕ R → LeafColumns.Source (mark).v.F (mark).v.X := Sum.elim
        (fun l => LeafColumns.moving (c := a.c) (L := v.moving.K) (g := v.moving.gates)
          (rates v he inner b.n) (v.moving.mesh.modulus (retained a) v.move.field)
          (atSlot v.moving.prep.meal (same v.moving.prep.meal h) l))
        (fun j => LeafColumns.Source.fixed (x j))
      ∀ l, ∃ (A : Fin ((design₀).g l) → ThermalReg (mark).v.F.W.thermalScale)
        (_cf : ∀ j i, GHZ.Config (A j i)) (π : ∀ i, (mark).v.X.post i ≃ ∀ j, A j i),
        (∀ j, (A j).Warm) ∧
          send (src l).x.toCell =
            run (MatrixIso.perm (X := row A) (Y := (mark).v.X.post) fun i => (π i).symm)
              (templates G A fun j => ((design₀).θ l j : ℝ) * t) := by
  choose x hx using fun l => reference_register (X := (mark).v.X) laws.out G
    d.step d.agree
    (DR l) (hR l) (πR l) (fun j => ((design₀).θ (.inr l) j : ℝ) * t)
    (fun j => mul_nonneg ((design₀).θ (.inr l) j).2.1 hf.1.le)
  refine ⟨x, ?_⟩
  intro src
  rintro (l | l)
  · have hw := sample_warm (Paired.sampling v he inner) cal r b hb φ D
    obtain ⟨A, cf, π, hA, hπ⟩ := moving_register (X := (mark).v.X) laws.out
      d.laws.out G d.step d.agree hw
      (show ∀ t ∈ sites k m l, 0 ≤ t from widths_nonneg (by linarith [a.c.large]) _)
      (moving_display (a := a) (I := I) (s := v.seed he inner) (b := b) h l)
    refine ⟨A, cf, π, hA, ?_⟩
    rw [← funext (padMoving_raw hf E q hc K hz l)] at hπ
    exact hπ
  · exact ⟨DR l, fun j i => Classical.choice ((hR l j).dyadic.nonempty_config i),
      πR l, hR l, hx l⟩

end
end SectionConjecture.LogBound.PriceChange
