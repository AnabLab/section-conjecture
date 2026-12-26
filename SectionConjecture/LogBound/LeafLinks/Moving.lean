import SectionConjecture.LogBound.LeafLinks.Register
import SectionConjecture.LogBound.LeafLinks.Dyadic
import SectionConjecture.LogBound.LeafLinks.Design
import SectionConjecture.LogBound.LeafLinks.Sampled

/-!
# Moving templates on the issued register

Trmean.tex 53–58, trwindow.tex 209–221. Choose the temperature
and counts on the menu, and obtain the individual charts on
every realization.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Construction BoundaryCosts Schanuel.ThermalPrice
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky

open PriceBounds Physical LeafPlacement LeafTemplates
open SurfaceEnergy.JetCost JointPlan Flags ProductDisks
open ArchProducts

variable [OriginalSpaceLaws] {k η ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [laws : Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} {s : Seeds I (melodies k η) w ε}
    {n r : ℕ} (p : SamplingData (a := a) s e) (v : WindowCalendar w k e)
    {b : (fest I (melodies k η)).Cast} (hb : b.n = r + 3) (φ : Phases n)
    {m : Menu} (h : s.d.meal.menu = m) (D : s.Disk b)

local notation "mark" => SamplingData.sample p v r b hb φ
local notation "occ" => Slot (LeafPlacement.layout m)

/-- On the moving register alone, the widths of the physical
leaf are those at the very same occurrence in the menu. -/
theorem moving_display (l : occ) :
    Displays (before ((fest I (melodies k η)).K b.n) a.c.fuel.C (atSlot s.d.meal (same s.d.meal h) l))
      (sites k m l) := by
  have hw (Y : Type) [PeriodBounds.Alphabet Y] :
      ((((fest I (melodies k η)).K b.n).row Y).safe a.c.fuel.C.mood).Warm := a.c.fuel.warm_page b.n Y
  have hx := (LeafTemplates.seed ((fest I (melodies k η)).K b.n) a.c.fuel.C hw (atSlot s.d.meal (same s.d.meal h) l)).finish
  rw [form s.d.meal h l] at hx
  exact hx

variable {R : Type} {t C ζ : ℝ} {u : R → List ℝ}
    (hf : Fits (Sum.elim (sites k m) u) t)
    (E : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)

local notation "design₀" => padMoving (design hf E q hc K hz)

include D in
/-- All pre-gate template data of a moving occurrence. The
temperature and the digit count come from the common design,
and the coordinates are chosen only on the actual board. -/
theorem moving (G : GHZ.System (mark).v.F.W) (hs : a.c.pod.b.step = a.c.pod.b.eps)
    (l : occ) :
    ∃ (A : Fin ((design₀).g (.inl l)) → ThermalReg (mark).v.F.W.thermalScale)
      (_cf : ∀ j i, GHZ.Config (A j i)) (π : ∀ i, (mark).v.X.post i ≃ ∀ j, A j i),
      (∀ j, (A j).Warm) ∧
        (before ((fest I (melodies k η)).K b.n) a.c.fuel.C (atSlot s.d.meal (same s.d.meal h) l)).toCell =
          run (MatrixIso.perm (X := row A) (Y := (mark).v.X.post) fun i => (π i).symm)
            (templates G A fun j => ((design₀).θ (.inl l) j : ℝ) * t) := by
  have hx := sample_warm p v r b hb φ D
  obtain ⟨A, cf, π, hA, he⟩ := LeafLinks.realize (X := (mark).v.X) laws.out G hs hx
    (show ∀ t ∈ sites k m l, 0 ≤ t from widths_nonneg (by linarith [a.c.large]) _)
    (moving_display (a := a) (I := I) (s := s) (b := b) h l)
  refine ⟨A, cf, π, hA, ?_⟩
  rw [← funext (padMoving_raw hf E q hc K hz l)] at he
  exact he

end
end SectionConjecture.LogBound.LeafLinks
