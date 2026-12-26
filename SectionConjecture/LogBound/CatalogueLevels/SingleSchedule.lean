import SectionConjecture.LogBound.CatalogueLevels.WidenLeaf
import SectionConjecture.LogBound.JointInputs.EmptyNet

/-!
# A single comparison on each arithmetic schedule

Theorem 19.1, §23.8 (trsync.tex 100–164, errata A-1, A-6), `Proof-Schedule` §§1, 4–5.
Once a schedule has actual measured displays on all sufficiently late successful replicas
at almost every scale, the same measurements serve every auxiliary grid. The scale event,
population and estimates are all for that particular schedule.
-/

namespace SectionConjecture.LogBound.CatalogueLevels

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists JointInputs RetainedTests
open CalibratedSides ThermalSamples MeasuredFlags

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t : ℕ}

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {d : ℕ} {R : Roof qbar Set.univ}

local instance singleScheduleSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance singleScheduleDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance singleScheduleArena : Arena.Facts := Arena.Facts.holds

/-- The common data of Lemma 17.1 and Theorem 19.1 on one free outer ultrafilter.
The presentation uses the original scale labels. The estimate `late` at the original
tolerance is required only at successful replicas of the selected outcome. -/
structure ScheduleLeaf (F : Realization.Bands) (ε : ℝ) (R₀ t₀ : ℕ) (δ : ℝ) where
  L : Ultrafilter ℕ
  free : L.toFilter ≤ atTop
  K : Wires F ε (2 * f.π.a) d (Register.schedule u r.round).scale
  fits : K.Fits (Register.retained u r.round).k L.toFilter
  Γ : ℕ → Type
  [finΓ : ∀ i, Fintype (Γ i)]
  ω : Population Γ
  Gd : ∀ i, Set (Γ i)
  xd : ∀ i, Γ i → MeasuredFlags.Reference (2 * f.π.a) d → ℝ
  β : ℝ
  Bc : ℝ
  εm : ℝ
  regular : (SignalReadings.lifts
      (fun i => (K.P ((Register.schedule u r.round).scale i)).presentation (F.common.levels ε)
        (DigitBlocks.origin (2 * f.π.a) d))
      (Register.schedule u r.round).scale (t₀ : ℝ) ω Gd xd).Regular L.toFilter
  table : Tables K (SignalReadings.lifts
      (fun i => (K.P ((Register.schedule u r.round).scale i)).presentation (F.common.levels ε)
        (DigitBlocks.origin (2 * f.π.a) d))
      (Register.schedule u r.round).scale (t₀ : ℝ) ω Gd xd) r.window.toBand
    (Register.retained u r.round).k (Register.retained u r.round).depth R₀ t₀ L.toFilter
  late : ∀ᶠ i in L.toFilter, ∀ᶠ m in atTop, (u.result (i + 2)).success m →
    Simultaneous.GoodLeaf (place := place) u
      (fun i => (K.P ((Register.schedule u r.round).scale i)).presentation (F.common.levels ε)
        (DigitBlocks.origin (2 * f.π.a) d)) t₀ ω Gd xd (δ / 100) β Bc εm i m

attribute [local instance] ScheduleLeaf.finΓ

variable {u} {F : Realization.Bands} {ε δ : ℝ} {R₀ t₀ N l₀ : ℕ}

/-- Reuse the measured displays of one schedule for every grid and amplitude. The
auxiliary tests can be empty since success alone on the specified tail already supplies
all the required comparisons on the original charged list. -/
theorem ScheduleLeaf.onGridLeaf (e : ScheduleLeaf u F ε R₀ t₀ δ) (V : ThermalSamples.Series u) :
    OnGridLeaf u F ε R₀ t₀ N l₀ δ V := by
  intro v
  refine ⟨e.L, e.free, fun g b => ⟨0, le_rfl, 0, 0, 0, fun M _ _ => ?_⟩⟩
  let T : b.ListAt 0 0 :=
    { Γ := fun _ => Empty
      loc := fun _ i => i.elim
      values := fun _ i => i.elim
      ok := fun _ _ => True
      fixed := fun _ => .of_forall fun _ => trivial }
  refine ⟨T, fun _ => ⟨GridInputs.cap, 0, 0, 0⟩, fun A _ _ _ => ⟨?_⟩⟩
  refine ⟨e.K, e.fits, e.Γ, e.ω, e.Gd, e.xd, e.β, e.Bc, e.εm,
    e.regular, e.table, fun _ η hη => ?_⟩
  refine ⟨ScheduleFields.Frame.Budget.Net.empty M 0, fun _ i => ∀ᶠ m in atTop,
    (u.result (i + 2)).success m →
      Simultaneous.GoodLeaf (place := place) u
        (fun i => (e.K.P ((Register.schedule u r.round).scale i)).presentation (F.common.levels ε)
          (DigitBlocks.origin (2 * f.π.a) d)) t₀ e.ω e.Gd e.xd (δ / 100) e.β e.Bc e.εm i m,
    fun _ => e.late, fun s hs _ _ => ⟨0, ?_⟩⟩
  filter_upwards [hs.retained 0 0 le_rfl] with m hm he
  obtain ⟨D, hd⟩ := hm he.2.2.1
  exact ⟨D.widen (le_add_of_nonneg_right hη.le), hd⟩

end
end SectionConjecture.LogBound.CatalogueLevels
