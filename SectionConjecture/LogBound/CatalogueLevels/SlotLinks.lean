import SectionConjecture.LogBound.BoundaryCosts.LinkedTargets
import SectionConjecture.LogBound.CatalogueLevels.MovingReading
import SectionConjecture.LogBound.CatalogueLevels.NearSplit

/-!
# Both charts at an issued position

Trcal 114–189, trrank 293–360 and trwindow 92–122. Install the link at
the raw marking using the marked moving disk and two chart changes.
The calibrated scalar at the split stays in the seed. The endpoint
comes from the scalar band on the original sheet.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists JointInputs RetainedTests
open MeasuredFlags OAI.AlgebraicGeometry.ZilberPink.Nonstandard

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

open Schanuel HodgeBounds HodgeBounds.DiagramBounds Schanuel.ThermalPrice
open Construction BoundaryCosts PriceBounds SeedEstimates SeedEstimates.ArchSlice
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky
local instance : GlobalRecentering := GlobalRecentering.holds
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  {u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule}

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric
  Wires.mainA Wires.mainB Wires.arcA Wires.arcB

open PassiveWindows ProductDisks

variable {N l₀ : ℕ} {Y : PhysicalLayer u N l₀}
  {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
  (q : (Register.retained u r.round).RetainedPair r.window.toBand Y.L ready a₁ s₁)
variable {W : MarkedWires.Systems} {width δ Bc : ℝ} {t₀ : ℕ}
  {frame : JointPlan.Frame W.shape (2 * f.π.a) d}
  (L : frame.LayerDistances (ThermalSamples.input u Y.V Y.free) Y.g
    width r.window.lambda₀ (fun i => (q.σ i : ℝ)) t₀)

local notation "tol" => allowance (δ / 100) Bc
open ProbeProducts Grid

variable {P : ℕ} {C A : ∀ i, frame.Γ i → LongBlocks W} {L q}
open ActiveRegister
attribute [local instance] MarkedWires.Family.first MarkedWires.Family.second

variable {i : ℕ}

local notation "input₀" => ThermalSamples.input u Y.V Y.free
local notation "sch₀" => Register.schedule u r.round
local notation "acc" => Book.accuracy (tol / 4 / 2) (5 * Request.count (2 * f.π.a) d)

variable (Y W width q P) in
/-- The two additive chart changes of one band. Only the moving
centre has to be estimated. The unsplit product and the scalar
endpoint will be read from these same chart changes. -/
abbrev BandCharts {F : Type} [Fintype F] {ι : F → Type} [∀ z, Finite (ι z)]
    {η J ε H : ℝ} {M : ℕ}
    (i : ℕ) (w : MarkedWires.Family W.shape (2 * f.π.a) d) (b : LongBlocks W)
    (v : letI := (Y.V i).c.fuel.regular
         letI := (Y.V i).laws
         ArchSlice.Paired (Y.V i) ι (Y.V i).c.fuel.ink z η J ε (q.σ i) H M)
    (ρ : ℝ) :=
  letI := (Y.V i).c.fuel.regular
  letI := (Y.V i).laws
  let levels := (W.shape.format width).levels r.window.lambda₀
  { e : ((bandWireAt (sch := sch₀) w levels W.moving i).X ≃+ v.moving.Y) ×
        ((bandWireAt (sch := sch₀) w levels (scalar W) i).X ≃+ v.scalar.Y) //
    v.moving.temp.width ≤ ScaleCap.width ∧ v.scalar.temp.width ≤ ScaleCap.width ∧
    dist (v.y 0) (movingTarget w levels input₀ P Y.g.sheet (Register.retained u r.round).k
      (fun l => (q.σ l : ℝ)) i b e.1) ≤
        ρ / 512 * (ScaleCap.width * Real.sqrt (Real.log (seedHeight u i))) }

variable {Z : Type} {F₀ : Z → Type} [∀ j, Fintype (F₀ j)]
  {ι : ∀ j, F₀ j → Type} [∀ j b, Finite (ι j b)]
  {J H : ℝ} {η : ℕ → ℝ} {M : Z → ℕ}
  {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+}
  (entry : ∀ (i : ℕ) (ν : Request (2 * f.π.a) d) (j : Test),
    frame.Γ i → Fin (n i ν (decide (j = .H))) → Z)

variable (ι J H η M width q P C A δ Bc) in
/-- Data from the disk and band constructions at one raw address.
The frame, the request and the issued marking are unchanged. -/
abbrev SlotData (i : ℕ) (ν : Request (2 * f.π.a) d) (j : Test)
    (g : frame.Γ i) (b : Fin (n i ν (decide (j = .H)))) :=
  letI := (Y.V i).c.fuel.regular
  letI := (Y.V i).laws
  let zz := entry i ν j g b
  Σ v : ArchSlice.Paired (Y.V i) (ι zz) (Y.V i).c.fuel.ink z (η i) J acc (q.σ i) H (M zz),
    if j = .H then BandCharts Y q W width P i frame.arc (A i g) v tol
    else BandCharts Y q W width P i frame.common (C i g) v tol

variable {entry} {ν : Request (2 * f.π.a) d} {j : Test} {g : frame.Γ i}
  {b₀ : Fin (n i ν (decide (j = .H)))}

/-- Link this exact marked pair without changing either of the two
chart maps. The arc register is used precisely at the H addresses. -/
def SlotData.link (h : OrdinaryData L δ Bc) (hs : seedDomain (u := u) i)
    (he : NearSplit q L P C A δ Bc i)
    (v : SlotData q width δ Bc P C A ι J H η M entry i ν j g b₀) :
    MovingEntry ι J H η M entry h i hs ν j g b₀ := by
  letI := (Y.V i).c.fuel.regular
  letI := (Y.V i).laws
  let levels := (W.shape.format width).levels r.window.lambda₀
  refine ⟨v.1, ?_⟩
  have ev := v.2
  dsimp only at ev ⊢
  by_cases hj : j = .H
  · rw [ite_eq_left hj] at ev ⊢
    let T := targets frame.arc levels input₀ P Y.g.sheet (Register.retained u r.round).k
      (fun l => (q.σ l : ℝ)) i (frame.arcFlags i g) (A i g) ev.val.1 ev.val.2
    exact v.1.linkAt h.seed_accuracy hs T ev.property.1 ev.property.2.1 ev.property.2.2 (he g).2
  · rw [ite_eq_right hj] at ev ⊢
    let T := targets frame.common levels input₀ P Y.g.sheet (Register.retained u r.round).k
      (fun l => (q.σ l : ℝ)) i (frame.mainFlags i g) (C i g) ev.val.1 ev.val.2
    exact v.1.linkAt h.seed_accuracy hs T ev.property.1 ev.property.2.1 ev.property.2.2 (he g).1

/-- Use one issued layout at each retained index. The original addresses
are the sources of the slot equivalences. All tests on the disk and
the two chart changes are kept for that layout, even if another layout
has the same lengths and prices. -/
theorem JointReading.of_slots (h : OrdinaryData L δ Bc)
    (hz : 1 - r.window.δ / 2 ≤ z.βmax)
    (near : ∀ᶠ i in Y.L.toFilter, NearSplit q L P C A δ Bc i)
    {Day : ℕ → Type*} {Addr : ∀ i, Day i → Request (2 * f.π.a) d → Test → Type}
    (order : ∀ i (s : Day i) ν (j : Test), Addr i s ν j ≃
      frame.Γ i × Fin (n i ν (decide (j = .H))))
    (good : ∀ i, Day i → ∀ ν j g b, SlotData q width δ Bc P C A ι J H η M entry i ν j g b → Prop)
    (pick : ∀ᶠ i in Y.L.toFilter, ∃ s : Day i, ∀ ν j l,
      let x := order i s ν j l
      ∃ v, good i s ν j x.1 x.2 v) :
    ∃ R : JointReading L δ Bc n (fun i _ _ => q.σ i), ∀ i hi,
      ∃ (s : Day i) (hs : seedDomain (u := u) i) (he : NearSplit q L P C A δ Bc i)
        (V : ∀ ν j g b, SlotData q width δ Bc P C A ι J H η M entry i ν j g b),
        R.planted i hi = movingPlant (h := h) (hs := hs) (entry := entry)
          (fun ν j g b => (V ν j g b).link h hs he) ∧
        ∀ ν j g b, good i s ν j g b (V ν j g b) := by
  let e : ℕ → Request (2 * f.π.a) d → Test → ℝ := fun i _ _ => q.σ i
  let extra (i : ℕ) (p : Planted L δ Bc i (fun ν j => n i ν (decide (j = .H))) (e i)) :=
    ∃ (s : Day i) (hs : seedDomain (u := u) i) (he : NearSplit q L P C A δ Bc i)
      (V : ∀ ν j g b, SlotData q width δ Bc P C A ι J H η M entry i ν j g b),
      p = movingPlant (h := h) (hs := hs) (entry := entry)
        (fun ν j g b => (V ν j g b).link h hs he) ∧
      ∀ ν j g b, good i s ν j g b (V ν j g b)
  refine JointReading.assemble (n := n) (e := e) (L := L)
    h.small h.budget h.displays h.products h.ordinary h.speed extra ?_
  filter_upwards [moving_calendar (Y := Y) q hz, near, pick] with i hi he ⟨s, hp⟩
  have all (ν j g b) : ∃ v, good i s ν j g b v := by
    have hh := hp ν j ((order i s ν j).symm (g, b))
    dsimp only at hh
    rw [Equiv.apply_symm_apply] at hh
    exact hh
  choose V hg using all
  exact ⟨_, s, hi.2.2, he, V, rfl, hg⟩

end
end SectionConjecture.LogBound.CatalogueLevels.PhysicalLayer
