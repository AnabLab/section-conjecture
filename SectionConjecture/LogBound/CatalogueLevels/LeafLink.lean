import SectionConjecture.LogBound.CatalogueLevels.RetainedSeed

/-!
# Doubt 3: one issued seed against the untruncated product

Doubt 3 of #3672, and section 3 of the review on #2721 (trcal 114–189,
trwindow 26–59). This is the comparison half of the test. Take one issued
paired seed at a lift and a marking. Compare its centre pair with the common
product of the same lift on the original band. The split scalar `v.y'` stays
on the initial side and a transported scalar sits at the endpoint. The common
shift is applied once, and the normalized bound is `tol / 128`.

The lift is arbitrary. No good set of lifts enters, because the cap is chosen
before that selection (`MovingReading.moving_days` asks for a link at every lift).

* `nonempty_link_iff`: a `Link` is the same as the restored comparison
  `dist (Link.restore e (s.y 0) v) x` together with the four caps.
* `LeafLink`: the statement for one coordinate of the retained layer, for every
  issued seed there.
* `exists_entry_of_leafLink`: issued seeds and `LeafLink` at every coordinate give
  the coordinates of `MovingEntry`, with issued first components.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation Circuit CAT
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Filter Construction BoundaryCosts JointPlan Realization PassiveWindows ProductDisks
open OAI.AlgebraicGeometry.ZilberPink.Grid SurfaceEnergy.JetCost
open scoped Alphabet

section Restored

local instance : InterpolationSystem := recovery.sky
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable {k : ℝ} {c : GateScale k} [c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
  {I : c.fuel.SynchronizedShift c.fuel.A} {M : ℕ → Reg ℕ} {w : Regime} {α : ℝ}
  {Z : Type} [PeriodBounds.Alphabet Z] [AddCommGroup Z]

omit [PeriodBounds.Alphabet Z] in
/-- A link is a comparison of the restored centre pair with the product on the
original band: put the moving centre and a transported scalar on the paired
register, undo the identification, and shift once by `ScaleCap.l`. -/
theorem nonempty_link_iff {s : Seeds I M w α} {x : c.fuel.A Z} {η : ℝ} :
    Nonempty (Link s x η) ↔
      0 ≤ s.J ∧ Arena.Caps 0 ScaleCap.width (s.y 0) ∧ Arena.Caps 0 ScaleCap.width s.y' ∧
        ∃ (e : Z ≃+ (s.Y × s.Y')) (v : c.fuel.A s.Y'), Arena.Caps 0 ScaleCap.width v ∧
          dist (Link.restore e (s.y 0) v) x / (ScaleCap.width * √(Real.log k)) ≤ η / 128 := by
  constructor
  · rintro ⟨l⟩
    exact ⟨l.pos, l.moving, l.split, l.e, l.v, l.transported, by
      rw [Link.dist_restore]; exact l.pair⟩
  · rintro ⟨pos, moving, split, e, v, transported, pair⟩
    exact ⟨⟨e, v, pos, moving, split, transported, by rw [← Link.dist_restore]; exact pair⟩⟩

end Restored

namespace CatalogueLevels.PhysicalLayer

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
  {q : (Register.retained u r.round).RetainedPair r.window.toBand Y.L ready a₁ s₁}

variable {S : MarkedWires.Shape} {width δ Bc : ℝ} {t₀ : ℕ}
  {frame : JointPlan.Frame S (2 * f.π.a) d}
  {L : frame.LayerDistances (ThermalSamples.input u Y.V Y.free) Y.g
    width r.window.lambda₀ (fun i => (q.σ i : ℝ)) t₀}

local notation "tol" => allowance (δ / 100) Bc
local notation "acc" => Book.accuracy (tol / 4 / 2) (5 * Request.count (2 * f.π.a) d)

variable {Z : Type} {A : Z → Type} [∀ j, Fintype (A j)]
  {ι : ∀ j, A j → Type} [∀ j b, Finite (ι j b)]
  {J H : ℝ} {η : ℕ → ℝ} {M : Z → ℕ}
  {n : ℕ → Request (2 * f.π.a) d → Bool → ℕ+}
  {entry : ∀ (i : ℕ) (ν : Request (2 * f.π.a) d) (j : Test),
    frame.Γ i → Fin (n i ν (decide (j = .H))) → Z}

variable (ι J H η M entry) in
/-- The paired seeds at one coordinate of the retained layer. -/
abbrev Issue (i : ℕ) (ν : Request (2 * f.π.a) d) (j : Test) (g : frame.Γ i)
    (b : Fin (n i ν (decide (j = .H)))) : Type 1 :=
  letI := (Y.V i).c.fuel.regular
  letI := (Y.V i).laws
  ArchSlice.Paired (Y.V i) (ι (entry i ν j g b)) (Y.V i).c.fuel.ink z (η i) J acc (q.σ i) H
    (M (entry i ν j g b))

variable (ι J H η M entry) in
/-- Doubt 3 (#3672), the comparison half at one coordinate: index `i`, request
`ν`, test `j`, lift `g` and marking `b`. Every issued seed `v` there links to
the untruncated product of the lift `g`, the arc product for `H` and the common
one otherwise. The moving centre is `v.y 0`, the split scalar is `v.y'`, and
the bound is `tol / 128` after one common shift (`nonempty_link_iff`). The lift
`g` is any lift of the frame, good or not. -/
def LeafLink (h : OrdinaryData L δ Bc)
    (issued : ∀ i ν j g b,
      Issue (Y := Y) (q := q) (δ := δ) (Bc := Bc) ι J H η M entry i ν j g b → Prop)
    (i : ℕ) (hs : seedDomain (u := u) i) (ν : Request (2 * f.π.a) d) (j : Test)
    (g : frame.Γ i) (b : Fin (n i ν (decide (j = .H)))) : Prop :=
  letI := (Y.V i).c.fuel.regular
  letI := (Y.V i).laws
  ∀ v : Issue (Y := Y) (q := q) (δ := δ) (Bc := Bc) ι J H η M entry i ν j g b,
    issued i ν j g b v →
    let s := v.seed h.seed_accuracy hs
    Nonempty (if j = .H then Link s (L.arc i g) tol else Link s (L.common i g) tol)

/-- Issued seeds at every coordinate, all linked to the untruncated products
(`LeafLink`), are what `MovingReading.moving_days` asks for. The first component
of the entry is an issued seed. -/
theorem exists_entry_of_leafLink {h : OrdinaryData L δ Bc}
    {issued : ∀ i ν j g b,
      Issue (Y := Y) (q := q) (δ := δ) (Bc := Bc) ι J H η M entry i ν j g b → Prop}
    (supply : ∀ᶠ i in Y.L.toFilter, ∀ ν j g b, ∃ v, issued i ν j g b v)
    (link : ∀ᶠ i in Y.L.toFilter, ∀ hs ν j g b, LeafLink ι J H η M entry h issued i hs ν j g b) :
    ∀ᶠ i in Y.L.toFilter, ∀ hs ν j g b,
      ∃ e : MovingEntry ι J H η M entry h i hs ν j g b, issued i ν j g b e.1 := by
  refine (supply.and link).mono fun i hi => ?_
  obtain ⟨h₁, h₂⟩ := hi
  intro hs ν j g b
  -- `obtain` here would unfold the type of the seed; `cases` does not
  have h₃ := h₁ ν j g b
  cases h₃ with
  | intro v hv => exact ⟨⟨v, (h₂ hs ν j g b v hv).some⟩, hv⟩

end CatalogueLevels.PhysicalLayer

end SectionConjecture.LogBound
