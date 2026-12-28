import SectionConjecture.LogBound.PriceChange.InstalledTerms
import SectionConjecture.LogBound.RecoveredTables.CopiedTests

/-!
# One physical order for the four ordinary tests

Proof-NativePanel §4, trlist 45–94 and Proof-PrescribedRows §§8–9.
Keep the F and H orders supplied by the two preparations. Every
other reading uses all of its own markings and windows, ordered
by the lifts of F. The comparison only uses the marking and window
indices, so it survives a change to the prices.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation

noncomputable section

open Filter OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts HodgeBounds
open ArchProducts FinitePanels PassiveWindows Schanuel.Pairing
open scoped Alphabet Classical

local instance commonOrderSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

open LeafLinks HodgeBounds LeafPlacement LeafTemplates

open BoundaryCosts.Physical

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Schanuel.ThermalPrice PriceChange PriceBounds PeriodBounds.ExactCosts Arith
open Flags.PhaseTests ScalarSteps
open scoped Grid

local instance orderRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] mask_full Sampling.full Arena.Facts.holds

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] [Nonempty Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    {v : MarkedArray a ι w η J α e G M entry}
    {r n : ℕ} {β ξ : ℝ}

open Volume OperandTests

section Request

variable {ν : Request h d} {N : Test → ℕ} {X : Test → Γ → ℝ}
    (s : ∀ t, Installation v (ν, t) r n (N t) (X t) β ξ)
    {L : ℕ} (hN : ∀ t, L = N t)
    (πF : Fin L ≃ Fin (N .F)) (πH : Fin L ≃ Fin (N .H))

/-- The two given orders are unchanged. All other tests are
aligned to the first one before any copies are taken. -/
def commonOrder : ∀ t, Fin L ≃ Fin (N t)
  | .F => πF
  | .H => πH
  | t => (s t).align (c₀ := m ν .F) (πF.trans (s .F).order) (hN t)

theorem commonOrder_F : commonOrder s hN πF πH .F = πF := rfl
theorem commonOrder_H : commonOrder s hN πF πH .H = πH := rfl

variable (hn : 0 < L)
    (he : ∀ t, Flags.rms (s t).endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r)

/-- The source at the chosen arithmetic order of the test. -/
abbrev commonSource (t : Test) :=
  ((s t).source (commonOrder s hN πF πH t) hn (he t)).val

/-- The four ordinary sources read the same lift pointwise. -/
theorem common_index (t : Test) (ht : t ≠ .H) (l : Fin L) :
    (commonSource s hN πF πH hn he t).index l =
      (commonSource s hN πF πH hn he .F).index l := by
  cases t
  · exact (ht rfl).elim
  · rfl
  all_goals
    exact (s _).source_align hn (he _) (hN _) (s .F) πF (he .F) l

/-- The number of markings at a lift is unchanged for every test. -/
theorem common_copies (t : Test) (x : Γ) :
    (Finset.univ.filter ((commonSource s hN πF πH hn he t).lift · = x)).card =
      (m ν t : ℕ) :=
  ((s t).source (commonOrder s hN πF πH t) hn (he t)).property.1 x

/-- The two multiplicities and common indices required by
`MarkedTests.of_copies`. A replacement can use another set of
prices and tolerances if it preserves the order and lift. -/
theorem replacement_counts {op : Test → Operands.{1} L}
    {phase : UnitAddTorus (Fin n)} {β' ξ' : ℝ} {X' : Test → Γ → ℝ}
    (c : ∀ t, MarkedSource (s t).group r phase (X' t) (op t) β' ξ')
    (ho : ∀ t, (c t).e = (commonSource s hN πF πH hn he t).e)
    (hl : ∀ t, (c t).lift = (commonSource s hN πF πH hn he t).lift) :
    (∀ x, (Finset.univ.filter ((c .F).lift · = x)).card = (m ν .F : ℕ)) ∧
    (∀ x, (Finset.univ.filter ((c .H).lift · = x)).card = (m ν .H : ℕ)) ∧
    ∀ t, t ≠ .H → ∀ l, (c t).index l = (c .F).index l := by
  have freq (t : Test) (x : Γ) :
      (Finset.univ.filter ((c t).lift · = x)).card = (m ν t : ℕ) := by
    rw [hl t]
    exact common_copies s hN πF πH hn he t x
  have idx (t : Test) (l : Fin L) :
      (c t).index l = (commonSource s hN πF πH hn he t).index l := by
    unfold MarkedSource.index MarkedSource.order
    rw [ho t, hl t]
  exact ⟨freq .F, freq .H, fun t ht l => (idx t l).trans
    ((common_index s hN πF πH hn he t ht l).trans (idx .F l).symm)⟩

end Request

variable {N : Request h d → Test → ℕ} {X : Request h d → Test → Γ → ℝ}
    (s : ∀ ν t, Installation v (ν, t) r n (N ν t) (X ν t) β ξ)
    {L : Request h d → ℕ} (hN : ∀ ν t, L ν = N ν t)
    (πF : ∀ ν, Fin (L ν) ≃ Fin (N ν .F)) (πH : ∀ ν, Fin (L ν) ≃ Fin (N ν .H))

/-- When one alternative supplies all five readings, the issued
length works simultaneously for the whole request. -/
theorem book_length {Y : Type} [Fintype Y] (P : OperandLetters.Prescriptions h d Y)
    (delay : ℕ → ℕ) (hk : 1 < k) (y : Request h d → Y)
    (hl : (P.lifts : ℕ) = Fintype.card Γ)
    (hc : ∀ ν t, P.copies r ν (y ν) = m ν t)
    {W : Request h d → ℕ} (hw : ∀ ν t, W ν = (s ν t).group.P) :
    ∀ ν t, (((P.instructions delay).terms hk).marks r ν (y ν) : ℕ) * W ν = N ν t :=
  fun ν t => (s ν t).issue_length P delay hk (y ν) hl (hc ν t) (hw ν t)

/-- Choose all permutations simultaneously before the source
estimates. At each request only the two original orders matter. -/
def bookOrder (ν : Request h d) : ∀ t, Fin (L ν) ≃ Fin (N ν t) :=
  commonOrder (s ν) (hN ν) (πF ν) (πH ν)

/-- The permutation for the entire book preserves the two
prescribed orders and gives exact lift counts and indices. -/
theorem bookOrder_spec (hn : ∀ ν, 0 < L ν)
    (he : ∀ ν t, Flags.rms (s ν t).endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r) :
    let π := bookOrder s hN πF πH
    let src := fun ν t => ((s ν t).source (π ν t) (hn ν) (he ν t)).val
    (∀ ν, π ν .F = πF ν ∧ π ν .H = πH ν) ∧
      (∀ ν t x, (Finset.univ.filter ((src ν t).lift · = x)).card = (m ν t : ℕ)) ∧
      ∀ ν t, t ≠ .H → ∀ l, (src ν t).index l = (src ν .F).index l :=
  ⟨fun _ => ⟨rfl, rfl⟩,
    fun ν => common_copies (s ν) (hN ν) (πF ν) (πH ν) (hn ν) (he ν),
    fun ν => common_index (s ν) (hN ν) (πF ν) (πH ν) (hn ν) (he ν)⟩

open PadicSchanuel.LocalWeights SignalReadings Planning Realization MeasuredFlags RecoveredTables

attribute [local instance] Programs.localSize Programs.complexSize

variable {l p i j : ℕ} [Fact p.Prime] [HasFullValueGroup] {σ : ℝ}
    {setup : Planning.Setup l} {sel : ℕ → ℕ} {out : (setup.T.retain sel).experiment.Outcome}
    {cat : JointPlan.Catalogue setup}
    {R : Hubs.Lists p h d out.cloud (out.ok r)} {u : ∀ q ν, UnitGrid.Torus p (R.dim q ν)}
    {Λ : ℕ → Type} [Fintype (Λ i)] [Nonempty (Λ i)]
    {P : ℕ → Flags.Presentation} {κ : ℕ → ℕ} {time : ℝ}
    {good : ∀ i, Set (Λ i)}
    {x : ∀ i, Λ i → MeasuredFlags.Reference h d → ℝ} {g : Flags.Transport}
    {β' ε ρ cap : ℝ} {phase : UnitAddTorus (Fin n)}
    {entry₀ : ∀ ν t, Λ i → Fin (m ν t) → Z}
    {v₀ : MarkedArray a ι w η J α e G M entry₀}
    {D : Request h d → Test → Λ i → ℝ} {issued : Request h d → ℕ}

/-- Pass from the installations in common physical order to the
copied tests used by `NativeReplica.of_menu`. The receiver supplies
the physical reports. The source at their prices only has to retain
the order and lifts of the installed one. -/
theorem markedTests
    (S : ∀ ν t, Installation v₀ (ν, t) r n (N ν t) (D ν t) β ξ)
    (copies : ∀ ν t, WindowCopies (issued ν) (S ν t).group.n)
    (ν : Request h d) (hsize : ∀ t, g.arc.n = N ν t)
    (first : Fin g.arc.n ≃ Fin (N ν .F)) (arc : Fin g.arc.n ≃ Fin (N ν .H))
    (hn : 0 < g.arc.n)
    (he : ∀ t, Flags.rms (S ν t).endpoint ≤ 7 * ξ / 128 * PeriodBounds.signal k r)
    (rep : WindowCopies (issued ν) g.arc.n)
    (y : ∀ t, JointPlan.Pair cat sel out r j t (issued ν) σ) (hu : R.Chosen j u)
    (pr : ∀ t, OperandTests.Physical rep (y t) R u ν)
    (z : ∀ t, OperandTests.Points (pr t).receiver)
    (c : ∀ t, MarkedSource (S ν t).group r phase (D ν t) (pr t).source β' ε)
    (ho : ∀ t, (c t).e = (commonSource (S ν) hsize first arc hn he t).e)
    (hl : ∀ t, (c t).lift = (commonSource (S ν) hsize first arc hn he t).lift)
    (hz : ∀ t, (z t).Close (compiled _) σ)
    (hd : ∀ t, SignalReadings.Displays g t (z t))
    (hs : ∀ t yy, dist (g.arc.atlas yy).cold (g.arc.reference t yy) ^ 2 =
      RaySizes.raw (κ i) ((κ i : ℝ) / 2) time (r + 4) *
        RaySizes.energy ((P i).registers.reference t) (2 * ((P i).s + 4)))
    (hg : ∀ t b, b ∈ good i → |D ν t b - x i b (MeasuredFlags.Reference.probe ν t)| ≤ ρ)
    (hb : ∀ t b, |D ν t b| ≤ cap) :
    MarkedTests P κ time good x β' ε ρ cap i R u ν (g.pad rep) y
      (fun j => (S j.1 j.2).group.pad (copies j.1 j.2)) phase := by
  obtain ⟨hf, ha, hi⟩ := replacement_counts (S ν) hsize first arc hn he c ho hl
  exact MarkedTests.of_copies (Q := fun j => (S j.1 j.2).group) copies rep y hu pr z (D ν)
    c hz hd hs hf ha hi hg hb

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.MarkedArray.Installation
