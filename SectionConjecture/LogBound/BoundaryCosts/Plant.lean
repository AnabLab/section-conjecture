import SectionConjecture.LogBound.BoundaryCosts.Paired
import SectionConjecture.LogBound.FiveReadings
import OAI.NumberTheory.Transcendence.PeriodBounds.RegistryProofs

/-!
# Issued array for the five readings

Proof-NativePanel §4 and pojoin 19–37. Take the common shift,
moving level and depth over all lifts and markings. The array
retains which two programs produced each entry. Its construction
precedes the calendars, replica and phase assignments.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation Circuit CAT
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Filter Construction BoundaryCosts SeedEstimates Schanuel.ThermalPrice
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky

local instance : GlobalRecentering := GlobalRecentering.holds
local instance : Arena.Facts := Arena.Facts.holds

/-- The single array shared between sampling and the template
identities. The last index is the marking before window repetition. -/
structure Plant {k : ℝ} (c : GateScale k) [c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws c.fuel.C)] (w : Regime) (α : ℝ)
    {h d : ℕ} (Γ : Type) (m : Request h d → Test → ℕ+) where
  I : c.fuel.SynchronizedShift c.fuel.A
  M : ℕ → Reg ℕ
  seed : ∀ ν j, Γ → Fin (m ν j) → Seeds I M w α

namespace Plant

variable {k η J α : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
  {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {h d : ℕ} {Γ : Type} {m : Request h d → Test → ℕ+}
  {e : Request h d → Test → ℝ}
  (v : ∀ ν j, Γ → Fin (m ν j) → Paired a a.c.fuel.ink w η J α (e ν j))
  (ha : 0 < α)
  (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))

/-- Issue all the seeds at their common accuracy. -/
def issue : Plant a.c w α Γ m where
  I := a.c.fuel.ink
  M := melodies k η
  seed ν j g i := (v ν j g i).seed ha inner

/-- The physical data for every entry, with its prescribed exponent. -/
theorem samples (ν : Request h d) (j : Test) (g : Γ) (i : Fin (m ν j)) :
    Physical.SamplingData (a := a) ((issue v ha inner).seed ν j g i) (e ν j) :=
  (v ν j g i).sampling ha inner

/-- The simultaneous shift is the compatible shift of the retained thermal sample. -/
theorem compatible : a.c.fuel.ShiftCompatibility a.c.fuel.R (issue v ha inner).I :=
  a.c.fuel.gloss

/-- The split and transported scalar targets use the same depth. -/
theorem common_depth (ν : Request h d) (j : Test) (g : Γ) (i : Fin (m ν j)) :
    let s := (issue v ha inner).seed ν j g i
    s.J = J ∧ s.J' = J := ⟨rfl, rfl⟩

/-- Both arithmetic evaluations are the original issued gates. -/
theorem evaluations (ν : Request h d) (j : Test) (g : Γ) (i : Fin (m ν j)) :
    let s := (issue v ha inner).seed ν j g i
    s.g = (v ν j g i).moving.gates ∧ s.g' = (v ν j g i).scalar.gates := ⟨rfl, rfl⟩

/-- Both preparations retain the chosen order and sampling page. -/
theorem preparations (ν : Request h d) (j : Test) (g : Γ) (i : Fin (m ν j)) :
    let s := (issue v ha inner).seed ν j g i
    s.d = (v ν j g i).moving.prep ∧ s.d' = (v ν j g i).scalar.prep := ⟨rfl, rfl⟩

/-- The disk estimate on the moving point of this precise array. -/
theorem spec (ν : Request h d) (j : Test) (g : Γ) (i : Fin (m ν j)) :
    let u := v ν j g i
    let s := (issue v ha inner).seed ν j g i
    SpecAt u.moving.temp.width k (k ^ e ν j) w.C (α/16)
      (fun z r => u.moving.m.sample u.moving.temp.width (u.state z r)) s.y u.sector := by
  have h := (v ν j g i).geom
  rw [(v ν j g i).power] at h
  exact h

/-- Both initial caps persist, with the widths of the respective
issued programs. The scalar transported to the final point is separate. -/
theorem caps (ν : Request h d) (j : Test) (g : Γ) (i : Fin (m ν j)) :
    let u := v ν j g i
    let s := (issue v ha inner).seed ν j g i
    Arena.Caps 0 u.moving.temp.width (s.y 0) ∧ Arena.Caps 0 u.scalar.temp.width s.y' :=
  ⟨(spec v ha inner ν j g i).caps 0 (Metric.mem_closedBall_self (Real.exp_pos _).le),
    (v ν j g i).cap⟩

/-- Select the actual marked inputs only once. Extra identifications,
for example a comparison at the nominated moving centre, may involve
both the original program and the resulting seed. -/
theorem select
    (D : ∀ ν j, Γ → Fin (m ν j) →
      Paired a a.c.fuel.ink w η J α (e ν j) → Seeds a.c.fuel.ink (melodies k η) w α → Prop)
    (hD : ∀ ν j g i, ∃ u, D ν j g i u (u.seed ha inner)) :
    ∃ u : ∀ ν j, Γ → Fin (m ν j) → Paired a a.c.fuel.ink w η J α (e ν j),
      ∀ ν j g i, let s := (issue u ha inner).seed ν j g i
        D ν j g i (u ν j g i) s ∧ Physical.SamplingData (a := a) s (e ν j) := by
  choose u hu using hD
  exact ⟨u, fun ν j g i => ⟨hu ν j g i, samples u ha inner ν j g i⟩⟩

end Plant
end
end SectionConjecture.LogBound
