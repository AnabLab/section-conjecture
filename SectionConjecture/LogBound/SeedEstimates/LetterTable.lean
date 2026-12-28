import SectionConjecture.LogBound.SeedEstimates.WireFrames

/-!
# Issue the column shears before sampling the page

Trmark 155–220 and trcal 193–258. The shared table consists of a
reduction on the given deck group, the original positions, and the
column at each such position. At the cusp and unused positions the
letter is the identity. Both pages use exactly this table.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open SurfaceMetric Matrix HodgeState AnnularComparison
open scoped Grid Alphabet

/-- All data used to issue the permutations. The position is numbered
before insertion of the starting point. -/
structure LetterTable (b : TensorBand) (G : Type) [Group G] (m : ℕ) where
  down : G →* GL b.n (Word b.R)
  pos : b.n ↪ Fin m
  col : b.n → b.n → Word b.R

namespace LetterTable

variable {b : TensorBand} {G : Type} [Group G] {m : ℕ} (r : LetterTable b G m)

def main : G →* Equiv.Perm b.X := (DigitWindows.ccontra _).comp r.down

def row : Fin (m + 1) → Token b :=
  Fin.cases 1 (Function.extend r.pos
    (fun i => (b.rack.hit false () false i (r.col i))⁻¹) (fun _ => 1))

theorem first : r.row 0 = 1 := rfl

theorem assigned (i : b.n) :
    r.row (r.pos i).succ = (b.rack.hit false () false i (r.col i))⁻¹ := by
  rw [row, Fin.cases_succ, r.pos.injective.extend_apply]

theorem skip (j : Fin m) (h : j ∉ Set.range r.pos) : r.row j.succ = 1 := by
  classical
  rw [row, Fin.cases_succ, Function.extend_def,
    dite_eq_right (show ¬ ∃ i, r.pos i = j from h)]

def action (l : ℕ → ℕ) (i : ℕ) : G →* Equiv.Perm (b.area l i) where
  toFun g := pageBoth l (left b (r.main g)) i
  map_one' := by rw [map_one, map_one, pageBoth_one]
  map_mul' g h := by rw [map_mul, map_mul, pageBoth_mul]

def shear (l : ℕ → ℕ) (i : ℕ) (j : Fin (m + 1)) : Equiv.Perm (b.area l i) :=
  pageBoth l (r.row j) i

variable {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (w : Wire b ℓ σ)
    (a : LetterTable b w.M.G w.r.n)

/-- These are exactly the last two arguments of `issuedWire`. -/
def write : Wire b ℓ σ :=
  {w with ρ := a.action, shear := a.shear}

def letters : (write w a).Letters where
  main := a.main
  row := a.row
  action _ _ _ := rfl
  shear _ _ _ := rfl

def program : (letters w a).Program where
  down := a.down
  main _ := rfl
  pos := a.pos
  col := a.col
  row := a.assigned
  skip := a.skip

theorem at_start : (letters w a).row 0 = 1 := a.first

theorem same_marks (j : Fin (w.r.n + 1)) :
    (write w a).marks j = w.marks j := rfl

theorem same_foot (wet : w.Wet) (x : Circle) :
    Wire.foot (w := write w a) wet x = Wire.foot wet x := rfl

/-- Writing the two permutations leaves the original depth choices
and all numerical costs unchanged. -/
def issued {k D H c t M : ℝ} {m n₀ C₀ : ℕ} (h : w.Issued k D H c t M m n₀ C₀) :
    (write w a).Issued k D H c t M m n₀ C₀ where
  I := h.I
  C := h.C
  B := h.B
  n := h.n
  T := h.T
  after := h.after
  degree := h.degree
  route := h.route
  cost := h.cost
  steps := h.steps
  jets := h.jets
  s := h.s
  a := h.a
  sampling := h.sampling
  time := h.time
  sample := h.sample
  cusp := h.cusp
  kept := h.kept
  passive := h.passive

end LetterTable
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
