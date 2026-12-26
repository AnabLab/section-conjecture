import SectionConjecture.LogBound.FinitePanels.Density
import SectionConjecture.LogBound.PassiveWindows.SourceCosts

/-!
# Finite representatives before the choice of a phase

Use compactness of the phase torus and density of finite trays in the
completion (Proof-ComplexWindow, trcal 153–189). Keep one tray per factor,
including every prescribed old slot. The endpoints are fixed across the
entire phase torus. No continuity is asserted for the finite approximants.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PassiveWindows

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks FinitePanels
open scoped Classical

local instance : InterpolationSystem := recovery.sky

variable {ι : Type} {F : Pod ι} {c : Pitch F} {s : c.Stock} {X : Safe F.C.mood}

/-- One finite tray suffices for a continuous family indexed by a compact
space. Choose the approximants on a finite net in the image. -/
theorem exists_compact_tray {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (x : Z → s.P X) (hx : Continuous x) (t₀ : s.Tray) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : s.Tray, t₀ ≤ t ∧ ∃ a : Z → Hall F.C (X ◇ t.reg),
      ∀ z, dist (s.place t (a z)) (x z) < δ := by
  have hh := half_pos hδ
  obtain ⟨u, -, hu, hc⟩ := (isCompact_range hx).finite_cover_balls hh
  let : Finite u := hu
  obtain ⟨t, ht, y, hy⟩ := approximate (s := s) (Z := fun _ : u => X)
    (fun i => i.val) t₀ hh
  have h (z : Z) : ∃ i : u, dist (x z) i.val < δ / 2 := by
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (hc (Set.mem_range_self z))
    obtain ⟨hv', he⟩ := Set.mem_iUnion.mp hv
    exact ⟨⟨v, hv'⟩, Metric.mem_ball.mp he⟩
  choose i hi using h
  refine ⟨t, ht, y ∘ i, fun z => ?_⟩
  refine (dist_triangle_right _ _ (i z).val).trans_lt ?_
  exact (add_lt_add (hy (i z)).1 (hi z)).trans_eq (add_halves δ)

variable {P d m : ℕ} {r : Regime} {k ε δ : ℝ} {v : ProductDisks.Chart r k P d}

/-- One pair of trays for a marking. Only the moving array and scalar
input vary with the common phase. -/
structure SourceTrays (v : ProductDisks.Chart r k P d) where
  t : v.s.Tray
  q : v.v.Tray
  x : UnitAddTorus (Fin d) → Hall v.F.C (v.w.Belt v.F ◇ v.X ◇ t.reg)
  y : Hall v.F.C (v.X ◇ t.reg)
  a : UnitAddTorus (Fin d) → Hall v.F.C (v.Y ◇ q.reg)
  b : Hall v.F.C (v.Y ◇ q.reg)

namespace SourceTrays

variable (p : SourceTrays v)

/-- The representatives on the selected phase. -/
def factors (z : UnitAddTorus (Fin d)) : Factors v :=
  ⟨p.t, p.q, p.x z, p.y, p.a z, p.b⟩

/-- Component estimates in the completed stocks before signal normalization. -/
structure Accurate (δ : ℝ) : Prop where
  moving : ∀ z, dist (v.s.bends p.t (p.x z)) (v.A z) < δ
  scalar : ∀ z, dist (v.v.place p.q (p.a z)) (v.scalar z) < δ
  target : dist v.target (v.s.place p.t p.y) < δ
  split : dist v.split (v.v.place p.q p.b) < δ

/-- The endpoints are chosen first and kept when increasing the
trays to realize the phase-dependent inputs. -/
theorem exists_accurate (v : ProductDisks.Chart r k P d)
    (t₀ : v.s.Tray) (q₀ : v.v.Tray) (hδ : 0 < δ) :
    ∃ p : SourceTrays v, t₀ ≤ p.t ∧ q₀ ≤ p.q ∧ p.Accurate δ := by
  obtain ⟨t, ht, y, hy⟩ := approximate (s := v.s) (Z := fun _ : Unit => v.X)
    (fun _ => v.target) t₀ hδ
  obtain ⟨q, hq, b, hb⟩ := approximate (s := v.v) (Z := fun _ : Unit => v.Y)
    (fun _ => v.split) q₀ hδ
  obtain ⟨t', htt, x, hx⟩ := exists_compact_tray v.A v.arithmetic t hδ
  obtain ⟨q', hqq, a, ha⟩ := exists_compact_tray v.scalar v.varies q hδ
  let p : SourceTrays v :=
    ⟨t', q', fun z => run assocG (x z), thru htt (y ()), a, thru hqq (b ())⟩
  refine ⟨p, ht.trans htt, hq.trans hqq, fun z => ?_, ha, ?_, ?_⟩
  · dsimp [p]
    rw [bends_run]
    exact hx z
  · dsimp [p]
    rw [place_thru, dist_comm]
    exact (hy ()).1
  · dsimp [p]
    rw [place_thru, dist_comm]
    exact (hb ()).1

variable {g : Grouped r k d}

/-- Fix the two trays of every marking simultaneously before selecting
the phase. The four errors each use at most one quarter of the phase
allowance. The endpoints are retained for the other two estimates. -/
theorem exists_group (g : Grouped r k d)
    (t₀ : ∀ j, (g.v j).s.Tray) (q₀ : ∀ j, (g.v j).v.Tray)
    (hε : 0 < ε) (hR : 0 < signal k m) :
    ∃ p : ∀ j, SourceTrays (g.v j),
      (∀ j, t₀ j ≤ (p j).t) ∧ (∀ j, q₀ j ≤ (p j).q) ∧
      (∀ j, (p j).Accurate (ε / 32 * signal k m)) ∧
      ∀ z, ∑ j, (((p j).factors z).program.cost z) ^ 2 ≤
        g.m * (ε / 8 * signal k m) ^ 2 := by
  have hδ : 0 < ε / 32 * signal k m := by positivity
  choose p ht hq hp using fun j => exists_accurate (g.v j) (t₀ j) (q₀ j) hδ
  refine ⟨p, ht, hq, hp, fun z => ?_⟩
  exact phase_cost_of_realization (fun j => (p j).factors z) z hR
    (fun j => ((hp j).moving z).le) (fun j => ((hp j).scalar z).le)
    (fun j => (hp j).target.le) (fun j => (hp j).split.le) (by linarith)

/-- Transport an already prescribed scalar representative to the chosen
tray. Its comparison to the split point is unchanged. The error of the
new representative costs one quarter of the scalar allowance. -/
theorem scalar_cost_of_prescribed (p : ∀ j, SourceTrays (g.v j))
    (hp : ∀ j, (p j).Accurate (ε / 32 * signal k m))
    {q₀ : ∀ j, (g.v j).v.Tray} (hq : ∀ j, q₀ j ≤ (p j).q)
    (b : ∀ j, Hall (g.v j).F.C ((g.v j).Y ◇ (q₀ j).reg))
    (hb : Flags.rms (fun j => dist (g.v j).split ((g.v j).v.place (q₀ j) (b j))) ≤
      (3 * ε / 32) * signal k m) :
    ∑ j, dist (p j).b (thru (hq j) (b j)) ^ 2 ≤ g.m * (ε / 8 * signal k m) ^ 2 := by
  apply scalar_cost_of_split (fun j => (p j).factors 0) (fun j => thru (hq j) (b j))
  change Flags.rms (fun j => dist (g.v j).split ((g.v j).v.place (p j).q (p j).b)) +
    Flags.rms (fun j => dist (g.v j).split ((g.v j).v.place (p j).q (thru (hq j) (b j)))) ≤ _
  simp only [place_thru]
  refine (add_le_add (rms_le_uniform g.pos (fun _ => dist_nonneg)
    (fun j => (hp j).split.le)) hb).trans ?_
  exact le_of_eq (by ring)

open Schanuel.Pairing WindowErrors

variable {α Γ : Type} {u v' : Term α} [NeZero g.P]

/-- Keep the prescribed scalar endpoint for the geometric measurement.
Only the moving centre still has to be approximated. The two remaining
errors measure the terminal reference and the calibration on the joint
register, in source units and on all lifts. -/
theorem geometric_cost_of_prescribed (p : ∀ j, SourceTrays (g.v j))
    (hp : ∀ j, (p j).Accurate (ε / 32 * signal k m))
    {q₀ : ∀ j, (g.v j).v.Tray} (hq : ∀ j, q₀ j ≤ (p j).q)
    (b : ∀ j, Hall (g.v j).F.C ((g.v j).Y ◇ (q₀ j).reg))
    (lift : Fin g.m → Γ) (X : Γ → ℝ) (z : UnitAddTorus (Fin d))
    (a : ∀ j, Terms u v' ((p j).factors z)) (w : ∀ j, Terms.Joint (f := (p j).factors z))
    (h : Flags.rms (fun j => (a j).referenceError (w j)) +
        Flags.rms (fun j => Terms.jointReading ((g.v j).v.place (q₀ j) (b j)) (w j) -
          X (lift j) * signal k m) ≤ (3 * ε / 32) * signal k m) :
    ∑ j, ((a j).geometric (thru (hq j) (b j)) - X (lift j) * signal k m) ^ 2 ≤
      g.m * (ε / 8 * signal k m) ^ 2 := by
  refine geometric_cost_of_joint (fun j => (p j).factors z) (fun j => thru (hq j) (b j))
    a lift X (fun j => (g.v j).v.place (q₀ j) (b j)) w ?_
  have h₀ : Flags.rms (fun j => dist ((g.v j).v.place (q₀ j) (b j))
      ((g.v j).v.place (p j).q (thru (hq j) (b j)))) = 0 := by
    simp [Flags.rms, meanSq, place_thru]
  have ht := rms_le_uniform g.pos (fun _ => dist_nonneg) (fun j => (hp j).target.le)
  rw [add_right_comm]
  refine (add_le_add h (add_le_add ht h₀.le)).trans_eq ?_
  ring

end SourceTrays

end
end SectionConjecture.LogBound.PassiveWindows
