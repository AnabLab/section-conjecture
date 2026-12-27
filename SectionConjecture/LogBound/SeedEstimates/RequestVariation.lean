import SectionConjecture.LogBound.SeedEstimates.SlotVariation

/-!
# Uniform bounds for all the requested arcs of a plan

Extract the actual readiness bound at each selected detector, then
take the maximum over the finite set of codes. The comparison world,
grid and two arcs at every occurrence can all be chosen afterwards.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Nonstandard Grid PadCalculus
open scoped LaurentSeries

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d D E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

/-- Readiness retained from the very order used by the chosen test. -/
def Tests.Selected.readiness {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {w : DetectorData X Y} {f : Pass D.1 X.X.H} {a : Y.ι} {c : D.1.A}
    {r : Detector.Ray w f a c} (h : B.Selected D r) :
    {k : ℕ // Y.flower.Ready k} := by
  cases h with
  | @mk X f x m => exact ⟨_, ((B X f x).test m).bounded.flower⟩

namespace PairRequest

variable (r : PairRequest B E)

abbrev Arcs := Arc r.Y.flower.B × Arc r.Y.flower.B

/-- The first orientation has the active arc first and the dual
of the other arc second, in the ordered square of the seed frame. -/
def presentation (x : r.Arcs) : GradePresentation r.frame :=
  ⟨_, r.selected.readiness.2.front x.1 x.2⟩

def fee := SeedFamily.Ready.fee r.selected.readiness.1

theorem bright (x : r.Arcs) : (r.presentation x).Bright r.fee := by
  let u := r.selected.readiness.2
  refine ⟨u.bright_front x.1 x.2, ?_⟩
  change (u.front x.1 x.2).dual.CenteredVariation _
  rw [presentation_dual_front]
  exact u.bright_back x.1 x.2

end PairRequest

namespace Requests

variable {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s} {a : q.Emission}

/-- The distinct slots can receive different arcs even at a repeated detector. -/
abbrev Arcs (q : Requests.{z,v} B E s) := ∀ i, (q.ask i).Arcs

def Assembly.fee (u : Assembly q a) := u.bound fun i => (q.ask i).fee

def Assembly.atArcs (u : Assembly q a) (x : q.Arcs) : GradePresentation s.n :=
  u.presentation fun i => (q.ask i).presentation (x i)

theorem Assembly.bright_at (u : Assembly q a) (x : q.Arcs) :
    (u.atArcs x).Bright u.fee :=
  u.bright _ _ (fun i => (q.ask i).bright (x i))

/-- The rank and pairing weight used in the common grid event. -/
theorem uniform_variation {i : FI} {Y : EmbeddingReturn E.1 → PointComparison i}
    {F : ∀ (A : Type) [Field A], (E.1.A →+* A) → ModuleFlag A⸨X⸩ i}
    (p : Plan (Plan.evaluations E.1) i Y F)
    (h : ∀ s ∈ p.inputs, admissible d B.selection E s) :
    ∃ n : ℕ, ∀ c : p.tree.Code,
      let u := (at_code.{z,v} p h c).2
      u.fee ≤ n ∧ ∀ x, (u.atArcs x).Bright u.fee ∧
        Fintype.card (p.tree.input c).2.n.α ≤ n ∧ (u.atArcs x).V.B.L < n + 1 := by
  let fee := fun c => (at_code.{z,v} p h c).2.fee
  refine ⟨Finset.univ.sup fee, ?_⟩
  intro c u
  have hc : u.fee ≤ Finset.univ.sup fee := Finset.le_sup (f := fee) (Finset.mem_univ c)
  refine ⟨hc, fun x => ?_⟩
  have hx := u.bright_at x
  exact ⟨hx, hx.1.rank.trans hc, Nat.lt_succ_of_le (hx.1.width.trans hc)⟩

end Requests

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
