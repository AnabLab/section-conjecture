import SectionConjecture.LogBound.SeedEstimates.TicketDecoding

/-!
# The fuel occurrences of a plan as vertices

Trmark 188–211 (#2120, H certificate). The H diagram of a plan has a hot block at every fuel
occurrence of the plan, indexed by the codes of its tree (`s.plan.tree.Code`, the index of
`Plan.openingAt` and of the clause `openings` of `ticketGraph_eq`). There the change of a ticket is
an opening (`Plan.Changes` is `OpeningFrames` at a fuel leaf), and the arrows of the plan do not
normalize it (`Plan.Normal` is `True` there). The hot incidence of the occurrence does
(`TraceCharts.SeedLines.HotVertex.slot`, #5426).

* `Plan.fuelNode`: the vertex of the plan at each code of its tree, whose subplan is the fuel plan
  of its input (`nodeSub_fuelNode`);
* `Plan.code_input_mem`: the input at each code is an input of the plan;
* `Plan.fuelNode_injective`: distinct codes sit at distinct vertices.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open scoped LaurentSeries

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ} {i : FI}
    {X : P → PointComparison i}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ i}

/-- The input at each code of the tree of a plan is an input of the plan. -/
theorem Plan.code_input_mem (p : Plan φ i X F) (c : p.tree.Code) :
    (p.tree.input c).2 ∈ p.inputs := by
  induction p with
  | fuel _ => exact List.mem_singleton_self _
  | plus a b left right =>
    rcases c with c | c
    · exact List.mem_append_left _ (left c)
    · exact List.mem_append_right _ (right c)
  | map a _ _ _ child | comap a _ _ _ child => exact child c

/-- The vertex of the plan at each code of its tree (each fuel occurrence): the top of a fuel
plan, and otherwise the vertex in the summand or the child. -/
def Plan.fuelNode (p : Plan φ i X F) : p.tree.Code → p.Node := by
  induction p with
  | fuel _ => exact fun _ => .inl ()
  | plus _ _ left right =>
    intro c
    cases c with
    | inl c => exact .inr (.inl (left c))
    | inr c => exact .inr (.inr (right c))
  | map _ _ _ _ child | comap _ _ _ _ child => exact fun c => .inr (child c)

/-- The subplan at the vertex of a code is the fuel plan of its input. -/
theorem Plan.nodeSub_fuelNode (p : Plan φ i X F) (c : p.tree.Code) :
    p.nodeSub (p.fuelNode c) =
      ⟨(p.tree.input c).2.n, (p.tree.input c).2.shot, (p.tree.input c).2.flag,
        .fuel (p.tree.input c).2⟩ := by
  induction p with
  | fuel _ => rfl
  | plus a b left right =>
    rcases c with c | c
    · exact left c
    · exact right c
  | map a _ _ _ child | comap a _ _ _ child => exact child c

/-- Distinct codes sit at distinct vertices of the plan. -/
theorem Plan.fuelNode_injective (p : Plan φ i X F) : Function.Injective p.fuelNode := by
  induction p with
  | fuel _ => exact fun _ _ _ => rfl
  | plus a b left right =>
    rintro (c | c) (d | d) h
    · exact congrArg Sum.inl (left (Sum.inl_injective (Sum.inr_injective h)))
    · exact (Sum.inl_ne_inr (Sum.inr_injective h)).elim
    · exact (Sum.inr_ne_inl (Sum.inr_injective h)).elim
    · exact congrArg Sum.inr (right (Sum.inr_injective (Sum.inr_injective h)))
  | map a _ _ _ child | comap a _ _ _ child =>
    intro c d h
    exact child (Sum.inr_injective h)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
