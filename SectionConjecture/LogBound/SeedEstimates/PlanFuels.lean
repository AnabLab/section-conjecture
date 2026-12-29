import SectionConjecture.LogBound.SeedEstimates.TicketDecoding

/-!
# The fuel occurrences of a plan

Trmark 188–211 (#2120, H certificate). The H diagram of a plan has a hot block at every fuel
occurrence of the plan: there the change of a ticket is an opening (`Plan.Changes` is
`OpeningFrames` at a fuel leaf), and the arrows of the plan do not normalize it (`Plan.Normal` is
`True` there). The hot incidence of the occurrence does (`TraceCharts.SeedLines.hotSlot`, #5426).

* `Plan.Fuel`: the fuel occurrences of a plan, as a finite type;
* `Plan.fuelInput`: the input read at each occurrence, an input of the plan (`fuelInput_mem`);
* `Plan.fuelNode`: the vertex of the H diagram at each occurrence, whose subplan is the fuel plan
  of its input (`nodeSub_fuelNode`);
* `Plan.fuelNode_injective`: distinct occurrences sit at distinct vertices.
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

/-- The fuel occurrences of a plan: one at a fuel leaf, those of both summands at a sum, those of
the child at an image or an inverse image. -/
def Plan.Fuel (p : Plan φ i X F) : Type := by
  induction p with
  | fuel _ => exact Unit
  | plus _ _ left right => exact left ⊕ right
  | map _ _ _ _ child | comap _ _ _ _ child => exact child

instance Plan.instFintypeFuel (p : Plan φ i X F) : Fintype p.Fuel := by
  induction p with
  | fuel _ => exact inferInstanceAs (Fintype Unit)
  | plus a b left right =>
    letI := left
    letI := right
    exact inferInstanceAs (Fintype (a.Fuel ⊕ b.Fuel))
  | map a _ _ _ child =>
    letI := child
    exact inferInstanceAs (Fintype a.Fuel)
  | comap b _ _ _ child =>
    letI := child
    exact inferInstanceAs (Fintype b.Fuel)

instance Plan.instDecidableEqFuel (p : Plan φ i X F) : DecidableEq p.Fuel := by
  induction p with
  | fuel _ => exact inferInstanceAs (DecidableEq Unit)
  | plus a b left right =>
    letI := left
    letI := right
    exact inferInstanceAs (DecidableEq (a.Fuel ⊕ b.Fuel))
  | map a _ _ _ child =>
    letI := child
    exact inferInstanceAs (DecidableEq a.Fuel)
  | comap b _ _ _ child =>
    letI := child
    exact inferInstanceAs (DecidableEq b.Fuel)

/-- The input read at each fuel occurrence. -/
def Plan.fuelInput (p : Plan φ i X F) : p.Fuel → Input R P := by
  induction p with
  | fuel s => exact fun _ => s
  | plus _ _ left right => exact Sum.elim left right
  | map _ _ _ _ child | comap _ _ _ _ child => exact child

/-- The input of a fuel occurrence is an input of the plan. -/
theorem Plan.fuelInput_mem (p : Plan φ i X F) (k : p.Fuel) : p.fuelInput k ∈ p.inputs := by
  induction p with
  | fuel _ => exact List.mem_singleton_self _
  | plus a b left right =>
    rcases k with k | k
    · exact List.mem_append_left _ (left k)
    · exact List.mem_append_right _ (right k)
  | map a _ _ _ child | comap a _ _ _ child => exact child k

/-- The vertex of the H diagram at each fuel occurrence: the top of a fuel plan, and otherwise
the vertex in the summand or the child. -/
def Plan.fuelNode (p : Plan φ i X F) : p.Fuel → p.Node := by
  induction p with
  | fuel _ => exact fun _ => .inl ()
  | plus _ _ left right =>
    exact Sum.elim (fun k => .inr (.inl (left k))) (fun k => .inr (.inr (right k)))
  | map _ _ _ _ child | comap _ _ _ _ child => exact fun k => .inr (child k)

/-- The subplan at the vertex of a fuel occurrence is the fuel plan of its input. -/
theorem Plan.nodeSub_fuelNode (p : Plan φ i X F) (k : p.Fuel) :
    p.nodeSub (p.fuelNode k) =
      ⟨(p.fuelInput k).n, (p.fuelInput k).shot, (p.fuelInput k).flag, .fuel (p.fuelInput k)⟩ := by
  induction p with
  | fuel _ => rfl
  | plus a b left right =>
    rcases k with k | k
    · exact left k
    · exact right k
  | map a _ _ _ child | comap a _ _ _ child => exact child k

/-- Distinct fuel occurrences sit at distinct vertices of the H diagram. -/
theorem Plan.fuelNode_injective (p : Plan φ i X F) : Function.Injective p.fuelNode := by
  induction p with
  | fuel _ => exact fun _ _ _ => rfl
  | plus a b left right =>
    rintro (k | k) (l | l) h
    · exact congrArg Sum.inl (left (Sum.inl_injective (Sum.inr_injective h)))
    · exact (Sum.inl_ne_inr (Sum.inr_injective h)).elim
    · exact (Sum.inr_ne_inl (Sum.inr_injective h)).elim
    · exact congrArg Sum.inr (right (Sum.inr_injective (Sum.inr_injective h)))
  | map a _ _ _ child | comap a _ _ _ child =>
    intro k l h
    exact child (Sum.inr_injective h)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
