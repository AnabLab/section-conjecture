import SectionConjecture.LogBound.SeedEstimates.AdmissibleInputs

/-!
# Ordered origins of the ordinary inputs

For #2721, steps 4 and 5. Keep each refinement of the chosen source
as a pointed map, and pass those maps down to the paired rays when
constructing data for a final occurrence. The recursion target can carry
a common measured set of picks and the entire family of displaced labels.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period
open scoped LaurentSeries

universe v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d D E : Subtype P}

/-- A chain remembers each desk used by the successive pointed pullbacks. -/
inductive RefinementChain : Subtype P → Subtype P → Type 1
  | nil {D : Subtype P} : RefinementChain D D
  | step {D E F : Subtype P} (i : D ≤ E) (r : RefinementChain E F) : RefinementChain D F

variable [Tangent.Current]

namespace RefinementChain

/-- The same composite evaluations and returns as in the input derivation. -/
def pull (r : RefinementChain D E) (s : Input D.1.A (EmbeddingReturn D.1)) :
    Input E.1.A (EmbeddingReturn E.1) := by
  induction r with
  | nil => exact s
  | @step D E F i _ ih =>
    exact ih (s.pullMarked (Desk.arrow (show D.1 ≤ E.1 from i)))

theorem pull_unit (r : RefinementChain D E) : r.pull (unitInput D) = unitInput E := by
  induction r with
  | nil => rfl
  | step _ _ ih => exact ih

theorem pull_dual (r : RefinementChain D E) (s : Input D.1.A (EmbeddingReturn D.1)) :
    r.pull s.dual = (r.pull s).dual := by
  induction r with
  | nil => rfl
  | @step D E F i _ ih => exact ih (s.pullMarked (Desk.arrow (show D.1 ≤ E.1 from i)))

theorem pull_tensor (r : RefinementChain D E) (s t : Input D.1.A (EmbeddingReturn D.1)) :
    r.pull (s.tensor t) = (r.pull s).tensor (r.pull t) := by
  induction r with
  | nil => rfl
  | @step D E F i _ ih =>
    let f := Desk.arrow (show D.1 ≤ E.1 from i)
    exact ih (s.pullMarked f) (t.pullMarked f)

end RefinementChain

variable {A : RaySelection P}

/-- Recurse at a fixed terminal desk. Only paired rays require data
after the entire chain of refinements. Tensor and dual use the original
order and the actual refined inputs. -/
def Derivation.foldAt
    (Q : Input E.1.A (EmbeddingReturn E.1) → Sort v)
    (pair : ∀ {D : Subtype P} {X : SystemData} {n : FI} {Y : HodgeEstimate n}
      {w : DetectorData X Y} {f : Pass D.1 X.X.H} {a : Y.ι} {c : D.1.A},
      d ≤ D → ∀ r : Detector.Ray w f a c, a = w.t ∨ a = w.u →
        r.Regular → A D r → ∀ l : RefinementChain D E, Q (l.pull r.input))
    (one : Q (unitInput E))
    (neg : ∀ s, Q s → Q s.dual)
    (mul : ∀ s t, Q s → Q t → Q (s.tensor t))
    {s : Input D.1.A (EmbeddingReturn D.1)} (h : Derivation d A D s)
    (l : RefinementChain D E) : Q (l.pull s) := by
  induction h with
  | pair i r axis regular chosen => exact pair i r axis regular chosen l
  | unit =>
    rw [l.pull_unit]
    exact one
  | pull i _ ih => exact ih (.step i l)
  | dual _ ih =>
    rw [l.pull_dual]
    exact neg _ (ih l)
  | tensor _ _ ih jh =>
    rw [l.pull_tensor]
    exact mul _ _ (ih l) (jh l)

/-- A choice of derivation for each actual tree code. Repeated occurrences
have their own codes, even when their ordered input data are equal. -/
theorem origins_iff {i : FI}
    {B : EmbeddingReturn D.1 → PointComparison i}
    {F : ∀ (L : Type) [Field L], (D.1.A →+* L) → ModuleFlag L⸨X⸩ i}
    (p : Plan (Plan.evaluations D.1) i B F) :
    (∀ s ∈ p.inputs, admissible d A D s) ↔
      Nonempty (∀ c : p.tree.Code, Derivation d A D (p.tree.input c).2) := by
  constructor
  · intro h
    refine ⟨fun c => Classical.choice (h _ ?_)⟩
    have hmem := List.mem_map_of_mem (f := p.tree.input) (p.tree.mem_codes c)
    rw [p.tree_inputs] at hmem
    obtain ⟨s, hs, eq⟩ := List.mem_map.mp hmem
    have e : s = (p.tree.input c).2 := congrArg Prod.snd eq
    exact e ▸ hs
  · rintro ⟨h⟩ s hs
    have hmem := List.mem_map_of_mem (f := fun x => (x.n, x)) hs
    rw [← p.tree_inputs] at hmem
    obtain ⟨c, _, eq⟩ := List.mem_map.mp hmem
    have e : (p.tree.input c).2 = s := congrArg Prod.snd eq
    exact ⟨e ▸ h c⟩

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
