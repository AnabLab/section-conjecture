import SectionConjecture.LogBound.SeedEstimates.CentralPlan
import SectionConjecture.LogBound.SeedEstimates.AdmissibleInputs

/-!
# A common live register size for finitely many desks

Add copies of the admissible unit on the original desk, before registering
the generic open. Restricting back along the first inclusion preserves the
given panel and its prescribed flag. The ground fields need not agree.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport
open scoped LaurentSeries

variable [Tangent.Current]

namespace CentralPlan

section

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D}
    {I : Type} [DecidableEq I] [Fintype I] {Y : Panel 2 D.1 I} {F : ModuleFlag K I}

set_option maxHeartbeats 400000 in
private theorem unit_on_desk (admitUnit : ok D (unitInput D)) :
    ∃ (u : LivePlan ok D) (G : ModuleFlag K Unit),
      Fintype.card u.root.n.α = 1 ∧ Nonempty (CentralPlan ok D (Panel.tate 2 D.1 0) G u) := by
  have shots : (fun p : EmbeddingReturn D.1 => p.shot (Panel.tate 2 D.1 0)) =
      (fun _ => PointComparison.unit) := funext fun p => p.shot_unit
  have one : ∃ t : Plan (fun p : EmbeddingReturn D.1 => D.1.eval p.y) (FI.of Unit)
      (fun p => p.shot (Panel.tate 2 D.1 0)) (fun _ _ _ => ModuleFlag.jump 0),
      t.Strict (ModuleFlag.jump 0) ∧ ∀ a ∈ t.inputs, ok D a := by
    rw [shots]
    refine ⟨Plan.fuel (unitInput D), ?_, ?_⟩
    · change WeightAt (n := FI.of Unit) (fun _ : EmbeddingReturn D.1 => PointComparison.unit)
        (ModuleFlag.jump 0)
      intro p k
      rw [scale_jump]
      change (ModuleFlag.jump 0 : ModuleFlag ℂ Unit) k = (MHS.step Unit 0).W (-k)
      simp [ModuleFlag.jump, MHS.step, stepW]
    · intro a ha
      obtain rfl := List.mem_singleton.mp (show a ∈ [unitInput D] from ha)
      exact admitUnit
  obtain ⟨t, strict, allowed⟩ := one
  refine ⟨LivePlan.leaf (D := D) (Panel.tate 2 D.1 0) t _ strict allowed, _,
    ?_, ⟨.sp _ t _ strict allowed⟩⟩
  change Fintype.card Unit = 1
  simp

set_option maxHeartbeats 400000 in
/-- One extra live occurrence at the same desk, with unchanged target. -/
theorem pad_one (p : CentralPlan ok D Y F s) (admitUnit : ok D (unitInput D)) :
    ∃ (t : LivePlan ok D) (_ : CentralPlan ok D Y F t),
      Fintype.card t.root.n.α = Fintype.card s.root.n.α + 1 := by
  obtain ⟨u, G, size, ⟨one⟩⟩ := unit_on_desk admitUnit
  let f := Panel.Map.inl Y (Panel.tate 2 D.1 0)
  have incl : f.dR.map D.1.val = matInl I Unit K := by
    rw [show f.dR = matInl I Unit D.1.A from rfl, map_matInl]
  have mono : Function.Injective (f.dR.map D.1.val).mulVec := by
    rw [incl]
    exact minj_matInl
  have cut : (F.plus G).comap (f.dR.map D.1.val) = F := by
    ext k v
    rw [ModuleFlag.mem_comap, incl, matInl_mulVec, ModuleFlag.mem_plus]
    exact ⟨fun h => h.1, fun h => ⟨h, (G k).zero_mem⟩⟩
  refine ⟨s.join u, ?_, ?_⟩
  · rw [← cut]
    exact .comap f mono (.plus p one)
  · change Fintype.card (s.root.n.α ⊕ u.root.n.α) = _
    rw [Fintype.card_sum, size]

set_option maxHeartbeats 400000 in
/-- Increase the register to a prescribed size without refining the desk. -/
theorem pad_to {src : Subtype P} {A : RaySelection P}
    {l : LivePlan (admissible src A) D} (p : CentralPlan (admissible src A) D Y F l)
    (i : src ≤ D) (N : ℕ) (hn : Fintype.card l.root.n.α ≤ N) :
    ∃ (t : LivePlan (admissible src A) D) (_ : CentralPlan (admissible src A) D Y F t),
      Fintype.card t.root.n.α = N := by
  have unit : admissible src A D (unitInput D) :=
    admissible.stable src A i (admissible.unit src A)
  induction N, hn using Nat.le_induction with
  | base => exact ⟨l, p, rfl⟩
  | succ n _ ih =>
    obtain ⟨t, q, size⟩ := ih
    obtain ⟨t', q', size'⟩ := q.pad_one unit
    exact ⟨t', q', by rw [size', size]⟩

end

set_option maxHeartbeats 400000 in
/-- Use after the finite choice of ground copies and before `register_gate`.
Only the output index is shared by the alternatives. -/
theorem common_size {ι : Type*} [Finite ι] {K : ι → IntermediateField ℚ ℂ}
    {P : ∀ i, Desk (K i) → Prop} {src D : ∀ i, Subtype (P i)} {A : ∀ i, RaySelection (P i)}
    {I : Type} [DecidableEq I] [Fintype I]
    {Y : ∀ i, Panel 2 (D i).1 I} {F : ∀ i, ModuleFlag (K i) I}
    {s : ∀ i, LivePlan (admissible (src i) (A i)) (D i)}
    (p : ∀ i, CentralPlan (admissible (src i) (A i)) (D i) (Y i) (F i) (s i))
    (above : ∀ i, src i ≤ D i) :
    ∃ N : ℕ, ∀ i, ∃ (t : LivePlan (admissible (src i) (A i)) (D i))
      (_ : CentralPlan (admissible (src i) (A i)) (D i) (Y i) (F i) t),
      Fintype.card t.root.n.α = N := by
  obtain ⟨N, bound⟩ := (Set.finite_range fun i => Fintype.card (s i).root.n.α).bddAbove
  exact ⟨N, fun i => (p i).pad_to (above i) N (bound (Set.mem_range_self i))⟩

end CentralPlan

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
