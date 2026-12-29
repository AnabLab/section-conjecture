import SectionConjecture.LogBound.SeedEstimates.PairReading
import OAI.AlgebraicGeometry.ZilberPink.Period.TensorFlag

/-!
# A single Hodge range for the dormant ordinary plan

For #2721, trperiod 1148–1155 and trmark 7–31. Pull the selected
gauge back along the prescribed passes. Only the adapted degrees have
to stay fixed, the basis at the marked return may vary. Strictness on
the Hodge filtration carries the range through images and preimages.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period
open FlagInterpolation (Fits push pull std inScale_some push_mul)
open scoped LaurentSeries

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d E : Subtype P} {N : Generators d} {B : Tests N}

private def FixedDegrees (s : Input E.1.A (EmbeddingReturn E.1)) : Prop :=
  ∃ a : s.n → ℤ, ∀ p, ∃ g : GL s.n.α ℂ, (s.shot p).M.F = push g.val (std a)

private theorem hodge_frame {i : FI} {Y : HodgeEstimate i}
    (ad : Y.V.Adapts Y.g Y.e) (y : Y.B.D.Mark) (hu : IsUnit (Y.frame y)) :
    ∃ g : GL i.α ℂ, (Y.c.fiber y).F = push g.val (std Y.e) := by
  refine ⟨Y.c.P y * hu.unit, ?_⟩
  rw [Y.c.F, ad _ hu]
  exact (push_mul _ _ _).symm

omit [Tangent.Current] in
private theorem paired_frame {i : FI} (X : PointComparison i) (a : i → ℤ)
    (h : ∃ g : GL i.α ℂ, X.M.F = push g.val (std a)) :
    ∃ g : GL (i.α × i.α) ℂ,
      (X.tensor X.dual).M.F = push g.val (std (fun e => a e.1 + (-a) e.2)) := by
  obtain ⟨G, hg⟩ := h
  have hd : X.dual.M.F = push (glDual G).val (std (-a)) := dual_F_push hg
  exact ⟨glTens (G, glDual G), tens_F_push hg hd⟩

private theorem pair_degrees (q : PairRequest B E) : FixedDegrees (E := E) q.input := by
  have ad := q.selected.witnesses.2.1
  have unit := q.selected.witnesses.2.2.1
  rw [q.input_eq]
  refine ⟨fun i : q.n.α × q.n.α => q.Y.e i.1 + (-q.Y.e) i.2, fun p => ?_⟩
  exact paired_frame (i := q.n) (q.Y.shot (q.mark p)) q.Y.e
    (hodge_frame (Y := q.Y) ad (q.mark p).y (Detector.frame_unit_at unit (q.chain.back p).y))

private theorem input_degrees (s : Input E.1.A (EmbeddingReturn E.1))
    (h : admissible d B.selection E s) : FixedDegrees (E := E) s := by
  refine Requests.induct (B := B)
    (fun t (_ : Requests.{0,0} B E t) => FixedDegrees (E := E) t)
    pair_degrees ?_ ?_ ?_ (Classical.choice h) .nil
  · exact ⟨fun _ => 0, fun _ => ⟨1, step_F_push 0 (1 : GL Unit ℂ)⟩⟩
  · rintro t _ ⟨a, ha⟩
    refine ⟨-a, fun p => ?_⟩
    obtain ⟨g, hg⟩ := ha p
    exact ⟨glDual g, dual_F_push hg⟩
  · rintro t u _ _ ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨fun i : t.n.α × u.n.α => a i.1 + b i.2, fun p => ?_⟩
    obtain ⟨f, hf⟩ := ha p
    obtain ⟨g, hg⟩ := hb p
    exact ⟨glTens (f, g), tens_F_push hf hg⟩

/-- The bound is chosen before any window or marked return. No assertion
about the continuity of the family of Hodge flags is needed. -/
theorem Requests.dormant_range
    {i : FI} {Y : EmbeddingReturn E.1 → PointComparison i}
    {F : ∀ (T : Type) [Field T], (E.1.A →+* T) → ModuleFlag T⸨X⸩ i}
    (p : Plan (Plan.evaluations E.1) i Y F)
    (h : ∀ s ∈ p.inputs, admissible d B.selection E s) :
    ∃ n : ℕ, ∀ v, Fits n (Y v).M.F := by
  induction p with
  | fuel s =>
    obtain ⟨a, ha⟩ := input_degrees s (h s (List.mem_singleton_self _))
    obtain ⟨n, hn⟩ := inScale_some a
    refine ⟨n, fun v => ?_⟩
    obtain ⟨g, hg⟩ := ha v
    rw [hg]
    exact hn.fits.push g.isUnit
  | plus a b l r =>
    obtain ⟨n, hn⟩ := l (fun s hs => h s (List.mem_append_left _ hs))
    obtain ⟨m, hm⟩ := r (fun s hs => h s (List.mem_append_right _ hs))
    exact ⟨max n m, fun v => ((hn v).mono (le_max_left n m)).pair
      ((hm v).mono (le_max_right n m))⟩
  | @map _ _ X Y _ _ f agree epi ih =>
    obtain ⟨n, hn⟩ := ih h
    refine ⟨n, fun v => ?_⟩
    have e : push (f.betti.map (algebraMap ℚ ℂ)) (X v).M.F = (Y v).M.F := funext fun k =>
      (agree v).M.triple.strictF_surj (X v).M.opposed (Y v).M.opposed
        ((surjective_mulVec_map_iff ..).mpr epi) k
    rw [← e]
    exact (hn v).image ((surjective_mulVec_map_iff ..).mpr epi)
  | @comap _ _ X Y _ _ f agree mono ih =>
    obtain ⟨n, hn⟩ := ih h
    refine ⟨n, fun v => ?_⟩
    have e : pull (f.betti.map (algebraMap ℚ ℂ)) (Y v).M.F = (X v).M.F := funext fun k =>
      (agree v).M.triple.strictF_inj (X v).M.opposed (Y v).M.opposed
        ((injective_mulVec_map_iff ..).mpr mono) k
    rw [← e]
    exact (hn v).preimage ((injective_mulVec_map_iff ..).mpr mono)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
