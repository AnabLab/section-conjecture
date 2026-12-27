import SectionConjecture.LogBound.InternalSheets.Control
import SectionConjecture.LogBound.ScoredTrace.Charts

/-!
# Two evaluations on one continued family

Lemma 22.4 (trmean 239–323). On a slice of the marked experiment,
the same family is evaluated at a compact endpoint for the arc and at
a translated point for the common row. The permutations act on the
entire finite list and can differ at the two points.
-/

namespace SectionConjecture.LogBound.InternalSheets

noncomputable section

open Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice Scored Stack Pivot Trace
open TraceRows JointPlan
open scoped Classical

variable {g n : ℕ} {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Nonempty I]

/-- The chart data and the raw identities on one slice. The label picks
the lift before the perturbation angle is drawn. The entries of both
vectors are unnormalized volumes of the internal matrices. -/
structure Slice (r : Region g) (K L R M : ℝ)
    (p : I → UnitAddTorus (Fin (2 * g)))
    (d : ScoredTrace.Readings (I × UnitAddTorus (Fin g)) n) where
  X : Type
  [finite : Fintype X]
  [dec : DecidableEq X]
  [nx : Nonempty X]
  α : Type
  B : Bank X
  t : ℝ
  A : Branch α
  C : Branch α
  T : Charts B t A C (Fin n) r.B {x | x ∈ r.U ∧ r.b x < L}
  price : VolumeData
  k : ℝ
  E : ℝ
  Γ : ℝ
  ω : ℝ
  σ : ℝ
  format : Format B (Window.Rows A C) (Window.Cols A C) price k R E
  bounds : ∀ a i, Bounds (T.W a i a) Γ ω σ
  size : coef A C * Γ ^ 2 * (Real.exp σ * ω) ≤ Real.exp (R * E / price.t)
  score : price.t * σ ≤ R * E
  cost : 3 * E + E ^ 3 ≤ M
  x : I → Space g
  w : Winding g
  meets : ∀ᵐ z ∂(tags I).prod (Flags.PhaseTests.law g), z ∈ d.active →
    (x z.1 ∈ r.D ∧ project r.B (x z.1) = p z.1) ∧
    (∃ y ∈ r.C, ∃ a, y ∈ T.V a ∧ ∃ e : Equiv.Perm (Fin n),
      ∀ i, d.arc z i = (T.W a (e i) y).internal.gen.vol price) ∧
    let y := x z.1 + r.κ (Trace.angle K (w.radians z.2))
    ∃ a, y ∈ T.V a ∧ ∃ e : Equiv.Perm (Fin n),
      ∀ i, d.common z i = (T.W a (e i) y).internal.gen.vol price

attribute [local instance] Slice.finite Slice.dec Slice.nx

/-- The bounds at the centres control the full atlas. Both raw lists
are read on that atlas without a choice of a global numbering. -/
def Slice.aligned [NeZero n] {r : Region g} {K L R M : ℝ}
    {p : I → UnitAddTorus (Fin (2 * g))}
    {d : ScoredTrace.Readings (I × UnitAddTorus (Fin g)) n}
    (s : Slice r K L R M p d) (hR : 0 < R) : ScoredTrace.Aligned r K L R M p d := by
  have hc := s.T.ctrl s.format s.bounds s.size s.score
  refine ⟨s.T.family s.price s.k s.E hR s.cost hc, s.x, s.w, ?_⟩
  filter_upwards [s.meets] with z hz ha
  obtain ⟨hx, ⟨y, hy, a, ha, e, he⟩, b, hb, e', he'⟩ := hz ha
  exact ⟨hx, ⟨y, hy, Charts.reads ha e he⟩, Charts.reads hb e' he'⟩

end
end SectionConjecture.LogBound.InternalSheets
