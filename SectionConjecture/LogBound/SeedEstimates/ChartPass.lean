import SectionConjecture.LogBound.SeedEstimates.OccurrenceCharts
import SectionConjecture.LogBound.SeedEstimates.RequestWalk

/-!
# Active charts along the prescribed refinement chain

For #2721 and #3672, trperiod 1148–1155. The input is fixed on the
desk where the ray was issued. Specialize its formal coefficients along
the chain and evaluate its curve at the projected marked return. Both
the order of the axes and the choice of the two walks are preserved.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period SeedCategory Pivot
open scoped PowerSeries LaurentSeries Classical

universe z v

variable [Tangent.Current] {H J : Hall}

/-- Along one pass the analytic frame at the new return is the original
frame evaluated at its projection. The same radius works on its preimage. -/
theorem Input.Presents.pullMarked {s : Input H.A (EmbeddingReturn H)}
    {windows : Set (EmbeddingReturn H) → Prop}
    {A : EmbeddingReturn H → ℂ → ModuleFlag ℂ s.n}
    (h : s.Presents (fun p => H.eval p.y) windows A) (f : Pass J H) :
    (s.pullMarked f).Presents (fun p => J.eval p.y)
      (fun W => windows ((fun p => p.pass f) '' W)) (fun p => A (p.pass f)) := by
  obtain ⟨l, hl⟩ := h
  let T := GeneralLinearGroup.map (PowerSeries.map f.ψ) l.T
  have coeffs {K : Type} [Field K] (ψ : J.A →+* K) (i j : s.n) :
      PowerSeries.map ψ (T.val i j) = PowerSeries.map (ψ.comp f.ψ) (l.T.val i j) := by
    change PowerSeries.map ψ (PowerSeries.map f.ψ _) = _
    ext
    simp only [PowerSeries.coeff_map, RingHom.comp_apply]
  have flag {K : Type} [Field K] (ψ : J.A →+* K) :
      (s.pullMarked f).flag K ψ = framed (spec ψ T.val) l.deg := by
    change s.flag K (ψ.comp f.ψ) = _
    have eq : spec ψ T.val = spec (ψ.comp f.ψ) l.T.val :=
      Matrix.ext fun i j => congrArg (algebraMap K⟦X⟧ K⸨X⸩) (coeffs ψ i j)
    rw [eq, l.flag]
  refine ⟨⟨l.m, l.order, l.deg, T, flag⟩, fun W hw => ?_⟩
  obtain ⟨U, ρ, pos, ⟨ht, r, C, hr, hC, hb⟩, read⟩ := hl _ hw
  refine ⟨fun p => U (p.pass f), ρ, pos, ⟨?_, r, C, hr, hC, ?_⟩, ?_⟩
  · intro p hp i j
    have eq : H.eval (p.pass f).y = (J.eval p.y).comp f.ψ := Pass.eval_lift f p.y
    exact (ht (p.pass f) ⟨p, hp, rfl⟩ i j).trans
      ((congrArg (fun ψ => PowerSeries.map ψ (l.T.val i j)) eq).trans
        (coeffs (J.eval p.y) i j).symm)
  · exact fun p hp => hb (p.pass f) ⟨p, hp, rfl⟩
  · exact fun p hp => read (p.pass f) ⟨p, hp, rfl⟩

namespace Ordinary

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d D E : Subtype P}
    {N : Generators d} {B : Tests N}

/-- Pull back the original chart through every pass, keeping the full index
identification in the specified reading, including for an empty chain. -/
theorem RefinementChain.presents (l : RefinementChain D E)
    {s : Input D.1.A (EmbeddingReturn D.1)}
    {windows : Set (EmbeddingReturn D.1) → Prop}
    {A : EmbeddingReturn D.1 → ℂ → ModuleFlag ℂ s.n}
    (h : s.Presents (Plan.evaluations D.1) windows A)
    {windows' : Set (EmbeddingReturn E.1) → Prop}
    (image : ∀ W, windows' W → windows (l.back '' W))
    {A' : EmbeddingReturn E.1 → ℂ → ModuleFlag ℂ (l.pull s).n}
    (agree : ∀ p z, (⟨(l.pull s).n, A' p z⟩ : Σ n : FI, ModuleFlag ℂ n) =
      ⟨s.n, A (l.back p) z⟩) :
    (l.pull s).Presents (Plan.evaluations E.1) windows' A' := by
  induction l with
  | nil =>
    change EmbeddingReturn _ → ℂ → ModuleFlag ℂ s.n at A'
    have e : A' = A := funext fun p => funext fun z =>
      eq_of_heq (Sigma.mk.inj (agree p z)).2
    subst A'
    obtain ⟨c, hc⟩ := h
    refine ⟨c, fun W hW => hc W ?_⟩
    simpa only [back, Set.image_id] using image W hW
  | @step D E F i r ih =>
    let f := Desk.arrow (show D.1 ≤ E.1 from i)
    refine ih (h.pullMarked f) (fun W hW => ?_) agree
    rw [Set.image_image]
    exact image W hW

/-- A chart for the original two detector walks suffices on the terminal
desk. The active slope is evaluated at the projected return. -/
theorem PairRequest.present_walk (q : PairRequest B E)
    {windows : Set (EmbeddingReturn q.D.1) → Prop}
    {windows' : Set (EmbeddingReturn E.1) → Prop}
    (image : ∀ W, windows' W → windows (q.chain.back '' W))
    (h : q.ray.input.Presents (Plan.evaluations q.D.1) windows (fun p z =>
      let x := (q.w.give (p.pass q.f)).y
      let a := Pi.single q.axis (q.D.1.eval p.y q.slope)
      ModuleFlag.tensor (q.Y.hodge (q.Y.walk x a z)) (dualF (q.Y.hodge (q.Y.walk x 0 z))))) :
    q.input.Presents (Plan.evaluations E.1) windows' (Requests.Assembly.pair.{z,v} q).walk :=
  q.chain.presents h image (Requests.Assembly.walk_pair q)

end Ordinary
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
