import SectionConjecture.LogBound.PlaneAnchor.TwoComponents
import Mathlib.Topology.MetricSpace.Gluing
import Mathlib.Topology.Metrizable.Uniformity

/-! # The normalization from two separate component inclusions -/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Normalization

open OAI.NumberTheory.Transcendence Betti Analytic

/-- Switch from the component indexing used by the trace formula to the ordinary
sum, with the original component on the left. -/
private def componentSum (D J : Type) [TopologicalSpace D] [TopologicalSpace J] :
    Sigma (NormalComponent D J) ≃ₜ D ⊕ J where
  toFun z := Bool.rec (motive := fun b => NormalComponent D J b → D ⊕ J)
    Sum.inr Sum.inl z.1 z.2
  invFun := Sum.elim (@Sigma.mk Bool (NormalComponent D J) true)
    (@Sigma.mk Bool (NormalComponent D J) false)
  left_inv := by
    rintro ⟨b, x⟩
    cases b <;> rfl
  right_inv := by rintro (x | x) <;> rfl
  continuous_toFun := by
    apply continuous_sigma_iff.mpr
    intro b
    cases b
    · exact continuous_inr
    · exact continuous_inl
  continuous_invFun := continuous_sumElim.mpr ⟨continuous_sigmaMk, continuous_sigmaMk⟩

variable {D J : Type} [TopologicalSpace D] [TopologicalSpace J]

private theorem regular_sum (hd : BettiRegular D) (hj : BettiRegular J) :
    BettiRegular (D ⊕ J) := by
  have := hd.metrizable
  have := hj.metrizable
  let := TopologicalSpace.metrizableSpaceMetric D
  let := TopologicalSpace.metrizableSpaceMetric J
  let : MetricSpace (D ⊕ J) := Metric.metricSpaceSum
  apply BettiRegular.of_local
  rintro (d | j)
  · exact ⟨Set.range (Sum.inl : D → D ⊕ J), isOpen_range_inl, ⟨d, rfl⟩,
      hd.homeomorph Topology.IsEmbedding.inl.toHomeomorph⟩
  · exact ⟨Set.range (Sum.inr : J → D ⊕ J), isOpen_range_inr, ⟨j, rfl⟩,
      hj.homeomorph Topology.IsEmbedding.inr.toHomeomorph⟩

variable {E X N R : Type} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace N] [TopologicalSpace R] [Finite R] [DiscreteTopology R]
    [pd : Plots D] [pj : Plots J] [cd : CompactSpace D] [cj : CompactSpace J]
    [td : ConnectedSpace D] [tj : ConnectedSpace J]
    {node : C(E, X)} {k : C(D, X)}
    (d : C(D, N)) (j : C(J, N)) (hs : IsHomeomorph (Sum.elim d j))
    (hd : BettiRegular D) (hj : BettiRegular J) (hx : BettiRegular X)
    (dd : PureDim D 1) (dj : PureDim J 1)
    (π : C(N, X)) (g : C(R, E)) (a : C(R, N))
    (sq : Excises g a node π) (fac : π.comp d = k)

/-- Use the given normalization and branch space. The Boolean index labels
components, independently of the ordering of the two branches at a node. -/
def ofSum : Normalization node k where
  N := N
  J := J
  R := R
  plots := Bool.rec (motive := fun b => Plots (NormalComponent D J b)) pj pd
  compact := Bool.rec (motive := fun b => CompactSpace (NormalComponent D J b)) cj cd
  connected := Bool.rec (motive := fun b => ConnectedSpace (NormalComponent D J b)) tj td
  regX := hx
  regN := (regular_sum hd hj).homeomorph (IsHomeomorph.homeomorph _ hs)
  reg := Bool.rec (motive := fun b => BettiRegular (NormalComponent D J b)) hj hd
  dim := by
    intro b
    cases b
    · exact dj
    · exact dd
  inc := Bool.rec (motive := fun b => C(NormalComponent D J b, N)) j d
  split := by
    convert hs.comp (componentSum D J).isHomeomorph using 1
    funext z
    rcases z with ⟨b, x⟩
    cases b <;> rfl
  π := π
  g := g
  branches := a
  square := sq
  factor := fac

/-- The joining component is the supplied line. -/
@[simp] theorem ofSum_J :
    (ofSum d j hs hd hj hx dd dj π g a sq fac).J = J := rfl

/-- The normalization space is unchanged. -/
@[simp] theorem ofSum_N :
    (ofSum d j hs hd hj hx dd dj π g a sq fac).N = N := rfl

/-- The branch labels are unchanged. -/
@[simp] theorem ofSum_R :
    (ofSum d j hs hd hj hx dd dj π g a sq fac).R = R := rfl

/-- The true inclusion is the original component. -/
@[simp] theorem ofSum_inc_true :
    (ofSum d j hs hd hj hx dd dj π g a sq fac).inc true = d := rfl

/-- The false inclusion is the joining line. -/
@[simp] theorem ofSum_inc_false :
    (ofSum d j hs hd hj hx dd dj π g a sq fac).inc false = j := rfl

/-- The normalization map is the one in the excision square. -/
@[simp] theorem ofSum_π :
    (ofSum d j hs hd hj hx dd dj π g a sq fac).π = π := rfl

/-- The node label of a branch is unchanged. -/
@[simp] theorem ofSum_g :
    (ofSum d j hs hd hj hx dd dj π g a sq fac).g = g := rfl

/-- The branch inclusion is the one in the excision square. -/
@[simp] theorem ofSum_branches :
    (ofSum d j hs hd hj hx dd dj π g a sq fac).branches = a := rfl

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Normalization
