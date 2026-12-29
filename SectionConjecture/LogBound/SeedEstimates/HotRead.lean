import SectionConjecture.LogBound.SeedEstimates.SectionPorts
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.GenericPaths

/-!
# Reading the section tensor on arbitrary routes

Trmark 188–211 and 299–318. Close a route at a generic mark where it is
an embedding return. Both arithmetic transports ignore the two added sails:
on the tensor this follows by lifting each sail through the face pass
and then the corresponding nearby marking.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts

open OAI.AlgebraicGeometry.ZilberPink Availability Tangent Transport
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems

variable [Current] {H : Hall} {O : VariationTuple} (d : SectionPorts H O)
    {I : Type} [Fintype I] [DecidableEq I] (V : TensorPresentation O I)

/-- Route obtained by lifting each face projection through its nearby marking. -/
def hotRoute (s t : H.Mark) (γ : H.Route (H.loc s) (H.loc t)) :
    O.Route (d.home s) (d.home t) :=
  fun k => (d.near k).funnel.up _ _ ((d.face k).sendLift s t γ)

private theorem hotRoute_trans (s t u : H.Mark)
    (γ : H.Route (H.loc s) (H.loc t)) (δ : H.Route (H.loc t) (H.loc u)) :
    d.hotRoute s u (γ.trans δ) = (d.hotRoute s t γ).then (d.hotRoute t u δ) := by
  funext k
  have e := (d.face k).send_trans ((d.face k).loc_lift s).symm
    ((d.face k).loc_lift t).symm ((d.face k).loc_lift u).symm γ δ
  exact (congrArg ((d.near k).funnel.up _ _) e).trans ((d.near k).funnel.up_trans _ _ _ _ _)

private theorem hot_sail {s t : H.Mark} (a : Path.Homotopic.Quotient s t) :
    V.tr (d.hotRoute s t (H.sail (a.map H.loc))) = 1 := by
  apply V.tr_sail
  intro k
  let b := a.map (d.face k).lift
  refine ⟨b.map (d.near k).funnel.lift, ?_⟩
  dsimp only [hotRoute]
  rw [(d.face k).sendLift_sail]
  exact (d.near k).funnel.up_sail b

private theorem hot_return (q : EmbeddingReturn H) :
    d.route q = d.hotRoute q.x q.y q.route := by
  funext k
  exact congrArg ((d.near k).funnel.up _ _) (q.pass_route (d.face k))

/-- The embedding returns determine the integral transport on every route
between marked endpoints, before any reduction to a finite level. -/
theorem reads_hot_route {X : ArithmeticSystem 2 H I} (hX : X.Integral)
    (reads : ∀ q : EmbeddingReturn H, Motion.liftTurn (V.tr (d.route q)) = q.move X)
    (s t : H.Mark) (γ : H.Route (H.loc s) (H.loc t)) :
    hX.trZ s t γ = V.tr (d.hotRoute s t γ) := by
  obtain ⟨v, hv⟩ := H.dense_loc_injective.nonempty
  let a : Path.Homotopic.Quotient v s := ⟦PathConnectedSpace.somePath v s⟧
  let b : Path.Homotopic.Quotient t v := ⟦PathConnectedSpace.somePath t v⟧
  obtain ⟨σ, c, e⟩ := H.via_full hv hv
    (((H.sail (a.map H.loc)).trans γ).trans (H.sail (b.map H.loc)))
  let q : EmbeddingReturn H := ⟨v, v, σ.toRingHom, RingHom.ext c⟩
  have hq : q.route = ((H.sail (a.map H.loc)).trans γ).trans (H.sail (b.map H.loc)) := e
  have left : hX.trZ q.x q.y q.route = hX.trZ s t γ := by
    apply ArithmeticSystem.Integral.up_injective
    rw [hX.up_trZ, hX.up_trZ, hq, X.tr_trans _ t, X.tr_trans _ s, X.tr_sail, X.tr_sail,
      one_mul, mul_one]
  have right : V.tr (d.route q) = V.tr (d.hotRoute s t γ) := by
    rw [d.hot_return, hq, d.hotRoute_trans _ t, d.hotRoute_trans _ s, V.tr_then,
      V.tr_then, d.hot_sail V a, d.hot_sail V b, one_mul, mul_one]
  refine left.symm.trans (Eq.trans ?_ right)
  apply ArithmeticSystem.Integral.up_injective
  exact (hX.up_trZ q.x q.y q.route).trans (reads q).symm

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts
