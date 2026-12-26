import SectionConjecture.LogBound.PlaneAnchor.NodeChart
import SectionConjecture.LogBound.PlaneAnchor.ChartDensity

/-!
# Switching the two branches of a nodal chart

Switch the ordering for the entire family so both face comparisons still
hold. The smoothing unit stays fixed and the logarithmic density changes sign.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology

/-- Exchange the two node coordinates, leaving the original plane coordinates fixed. -/
def Chart.swap {S G : Type} (C : Chart S G) : Chart S G where
  uv := Prod.swap ∘ C.uv
  xy := fun t => C.xy (t.1, t.2.swap)
  h := C.h

private def flipAxes (T : Type) [NormedAddCommGroup T] [NormedSpace ℂ T] :
    (T × ℂ × ℂ) →L[ℂ] (T × ℂ × ℂ) :=
  (ContinuousLinearMap.id ℂ T).prodMap
    (ContinuousLinearEquiv.prodComm ℂ ℂ ℂ).toContinuousLinearMap

private theorem flip_tendsto {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T] (p : T) :
    Tendsto (fun t : T × ℂ × ℂ => (t.1, t.2.swap)) (𝓝 (p, 0)) (𝓝 (p, 0)) :=
  (flipAxes T).continuous.tendsto (p, 0)

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {F : Pencil S G} {p : S} {a : S → ℂ × ℂ} {C : Chart S G} {g : G}

/-- Swapping the branches preserves the equation and the inverse identities. -/
theorem Chart.At.swap (hc : C.At F p a g) : C.swap.At F p a g where
  forward :=
    ((ContinuousLinearEquiv.prodComm ℂ ℂ ℂ).toContinuousLinearMap.analyticAt _).comp hc.forward
  inverse := hc.inverse.comp (f := flipAxes (S × G × ℂ))
    ((flipAxes (S × G × ℂ)).analyticAt ((p, g, 0), 0))
  unit := hc.unit
  nonzero := hc.nonzero
  left := hc.left
  right := by
    filter_upwards [(flip_tendsto (p, g, (0 : ℂ))).eventually hc.right] with t ht
    exact congrArg Prod.swap ht
  equation := by
    filter_upwards [(flip_tendsto (p, g, (0 : ℂ))).eventually hc.equation] with t ht
    exact ht.trans (congrArg (· - t.1.2.2 * C.h t.1) (mul_comm t.2.2 t.2.1))
  face := hc.face

/-- A consistent switch at every value of the free coefficient preserves face agreement. -/
def Charts.swap (A : Charts F p a) : Charts F p a where
  chart g := (A.chart g).swap
  valid g := (A.valid g).swap
  forward g := (A.forward g).mono fun _ h => congrArg Prod.swap h
  inverse g := (flip_tendsto (p, g)).eventually (A.inverse g)

/-- The ordered vertical Jacobian changes sign when the two axes are exchanged. -/
theorem Chart.swap_density (C : Chart S G) (B : (S × G × ℂ) × ℂ × ℂ → ℂ)
    {t : (S × G × ℂ) × ℂ × ℂ} (ht : DifferentiableAt ℂ C.xy (t.1, t.2.swap)) :
    C.swap.density B t = -(C.density B (t.1, t.2.swap)) := by
  let D := fderiv ℂ C.xy (t.1, t.2.swap)
  have hd : HasFDerivAt C.xy D (t.1, t.2.swap) := ht.hasFDerivAt
  have hs : HasFDerivAt C.swap.xy (D.comp (flipAxes (S × G × ℂ))) t :=
    hd.comp (g := C.xy) (f := flipAxes (S × G × ℂ)) t (flipAxes (S × G × ℂ)).hasFDerivAt
  unfold Chart.density Node.density jacobian
  rw [hs.fst.fderiv, hs.snd.fderiv, hd.fst.fderiv, hd.snd.fderiv, div_one, div_one]
  let c := B (t.1, C.xy (t.1, t.2.swap))
  change c * ((D (0, 0, 1)).1 * (D (0, 1, 0)).2 - (D (0, 1, 0)).1 * (D (0, 0, 1)).2) =
    -(c * ((D (0, 1, 0)).1 * (D (0, 0, 1)).2 - (D (0, 0, 1)).1 * (D (0, 1, 0)).2))
  rw [← mul_neg, neg_sub]

end SectionConjecture.LogBound.PlaneAnchor.Node
