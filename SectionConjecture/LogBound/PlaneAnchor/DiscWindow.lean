import SectionConjecture.LogBound.PlaneAnchor.DiscDerivative
import SectionConjecture.LogBound.PlaneAnchor.ShortConnector

/-!
# Open sets in the plane for regular arcs

The whole coordinate disc lies in one uniqueness neighbourhood, over one
base neighbourhood. Thus an arc on a nearby fibre can be tested for inclusion
by open conditions on its original affine plane coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc.LocalDisc

open Metric Filter Set Topology

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {F : B × ℂ × ℂ → ℂ} {p : B} {z : ℂ × ℂ} {k : ℂ × ℂ →L[ℂ] ℂ}

/-- A neighbourhood of the reference point with a single parametrization
on all the nearby fibres, as small as required for the integrands. -/
structure Window (D : LocalDisc F p z k) where
  U : Set B
  V : Set (ℂ × ℂ)
  r : ℝ
  base : IsOpen U
  plane : IsOpen V
  initial : p ∈ U
  centre : z ∈ V
  pos : 0 < r
  regular : ∀ s ∈ U, ∀ t ∈ ball (k z) r, D.Regular (s,t)
  inside : ∀ s ∈ U, ∀ t ∈ ball (k z) r, D.xy (s,t) ∈ V
  unique : ∀ s ∈ U, ∀ x ∈ V, F (s,x) = 0 → D.xy (s,k x) = x

theorem window (D : LocalDisc F p z k) (hf : AnalyticAt ℂ F (p,z)) (hd : det k F (p,z) ≠ 0)
    {R : ℝ} (hr : 0 < R) {O : Set (ℂ × ℂ)} (ho : IsOpen O) (hz : z ∈ O) :
    ∃ W : D.Window, W.r ≤ R ∧ W.V ⊆ O := by
  obtain ⟨U, hu, V, hv, hh⟩ := mem_nhds_prod_iff.mp D.unique
  obtain ⟨V',hV,hV',hz'⟩ := _root_.mem_nhds_iff.mp (inter_mem hv (ho.mem_nhds hz))
  have hi := D.analytic.continuousAt.eventually
    (hV'.eventually_mem (show D.xy (p,k z) ∈ V' by rwa [D.centre]))
  obtain ⟨A,ha,Z,hZ,h⟩ := mem_nhds_prod_iff.mp ((D.regular hf hd).and hi)
  obtain ⟨U',hU,hU',hp⟩ := _root_.mem_nhds_iff.mp (inter_mem hu ha)
  obtain ⟨r,hr',hsub⟩ := Metric.mem_nhds_iff.mp hZ
  have H (s) (hs : s ∈ U') (t) (ht : t ∈ ball (k z) (min r R)) :=
    h (a := (s,t)) ⟨(hU hs).2, hsub (ball_subset_ball (min_le_left _ _) ht)⟩
  refine ⟨⟨U', V', min r R, hU', hV', hp, hz', lt_min hr' hr, fun s hs t ht =>
    (H s hs t ht).1, fun s hs t ht => (H s hs t ht).2, ?_⟩, min_le_right _ _, fun x hx =>
      (hV hx).2⟩
  exact fun s hs x hx => hh (a := (s,x)) ⟨(hU hs).1, (hV hx).1⟩

namespace Window

variable {D : LocalDisc F p z k} (W : D.Window)

/-- This condition on the original point is open in the ambient plane. -/
def domain : Set (ℂ × ℂ) := W.V ∩ k ⁻¹' ball (k z) W.r

theorem isOpen : IsOpen W.domain := W.plane.inter (isOpen_ball.preimage k.continuous)

theorem mem : z ∈ W.domain := ⟨W.centre, mem_ball_self W.pos⟩

theorem eqn {s : B} (hs : s ∈ W.U) {t : ℂ} (ht : t ∈ ball (k z) W.r) :
    k (D.xy (s,t)) = t ∧ F (s,D.xy (s,t)) = 0 :=
  (W.regular s hs t ht).equation.self_of_nhds

theorem maps {s : B} (hs : s ∈ W.U) {t : ℂ} (ht : t ∈ ball (k z) W.r) :
    D.xy (s,t) ∈ W.domain :=
  ⟨W.inside s hs t ht, show k (D.xy (s,t)) ∈ ball (k z) W.r by rwa [(W.eqn hs ht).1]⟩

/-- A constant value of the projection continues each subdivision point
analytically, including those in an overlap with another window. -/
theorem section_at {x : ℂ × ℂ} (hx : x ∈ W.domain) (he : F (p,x) = 0) :
    AnalyticAt ℂ (fun s => D.xy (s,k x)) p ∧ D.xy (p,k x) = x ∧
      ∀ᶠ s in 𝓝 p, F (s,D.xy (s,k x)) = 0 ∧ D.xy (s,k x) ∈ W.domain := by
  refine ⟨(W.regular p W.initial (k x) hx.2).disc.comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl,
    W.unique p W.initial x hx.1 he, ?_⟩
  filter_upwards [W.base.mem_nhds W.initial] with s hs
  exact ⟨(W.eqn hs hx.2).2, W.maps hs hx.2⟩

end Window

end SectionConjecture.LogBound.PlaneAnchor.Arc.LocalDisc
