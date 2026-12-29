import SectionConjecture.LogBound.PlaneAnchor.FibreInverse
import SectionConjecture.LogBound.PlaneAnchor.DiscTangent
import SectionConjecture.LogBound.PlaneAnchor.CommonProjection

/-!
# A coordinate disc away from the nodes

Use a linear projection which is unramified at the chosen plane point.
The local inverse of the projection paired with the plane equation gives
a disc of the curve over the original base. Its uniqueness identifies
the discs of different perturbations on the central face.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Arc

open Filter Topology

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- A parametrization by the fixed linear projection on a regular part of the pencil. -/
structure LocalDisc (F : B × ℂ × ℂ → ℂ) (p : B) (z : ℂ × ℂ) (k : ℂ × ℂ →L[ℂ] ℂ) where
  xy : B × ℂ → ℂ × ℂ
  analytic : AnalyticAt ℂ xy (p,k z)
  centre : xy (p,k z) = z
  equation : ∀ᶠ t in 𝓝 (p,k z), k (xy t) = t.2 ∧ F (t.1,xy t) = 0
  unique : ∀ᶠ t in 𝓝 (p,z), F t = 0 → xy (t.1,k t.2) = t.2

variable {F : B × ℂ × ℂ → ℂ} {p : B} {z : ℂ × ℂ} {k : ℂ × ℂ →L[ℂ] ℂ}

/-- The inverse includes the parameter. Its restriction to the zero value
of the equation tracks the point of the chosen branch. -/
theorem local_disc [FiniteDimensional ℂ B] (hF : AnalyticAt ℂ F (p,z)) (he : F (p,z) = 0)
    (hd : det k F (p,z) ≠ 0) :
    Nonempty (LocalDisc F p z k) := by
  let P := k.comp (ContinuousLinearMap.snd ℂ B (ℂ × ℂ))
  have hp : AnalyticAt ℂ P (p,z) := P.analyticAt _
  have hj := Node.fibre_injective hp hF (by rw [P.hasFDerivAt.fderiv]; exact hd)
  obtain ⟨X,hX,hl,hr⟩ := Node.fibre_inverse (hp.prod hF) hj
  change AnalyticAt ℂ X (p,k z,F (p,z)) at hX
  change ∀ᶠ t in 𝓝 (p,k z,F (p,z)), (k (X t), F (t.1,X t)) = t.2 at hr
  rw [he] at hX hr
  let ins (t : B × ℂ) := (t.1,t.2,(0 : ℂ))
  have hi : AnalyticAt ℂ ins (p,k z) := analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
  refine ⟨X ∘ ins, hX.comp_of_eq hi rfl, ?_, ?_, ?_⟩
  · have hc : X (p,k z,F (p,z)) = z := hl.self_of_nhds
    rwa [he] at hc
  · filter_upwards [hi.continuousAt.tendsto.eventually hr] with t ht
    exact Prod.mk.inj ht
  · filter_upwards [hl] with t ht h
    change X (t.1,k t.2,F t) = t.2 at ht
    rwa [h] at ht

/-- Exclude the finite list of ramified directions before choosing any chart. -/
theorem common_discs [FiniteDimensional ℂ B] {I : Type} [Finite I]
    (q : I → B) (a : I → ℂ × ℂ)
    (hf : ∀ i, AnalyticAt ℂ F (q i,a i)) (he : ∀ i, F (q i,a i) = 0)
    (hn : ∀ i, fderiv ℂ F (q i,a i) (0,0,1) ≠ 0 ∨ fderiv ℂ F (q i,a i) (0,1,0) ≠ 0) :
    ∃ k : ℂ × ℂ →L[ℂ] ℂ, k (1,0) = 1 ∧ ∀ i,
      det k F (q i,a i) ≠ 0 ∧ Nonempty (LocalDisc F (q i) (a i) k) := by
  obtain ⟨k,hk,hd⟩ := common_projection (fun i => fderiv ℂ F (q i,a i) (0,0,1))
    (fun i => fderiv ℂ F (q i,a i) (0,1,0)) hn
  exact ⟨k,hk,fun i => ⟨hd i, local_disc (hf i) (he i) (k := k) (hd i)⟩⟩

variable {B' : Type} [NormedAddCommGroup B'] [NormedSpace ℂ B']
  {F' : B' × ℂ × ℂ → ℂ} {p' : B'} {X : Type} [TopologicalSpace X] {x : X}

/-- At equal values of the projection the two restrictions are the same
point of the curve, throughout the common face. -/
theorem LocalDisc.face (D : LocalDisc F p z k) (D' : LocalDisc F' p' z k)
    {u : X → B} {u' : X → B'} (hu : Tendsto u (𝓝 x) (𝓝 p)) (hu' : Tendsto u' (𝓝 x) (𝓝 p'))
    (he : ∀ᶠ t in 𝓝 (x,z), F (u t.1,t.2) = F' (u' t.1,t.2)) :
    ∀ᶠ t in 𝓝 (x,k z), D.xy (u t.1,t.2) = D'.xy (u' t.1,t.2) := by
  have h : Tendsto (fun t : X × ℂ => (u t.1,t.2)) (𝓝 (x,k z)) (𝓝 (p,k z)) :=
    (hu.comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
  have ht : Tendsto (fun t : X × ℂ => D.xy (u t.1,t.2)) (𝓝 (x,k z)) (𝓝 z) := by
    simpa only [Function.comp_def, D.centre] using D.analytic.continuousAt.tendsto.comp h
  filter_upwards [h.eventually D.equation, (continuousAt_fst.tendsto.prodMk_nhds ht).eventually he,
    ((hu'.comp continuousAt_fst.tendsto).prodMk_nhds ht).eventually D'.unique] with t e h₁ h₂
  have r : D'.xy (u' t.1,k (D.xy (u t.1,t.2))) = D.xy (u t.1,t.2) := h₂ (h₁.symm.trans e.2)
  rw [show k (D.xy (u t.1,t.2)) = t.2 from e.1] at r
  exact r.symm

end SectionConjecture.LogBound.PlaneAnchor.Arc
