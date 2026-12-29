import SectionConjecture.LogBound.PlaneAnchor.CutProduct
import SectionConjecture.LogBound.PlaneAnchor.JointCylinders

/-!
# Sweeping the marked exterior towards the central fibre

The path starts on the central fibre. Traverse it in reverse to compare
the inclusion of the smooth fibre with the inclusion after collapse.
Keep the path parameter in the pullback, even when the path meets itself.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product

open scoped unitInterval

variable {S G E X O : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [TopologicalSpace O]
    {F : Pencil S G} {A : E → Chart S G} {U K V : Set (S × G × ℂ)} {r : ℝ}
    {u v : E → ℂ} {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F A U K r u v}
    (P : H.Product π j V O) (a : C(I, ↥V)) (rev : C(I, I))

/-- Trace the exterior in the pullback of the complete family along the path. -/
def sweep : C(I × O, {q : X × I // π q.1 = (a q.2).val}) where
  toFun q := ⟨(P.map (a (rev q.1), q.2), rev q.1), P.base (a (rev q.1)) q.2⟩
  continuous_toFun := by
    have h : Continuous (fun q : I × O => rev q.1) := rev.continuous.comp continuous_fst
    have hm := P.map.continuous.comp ((a.continuous.comp h).prodMk continuous_snd)
    exact (hm.prodMk h).subtype_mk (fun q => P.base (a (rev q.1)) q.2)

theorem sweep_apply (t : I) (o : O) :
    (P.sweep a rev (t, o)).val = (P.map (a (rev t), o), rev t) := rfl

/-- The exterior sweep starts on the smooth slice and ends at the image
of the same point under the prescribed collapse. -/
theorem sweep_endpoints {Y Y₀ : Type} [TopologicalSpace Y] [TopologicalSpace Y₀]
    {i : C(Y, X)} {i₀ : C(Y₀, X)}
    (D : P.Slice (a 1) i) (D₀ : P.Slice (a 0) i₀)
    (c : C(Y, Y₀)) (hc : ∀ o, c (D.old o) = D₀.old o)
    (h₀ : rev 0 = 1) (h₁ : rev 1 = 0) (o : O) :
    (P.sweep a rev (0, o)).val = (i (D.old o), 1) ∧
    (P.sweep a rev (1, o)).val = (i₀ (c (D.old o)), 0) := by
  constructor
  · rw [sweep_apply, h₀, D.eq]
  · rw [sweep_apply, h₁, hc, D₀.eq]

/-- Each labelled seam traces its own rim for the whole sweep. -/
theorem sweep_rim (t : I) (e : E × Bool) (z : Circle) :
    (P.sweep a rev (t, P.label e z)).val = (H.rim j e (a (rev t)).val z, rev t) := by
  rw [sweep_apply, P.rim]

/-- The two rim equations in the coordinates of any cylinder at this time. -/
theorem sweep_ends (t : I) {e : E} {f : C(I × Circle, ℂ × ℂ)}
    (m : (A e).Cylinder F (a (rev t)).val (u e) (v e) f) (z : Circle) :
    let h := H.sub (P.sub (a (rev t)).property)
    (P.sweep a rev (t, P.label (e, false) z)).val =
      (j (Pencil.insert h (m.lift (0, z))), rev t) ∧
    (P.sweep a rev (t, P.label (e, true) z)).val =
      (j (Pencil.insert h (m.lift (1, z))), rev t) := by
  obtain ⟨lo, hi⟩ := H.rim_lift j (P.sub (a (rev t)).property) m z
  dsimp only
  constructor
  · rw [sweep_rim, lo]
  · rw [sweep_rim, hi]

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product
