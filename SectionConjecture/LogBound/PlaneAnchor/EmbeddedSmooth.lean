import OAI.NumberTheory.Transcendence.Geo.An.CutOut
import OAI.NumberTheory.Transcendence.Geo.Smooth.Lift

/-!
# Smoothness from lifting projective coordinates

Prefix II of #2920, before the finite covers of trmark 193–220.
Use a representative of the projective image over the local ring and
lift its coordinates, then check both projections of the embedded point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry MvPolynomial

/-- The local lifting property of a plane equation makes its family smooth. -/
theorem smooth_plane_of_lift {R : Type} [CommRing R] [IsNoetherianRing R]
    (Z : PSpace.Embedded (Sp R) (Fin 3)) (P : MvPolynomial (Fin 3) R)
    (he : Z.Equations (fun _ : Unit => P))
    (lift : ∀ {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
      (q : B →+* A) [IsLocalHom q], Function.Surjective q → RingHom.ker q ^ 2 = ⊥ →
      ∀ (f : R →+* B) (v : Fin 3 → A), PSpace.Unimod v → eval₂ (q.comp f) v P = 0 →
        ∃ w : Fin 3 → B, q ∘ w = v ∧ PSpace.Unimod w ∧ eval₂ f w P = 0) :
    Smooth Z.π := by
  rw [Scheme.Hom.smooth_iff_forall_smoothAt]
  intro x
  refine Scheme.Hom.coord_empty.mp (Scheme.Hom.Coord.of_lift Empty.elim (Z.π.fpAt x) ?_)
  intro A B _ _ _ _ q _ hq hsq b a _ ha _ _
  obtain ⟨f, rfl⟩ : ∃ f, Sp.pt f = b := Sp.ptEquiv.symm.surjective b
  rw [Sp.pt_map] at ha
  obtain ⟨v, hv⟩ := PSpace.exists_rep (Z.j.pt a)
  have hm : Z.j.pt a ∈ Z.image (Sp.pt (q.comp f)) :=
    Z.mem_image_iff.mpr ⟨a, ha.symm, rfl⟩
  have hvP : eval₂ (q.comp f) v P = 0 := by
    simpa only [Sp.toRingHom_pt] using (he (Sp.pt (q.comp f)) hv).mp hm ()
  obtain ⟨w, hw, hwu, hwP⟩ := lift q hq hsq f v hv.unimod hvP
  have hwrep := PSpace.rep_ofVec w hwu
  have hwmem : PSpace.ofVec w hwu ∈ Z.image (Sp.pt f) := by
    refine (he (Sp.pt f) hwrep).mpr fun _ => ?_
    simpa only [Sp.toRingHom_pt] using hwP
  obtain ⟨c, hc, hcj⟩ := Z.mem_image_iff.mp hwmem
  refine ⟨c, Z.pt_ext ?_ ?_, hc, nofun⟩
  · rw [Scheme.pt.pt_map, hc, Sp.pt_map, ha]
  · rw [Scheme.pt.pt_map, hcj]
    rw [← hw] at hv
    exact (hwrep.map q).unique hv

end SectionConjecture.LogBound.PlaneAnchor
