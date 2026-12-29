import SectionConjecture.LogBound.PlaneAnchor.CentralFamily
import OAI.NumberTheory.Transcendence.Geo.An.CP

/-!
# The two branches and the projective image on the central fibre

The joining component maps injectively even at the attachments. Every
point in the normalization on the joining component over a node lies
on its false branch. The other branch is always on the curve.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory PlaneEquation MvPolynomial
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems

namespace IncidenceSpread

variable {H : Hall} (I : IncidenceSpread H) (s : (Sp H.A).pt ℂ)

/-- The true branch is on the curve, also at the two distinguished nodes. -/
theorem true_branch_curve (e : I.E.pt s) :
    (I.branch true).an s e ∈ Set.range (I.c.an s) := by
  obtain ⟨(((z | z) | z) | z), rfl⟩ := (I.hE s).surjective e
  · exact ⟨(I.r true).an s z, DFunLike.congr_fun (SFT.an_comm s (I.ho true).symm) z⟩
  · exact ⟨I.b.an s z, DFunLike.congr_fun (SFT.an_comm s I.haC.symm) z⟩
  · exact ⟨I.Q.an s z, DFunLike.congr_fun (SFT.an_comm s I.hQC.symm) z⟩
  · exact ⟨I.P.an s z, DFunLike.congr_fun (SFT.an_comm s I.hPC.symm) z⟩

/-- Restricting the normalization map to the joining component loses no points. -/
theorem line_injective : Function.Injective ((I.l ≫ I.π).an s) := by
  have atNode (e : I.E.pt s) (x : I.J.pt s) (h : I.π.an s (I.l.an s x) = I.i.an s e) :
      (I.branch false).an s e = I.l.an s x := by
    obtain ⟨b, hb, -⟩ := I.onNodes s e _ h
    cases b
    · exact hb
    · obtain ⟨y, hy⟩ := I.true_branch_curve s e
      have bad : Sum.inl y = Sum.inr x := (I.hN s).injective (hy.trans hb)
      contradiction
  intro x y h
  rw [SFT.comp_an, ContinuousMap.comp_apply, ContinuousMap.comp_apply] at h
  apply Sum.inr.inj (α := I.C.pt s)
  apply (I.hN s).injective
  by_cases hx : I.π.an s (I.l.an s x) ∈ Set.range (I.i.an s)
  · obtain ⟨e, he⟩ := hx
    exact (atNode e x he.symm).symm.trans (atNode e y (h.symm.trans he.symm))
  · exact (I.offNodes s _ hx).unique rfl h.symm

end IncidenceSpread

namespace PlaneSpread.Source.Restriction

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
  {d : ℕ} {W : S.Source d} (r : W.Restriction J) (x : J.Pt)

/-- The central projective coordinates at a point before choosing a mark over it. -/
def planeView : C(r.I.Z.pt (J.seat x), CP (Fin 3)) :=
  ⟨fun z => (model W.a).incl ((W.m.hom.an _) (r.z.pt z)),
    ((model W.a).j.continuous_pt.comp
      (W.m.hom.hom.continuous_pt.comp r.z.hom.continuous_pt)).comp continuous_subtype_val⟩

theorem planeView_injective : Function.Injective (r.planeView x) := by
  apply ((model W.a).injective_incl _).comp
  exact W.m.hom.pt_bijective.1.comp r.z.pt_bijective.1

theorem planeView_mem (z : r.I.Z.pt (J.seat x)) :
    r.planeView x z ∈ (model ((x.toRingHom.comp r.p.ψ) ∘ W.a)).image (Sp.pt (RingHom.id ℂ)) := by
  obtain ⟨v, hv⟩ := PSpace.exists_rep (r.planeView x z)
  have h : r.planeView x z ∈ (model W.a).image ((Sp.map r.p.ψ).pt (J.seat x)) :=
    ⟨W.m.hom.an _ (r.z.pt z), rfl⟩
  rw [point_iff _ _ hv, eval₂_eq_eval_map, map_form] at h ⊢
  rw [show J.seat x = Sp.pt x.toRingHom from rfl, Sp.map_pt, Sp.toRingHom_pt] at h
  simpa only [Sp.toRingHom_pt, RingHom.id_comp, Function.comp_def, RingHom.id_apply] using h

end PlaneSpread.Source.Restriction
end SectionConjecture.LogBound.PlaneAnchor.Relative
