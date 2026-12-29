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

theorem curve_injective : Function.Injective (I.c.an s) :=
  fun _ _ h => Sum.inl.inj ((I.hN s).injective h)

variable {s}

theorem curve_ne_line (y : I.C.pt s) (x : I.J.pt s) : I.c.an s y ≠ I.l.an s x :=
  fun h => Sum.inl_ne_inr ((I.hN s).injective (a₁ := .inl y) (a₂ := .inr x) h)

/-- Both branches of a self-node are on the curve. At an attachment the true branch is the
labelled point of the curve and the false branch is on the joining line. -/
theorem node_cases (e : I.E.pt s) :
    (∃ w, ∀ b, (I.branch b).an s e = I.c.an s ((I.r b).an s w)) ∨
    ∃ y x, (I.branch true).an s e = I.c.an s y ∧ (I.branch false).an s e = I.l.an s x ∧
      ((∃ w, y = I.b.an s w) ∨ (∃ w, y = I.Q.an s w) ∨ ∃ w, y = I.P.an s w) := by
  obtain ⟨(((w | w) | w) | w), rfl⟩ := (I.hE s).surjective e
  · exact .inl ⟨w, fun b => DFunLike.congr_fun (SFT.an_comm s (I.ho b)) w⟩
  · exact .inr ⟨_, _, DFunLike.congr_fun (SFT.an_comm s I.haC) w,
      DFunLike.congr_fun (SFT.an_comm s I.haJ) w, .inl ⟨w, rfl⟩⟩
  · exact .inr ⟨_, _, DFunLike.congr_fun (SFT.an_comm s I.hQC) w,
      DFunLike.congr_fun (SFT.an_comm s I.hQJ) w, .inr (.inl ⟨w, rfl⟩)⟩
  · exact .inr ⟨_, _, DFunLike.congr_fun (SFT.an_comm s I.hPC) w,
      DFunLike.congr_fun (SFT.an_comm s I.hPJ) w, .inr (.inr ⟨w, rfl⟩)⟩

/-- Two points of the normalization with the same image are equal or the two branches
of a node. -/
theorem fibre_cases {y y' : I.N.pt s} (h : I.π.an s y = I.π.an s y') :
    y = y' ∨ ∃ e b, (I.branch b).an s e = y ∧ (I.branch !b).an s e = y' := by
  by_cases hz : I.π.an s y ∈ Set.range (I.i.an s)
  · obtain ⟨e, he⟩ := hz
    obtain ⟨b, hb, -⟩ := I.onNodes s e y he.symm
    obtain ⟨b', hb', -⟩ := I.onNodes s e y' (h.symm.trans he.symm)
    by_cases hbb : b' = b
    · exact .inl (hb.symm.trans (hbb ▸ hb'))
    · exact .inr ⟨e, b, hb, (Bool.eq_not.mpr hbb) ▸ hb'⟩
  · exact .inl ((I.offNodes s _ hz).unique rfl h.symm)

/-- Two points of the curve with the same image are equal or the two branches
of a self-node. -/
theorem curve_fibre {y y' : I.C.pt s} (h : (I.c ≫ I.π).an s y = (I.c ≫ I.π).an s y') :
    y = y' ∨ ∃ w b, y = (I.r b).an s w ∧ y' = (I.r !b).an s w := by
  rw [SFT.comp_an, ContinuousMap.comp_apply, ContinuousMap.comp_apply] at h
  obtain h | ⟨e, b, hy, hy'⟩ := I.fibre_cases h
  · exact .inl (I.curve_injective s h)
  · obtain ⟨w, hw⟩ | ⟨-, x, -, hx, -⟩ := I.node_cases e
    · exact .inr ⟨w, b, I.curve_injective s (hy.symm.trans (hw b)),
        I.curve_injective s (hy'.symm.trans (hw !b))⟩
    · cases b
      · exact (I.curve_ne_line _ _ (hy.symm.trans hx)).elim
      · exact (I.curve_ne_line _ _ (hy'.symm.trans hx)).elim

/-- The points of the curve whose image is on the joining line are the attachments. -/
theorem curve_line_fibre {y : I.C.pt s} {x : I.J.pt s}
    (h : (I.c ≫ I.π).an s y = (I.l ≫ I.π).an s x) :
    (∃ w, y = I.b.an s w) ∨ (∃ w, y = I.Q.an s w) ∨ ∃ w, y = I.P.an s w := by
  rw [SFT.comp_an, SFT.comp_an, ContinuousMap.comp_apply, ContinuousMap.comp_apply] at h
  obtain h | ⟨e, b, hy, hx⟩ := I.fibre_cases h
  · exact (I.curve_ne_line _ _ h).elim
  · obtain ⟨w, hw⟩ | ⟨y', x', hy', hx', label⟩ := I.node_cases e
    · exact (I.curve_ne_line _ _ ((hw !b).symm.trans hx)).elim
    · cases b
      · exact (I.curve_ne_line _ _ (hy.symm.trans hx')).elim
      · rwa [I.curve_injective s (hy.symm.trans hy')]

/-- The curve and the joining line cover the plane curve. -/
theorem plane_hit (z : I.Z.pt s) :
    (∃ y, (I.c ≫ I.π).an s y = z) ∨ ∃ x, (I.l ≫ I.π).an s x = z := by
  have h : ∃ y, I.π.an s y = z := by
    by_cases hz : z ∈ Set.range (I.i.an s)
    · obtain ⟨e, rfl⟩ := hz
      exact ⟨(I.branch true).an s e, by rw [← I.branch_π true, SFT.comp_an]; rfl⟩
    · exact (I.offNodes s z hz).exists
  obtain ⟨y, rfl⟩ := h
  obtain ⟨(y | x), rfl⟩ := (I.hN s).surjective y
  · exact .inl ⟨y, by rw [SFT.comp_an]; rfl⟩
  · exact .inr ⟨x, by rw [SFT.comp_an]; rfl⟩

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

/-- Every solution of the specialized equation is the image of a point of the family. -/
theorem exists_planeView {v : Fin 3 → ℂ} (hv : PSpace.Unimod v)
    (h : eval v (form ((x.toRingHom.comp r.p.ψ) ∘ W.a)) = 0) :
    ∃ z, PSpace.Rep (r.planeView x z) v := by
  have rep := PSpace.rep_ofVec v hv
  have mem : PSpace.ofVec v hv ∈ (model W.a).image ((Sp.map r.p.ψ).pt (J.seat x)) := by
    rw [point_iff _ _ rep, eval₂_eq_eval_map, map_form]
    simpa only [show J.seat x = Sp.pt x.toRingHom from rfl, Sp.map_pt, Sp.toRingHom_pt] using h
  obtain ⟨y, hy⟩ := mem
  obtain ⟨y, rfl⟩ := W.m.hom.pt_bijective.2 y
  obtain ⟨z, rfl⟩ := r.z.pt_bijective.2 y
  rw [← hy] at rep
  exact ⟨z, rep⟩

end PlaneSpread.Source.Restriction
end SectionConjecture.LogBound.PlaneAnchor.Relative
