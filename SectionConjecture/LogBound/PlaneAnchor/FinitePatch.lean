import SectionConjecture.LogBound.PlaneAnchor.ProperPatch
import SectionConjecture.LogBound.PlaneAnchor.PlanePatchPoints
import SectionConjecture.LogBound.PlaneAnchor.PlaneGenerators

/-!
# Finiteness in the coordinates of the given projection

Use the two ratios on the actual base change of the plane curve.
They still generate the coordinate ring even when the fibre is singular.
-/
set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory MvPolynomial PlaneEquation PlaneTest

variable {R : Type} [CommRing R] [IsNoetherianRing R] {d : ℕ}
    (a : Terms d → R) {V C D : SchFT ℂ} {σ : R →+* ℂ}
    (t : SFT.Cart (Sp.map σ) D (model a).sft)

/-- Testing a section on the closed points of the reduced source suffices. -/
private theorem equal_on_points [IsReduced V.X] {x y : Γ(V.X, ⊤)}
    (h : ∀ p : V.ratPt, p.val.evalΓ x = p.val.evalΓ y) : x = y := by
  apply sub_eq_zero.mp
  apply eq_zero_of_basicOpen_eq_bot
  by_contra hn
  obtain ⟨p, hp⟩ := SFT.exists_ratPt_mem (X := V)
    (Z := V.X.basicOpen (x - y)) (by
      by_contra hempty
      apply hn
      exact le_bot_iff.mp fun z hz => (hempty ⟨z, hz⟩).elim)
    (V.X.basicOpen (x - y)).isOpen.isLocallyClosed
  change p.val.support ∈ V.X.basicOpen (x - y) at hp
  rw [Scheme.pt.support_basicOpen_iff_evalΓ, map_sub, h, sub_self] at hp
  exact not_isUnit_zero hp

private theorem patch_point_iff (w : D.ratPt) :
    let b := SFT.cart (patch a 1) (Sp.map σ)
    w ∈ Set.range (b.liftMap t (incl a 1)).pt ↔
      ∃ z : Fin 2 → ℂ, PSpace.Rep ((model a).j.pt (t.hom.pt w.val)) ![z 1, 1, z 0] := by
  let b := SFT.cart (patch a 1) (Sp.map σ)
  let f := b.liftMap t (incl a 1)
  have comm := b.comm_liftMap t (incl a 1)
  constructor
  · rintro ⟨x, rfl⟩
    have hi : PSpace.InChart ((model a).j.pt (t.hom.pt (f.pt x).val)) 1 := by
      change PSpace.InChart ((model a).j.pt (t.pt (f.pt x)).val) 1
      rw [comm.pt]
      exact inChart_patch a (b.pt x).val
    let v := PSpace.normVec 1 ((model a).j.pt (t.hom.pt (f.pt x).val))
    refine ⟨![v 2, v 0], ?_⟩
    have eq : (![v 0, 1, v 2] : Fin 3 → ℂ) = v := by
      funext i
      fin_cases i
      · rfl
      · exact hi.normVec_self.symm
      · rfl
    exact eq.symm ▸ hi.rep
  · rintro ⟨z, hz⟩
    have inY : ⊤ ≤ (t.pt w).val.hom ⁻¹ᵁ chartOpen a 1 :=
      hz.inChart_iff.mpr (show IsUnit ((![z 1, 1, z 0] : Fin 3 → ℂ) 1) from isUnit_one)
    let x : (patch a 1).X.pt ℂ := ⟨(chartOpen a 1).liftHom (t.pt w).val.hom inY⟩
    have ex : (incl a 1).hom.pt x = (t.pt w).val :=
      Scheme.pt.ext ((chartOpen a 1).liftHom_ι _ inY)
    have ov : (patch a 1).π.pt x = (Sp.map σ).pt (Sp.pt (RingHom.id ℂ)) := by
      rw [← (incl a 1).over, Scheme.pt.pt_comp, ex]
      exact (t.pt w).property
    obtain ⟨y, hy⟩ := (b.pt_bijective (s := Sp.pt (RingHom.id ℂ))).2 ⟨x, ov⟩
    refine ⟨y, t.pt_bijective.1 ?_⟩
    rw [comm.pt, hy]
    exact Subtype.ext ex

/-- Pull back the original affine plane chart along the proper map and
use the two existing regular functions as its coordinates. -/
theorem finite_projection_chart [IsProper C.π] [IsAffine V.X] [IsReduced V.X]
    (q : C ⟶ D) (j : V ⟶ C) [IsOpenImmersion j.hom]
    (x y : Γ(V.X, ⊤))
    (read : ∀ v : V.ratPt, PSpace.Rep
      ((model a).j.pt (t.hom.pt (q.pt (j.pt v)).val))
      ![v.val.evalΓ y, 1, v.val.evalΓ x])
    (hit : ∀ w : C.ratPt, ∀ z : Fin 2 → ℂ, PSpace.Rep
      ((model a).j.pt (t.hom.pt (q.pt w).val)) ![z 1, 1, z 0] →
      ∃ v : V.ratPt, j.pt v = w) :
    (eval₂Hom (Sp.adj V.π) ![x, y]).Finite := by
  let b := SFT.cart (patch a 1) (Sp.map σ)
  let i := b.liftMap t (incl a 1)
  have oi : IsOpenImmersion i.hom :=
    MorphismProperty.of_isPullback (b.comm_liftMap t (incl a 1)).pb inferInstance
  have : IsAffine (patch a 1).X := patch_affine a _
  obtain ⟨aff, gen⟩ := plane_generators σ b _ _ (patch_presentation a).1
  have im (w : C.ratPt) : q.pt w ∈ Set.range i.pt ↔ w ∈ Set.range j.pt := by
    refine (patch_point_iff a t (q.pt w)).trans ⟨?_, ?_⟩
    · rintro ⟨z, hz⟩
      exact hit w z hz
    · rintro ⟨v, rfl⟩
      exact ⟨![v.val.evalΓ x, v.val.evalΓ y], read v⟩
  obtain ⟨g, eq, fg⟩ := finite_patch q j i im
  have ratio_at (v : V.ratPt) (l : Fin 3) :
      v.val.evalΓ (g.hom.appTop (b.hom.appTop (ratio a 1 l))) =
        (![v.val.evalΓ y, 1, v.val.evalΓ x] : Fin 3 → ℂ) l := by
    have hp : PSpace.Rep ((model a).j.pt ((incl a 1).hom.pt (b.pt (g.pt v)).val))
        ![v.val.evalΓ y, 1, v.val.evalΓ x] := by
      change PSpace.Rep ((model a).j.pt ((incl a 1).pt (b.pt (g.pt v))).val) _
      rw [← (b.comm_liftMap t (incl a 1)).pt]
      change PSpace.Rep ((model a).j.pt (t.pt ((g ≫ i).pt v)).val) _
      rw [eq]
      exact read v
    change (b.pt (g.pt v)).val.evalΓ (ratio a 1 l) = _
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, div_one] using
      eval_ratio a (b.pt (g.pt v)).val hp l
  have ex : g.hom.appTop (b.hom.appTop (ratio a 1 2)) = x :=
    equal_on_points fun v => ratio_at v 2
  have ey : g.hom.appTop (b.hom.appTop (ratio a 1 0)) = y :=
    equal_on_points fun v => ratio_at v 0
  have base : g.hom.appTop.hom.comp (Sp.adj ((patch a 1).baseChange (Sp.map σ)).π) = Sp.adj V.π := by
    ext z
    change g.hom.appTop (Sp.adj ((patch a 1).baseChange (Sp.map σ)).π z) = _
    rw [← Sp.adj_comp, g.over]
  have hf := fg.comp (RingHom.Finite.of_surjective _ gen)
  have ee : g.hom.appTop.hom ∘
      ![b.hom.appTop.hom (ratio a 1 2), b.hom.appTop.hom (ratio a 1 0)] = ![x, y] := by
    funext l
    fin_cases l
    · exact ex
    · exact ey
  convert hf using 1
  apply RingHom.ext
  intro P
  rw [RingHom.comp_apply, map_eval₂Hom, base]
  exact eval₂Hom_congr rfl ee.symm rfl

end SectionConjecture.LogBound.PlaneAnchor.Relative
