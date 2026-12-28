import SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry CategoryTheory

/-- Specialization of all coefficients gives a Cartesian square of the
chosen projective models, respecting the maps to the same projective plane. -/
theorem plane_cart {d : ℕ} {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (a : Terms d → A) (b : Terms d → B) (h : ∀ i, f (a i) = b i) :
    ∃ g : SFT.Cart (Sp.map f) (model b).sft (model a).sft,
      (model b).j = g.hom ≫ (model a).j := by
  -- Over a local ring, both fibres have the same points in the plane.
  have key : ∀ {K : Type} [CommRing K] [IsLocalRing K] (s : (Sp B).pt K)
      (y : (PSpace (Fin 3)).pt K),
      y ∈ (model b).image s ↔ y ∈ (model a).image ((Sp.map f).pt s) := by
    intro K _ _ s y
    obtain ⟨v, hv⟩ := PSpace.exists_rep y
    rw [point_iff b s hv, point_iff a _ hv, Sp.map_pt, Sp.toRingHom_pt,
      ← MvPolynomial.eval₂_map, map_form, show f ∘ a = b from funext h]
  -- Lift the specialized model into the closed subscheme `model a`.
  obtain ⟨φ, hφ⟩ := (Limits.prod.lift (model a).π (model a).j).lifts_of_localPt
    (Limits.prod.lift ((model b).π ≫ Sp.map f) (model b).j) (by
      intro K _ _ z
      obtain ⟨x, hx₁, hx₂⟩ := (model a).mem_image_iff.mp
        ((key _ _).mp ((model b).mem_image_iff.mpr ⟨z, rfl, rfl⟩))
      refine ⟨x, Scheme.pt.ext (Limits.prod.hom_ext ?_ ?_)⟩
      · simpa only [Scheme.pt.hom_pt, Category.assoc, Limits.prod.lift_fst]
          using congrArg Scheme.pt.hom hx₁
      · simpa only [Scheme.pt.hom_pt, Category.assoc, Limits.prod.lift_snd]
          using congrArg Scheme.pt.hom hx₂)
  have hπ : φ ≫ (model a).π = (model b).π ≫ Sp.map f := by
    simpa only [Category.assoc, Limits.prod.lift_fst]
      using congrArg (· ≫ Limits.prod.fst) hφ
  have hj : φ ≫ (model a).j = (model b).j := by
    simpa only [Category.assoc, Limits.prod.lift_snd]
      using congrArg (· ≫ Limits.prod.snd) hφ
  -- The lift is bijective on the fibres over every local point.
  obtain ⟨c, hc⟩ := SFT.exists_cart_of_bijective (X := (model b).sft) (Y' := (model a).sft)
    (u := Sp.map f) φ
    (fun x => ⟨φ.pt x.val, by
      rw [← Scheme.pt.pt_comp, hπ, Scheme.pt.pt_comp]
      exact congrArg _ x.property⟩)
    (fun _ => rfl) (by
      intro K _ _ s
      refine ⟨fun x y hxy => Subtype.ext ((model b).pt_ext (x.property.trans y.property.symm)
        ?_), fun y => ?_⟩
      · have := congrArg (fun p => (model a).j.pt p.val) hxy
        simpa only [← Scheme.pt.pt_comp, hj] using this
      · obtain ⟨x, hx₁, hx₂⟩ := (model b).mem_image_iff.mp
          ((key s _).mpr ((model a).mem_image_iff.mpr ⟨y.val, y.property, rfl⟩))
        refine ⟨⟨x, hx₁⟩, Subtype.ext ((model a).pt_ext ?_ ?_)⟩
        · rw [← Scheme.pt.pt_comp, hπ, Scheme.pt.pt_comp, hx₁]
          exact y.property.symm
        · rw [← Scheme.pt.pt_comp, hj, hx₂])
  exact ⟨c, by rw [hc, hj]⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
