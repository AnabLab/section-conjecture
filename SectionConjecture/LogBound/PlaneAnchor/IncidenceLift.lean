import OAI.NumberTheory.Transcendence.Geo.Along.Naive

/-!
# Extending a class with prescribed incidence coordinates
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Cell

/-- If all marks lie on an open and the underlying class extends across
its complement, the relative class extends too, with that prescribed
underlying extension. The argument needs only the commutative square
with identical source. -/
theorem incidence_lift {K : Type} [CommRing K] {M V X : Cell (SchFT K)}
    (f : M ⟶ V) (g : M ⟶ X) (j : V ⟶ X) (h : 𝟙 M ≫ g = f ≫ j)
    (a : (cone f).HN 1) (b : X.HN 1)
    (he : pullN 1 (inCone f) a = pullN 1 j b) :
    ∃ z : (cone g).HN 1, pullN 1 (coneMap f g (𝟙 M) j h) z = a ∧
      pullN 1 (inCone g) z = b := by
  have Lf := coneLES (Geo.N K) f
  have Lg := coneLES (Geo.N K) g
  have sq := coneLES_naturality (Geo.N K) f g (𝟙 M) j h
  have h01 : (0 : ℤ) + 1 = 1 := rfl
  have he' : (pull (Geo.N K) (inCone f)).H 1 a = (pull (Geo.N K) j).H 1 b := he
  -- `b` restricts to zero on `M`, so it comes from the cone of `g`.
  have hgb : (pull (Geo.N K) g).H 1 b = 0 := by
    have hsq := DFunLike.congr_fun (sq.comm_g 1) b
    simp only [AddMonoidHom.comp_apply, pull_id, Cx.id_H, AddMonoidHom.id_apply] at hsq
    rw [← hsq, ← he']
    exact (Lf.mid 1).apply_apply_eq_zero a
  obtain ⟨z₀, hz₀⟩ := ((Lg.mid 1) b).mp hgb
  -- The error between `a` and the restriction of `z₀` vanishes on `V`.
  have hnat := DFunLike.congr_fun (sq.comm_f 1) z₀
  simp only [AddMonoidHom.comp_apply] at hnat
  have he0 : (pull (Geo.N K) (inCone f)).H 1
      (a - (pull (Geo.N K) (coneMap f g (𝟙 M) j h)).H 1 z₀) = 0 := by
    rw [map_sub, hnat, hz₀, he', sub_self]
  -- So the error is a connecting class `δ_f c`, the restriction of `δ_g c`.
  obtain ⟨c, hc⟩ := ((Lf.left h01) _).mp he0
  have hδ := DFunLike.congr_fun (sq.comm_δ h01) c
  simp only [AddMonoidHom.comp_apply, pull_id, Cx.id_H, AddMonoidHom.id_apply] at hδ
  refine ⟨z₀ + coneδ (Geo.N K) g h01 c, ?_, ?_⟩
  · change (pull (Geo.N K) (coneMap f g (𝟙 M) j h)).H 1
      (z₀ + coneδ (Geo.N K) g h01 c) = a
    rw [map_add, ← hδ, hc, add_sub_cancel]
  · change (pull (Geo.N K) (inCone g)).H 1 (z₀ + coneδ (Geo.N K) g h01 c) = b
    rw [map_add, hz₀, (Lg.left h01).apply_apply_eq_zero, add_zero]

end SectionConjecture.LogBound.PlaneAnchor.Relative
