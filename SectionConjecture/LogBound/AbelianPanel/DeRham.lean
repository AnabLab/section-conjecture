import SectionConjecture.LogBound.AbelianPanel.Base
import SectionConjecture.LogBound.AbelianPanel.Cone

/-!
# The de Rham frame for the abelian generator

Apply the cone sequence to the zero and moving sections. The first vector
is the boundary of the constant one. The images of the other vectors are
the pullbacks of the chosen ground-field basis.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Module

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)}
  (Y : G.pt (Sp.pt (algebraMap H.E H.A)))

/-- The absolute projection is surjective with kernel the boundary line. -/
theorem abelian_exact (hG : G.AbVar) :
    Function.Injective (boundary (sectionOf G 0) (sectionOf G Y)) ∧
    Function.Exact (boundary (sectionOf G 0) (sectionOf G Y))
      (restrictN (sectionOf G 0) (sectionOf G Y)) ∧
    Function.Surjective (restrictN (sectionOf G 0) (sectionOf G Y)) := by
  obtain ⟨d⟩ := abelian_zero G hG
  obtain ⟨b, -⟩ := pointFrame H
  exact cone_exact _ _ b d (point_one H)

/-- An adapted frame for the relative group, with an arbitrary prescribed
absolute frame over the number field. -/
theorem abelian_basis {ι : Type} (hG : G.AbVar) (d : Basis ι H.E ((single G.alg).HN 1)) :
    ∃ b : Basis (Unit ⊕ ι) H.A ((pointsCell (sectionOf G 0) (sectionOf G Y)).HN 1),
      b (.inl ()) = boundary (sectionOf G 0) (sectionOf G Y)
        ((Along.singleCart (SFT.Cart.base (Sp.map (algebraMap H.E H.A)))).pullN 0 (fieldUnit H ())) ∧
      ∀ i, restrictN (sectionOf G 0) (sectionOf G Y) (b (.inr i)) =
        (Along.singleCart (G.alg.cart (Sp.map (algebraMap H.E H.A)))).pullN 1 (d i) := by
  have := hG.smooth
  have := hG.projective
  obtain ⟨d₀⟩ := abelian_zero G hG
  obtain ⟨e, he⟩ := pointFrame H
  obtain ⟨a, ha⟩ := cartFrame (t := algebraMap H.E H.A)
    (Along.isCart_singleCart (G.alg.cart (Sp.map (algebraMap H.E H.A)))) (compact_coho (H := H) (B := G.alg) 1) d
  obtain ⟨b, hb, hd⟩ := cone_basis (sectionOf G 0) (sectionOf G Y) e d₀ (point_one H) a
  exact ⟨b, by rw [hb, he], fun i => (hd i).trans (ha i)⟩

/-- Over the field the de Rham rank agrees with the Betti rank. -/
theorem field_basis {ι : Type} [Fintype ι] (hG : G.AbVar)
    (a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)) :
    Nonempty (Basis ι H.E ((single G.alg).HN 1)) := by
  have := hG.smooth
  have := hG.projective
  have := CohomologyFiberLaws.holds
  have hc : Compatible (single G.alg) := Compatible.single (SnPair.compact G.alg)
  have hd := CohomologyFiberLaws.bundle (algebraMap H.E ℂ) hc 1
  obtain ⟨r, hr, h⟩ := hd.local_basis (algebraMap H.E ℂ) a
  have hr' : r ≠ 0 := by rintro rfl; simp at hr
  exact h (t := RingHom.id H.E) ((Along.isCart_id (single G.alg)).cast Sp.map_id.symm)
    (isUnit_iff_ne_zero.mpr hr')

end SectionConjecture.LogBound.AbelianPanel
