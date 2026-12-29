import SectionConjecture.Standard.PoincareIsogenyCohomology
import SectionConjecture.Standard.LineBundleKunneth
import SectionConjecture.Standard.Rosati.EulerProduct
import SectionConjecture.Standard.Rosati.EulerPowers
import SectionConjecture.Standard.Rosati.PoincareEuler
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Degree
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Rdim

/-!
# The degree of an isogeny defined by a line bundle

On `A × A` the twisted pullback of the Poincaré class is the external product of
`L` and `L⁻¹` for the projections `(x, y) ↦ x + y` and `(x, y) ↦ x`. Computing its
Euler characteristic in both descriptions gives the degree formula used in the
Rosati positivity argument for §2, `lemma:real-calculus`, of *The Abelian Zilber–Pink
Conjecture* (24 September 2026).
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

namespace SectionConjecture.Standard.Rosati

variable {k : Type} [Field k]

/-- Evaluate the polarization equation on the projections of `A × A`. Twisting by
`p₂^*L` cancels the last term of the difference class in van der Geer–Moonen,
*Abelian Varieties*, Chapter IX, proof of (9.11). -/
private theorem polar_pull_twist {A D : AGp (Sp k)} {P : AGp.Bi A D}
    (L : A.alg.X.Line) {l : A ⟶ D} (hl : AGp.PolarEquation P (A.alg.X.pic L) l) :
    P.pull (𝟙 A) l + (AGp.snd A A).alg.hom.picMap (A.alg.X.pic L) =
      (AGp.fst A A + AGp.snd A A).alg.hom.picMap (A.alg.X.pic L) +
        (AGp.fst A A).alg.hom.picMap (A.alg.X.pic L⁻¹) := by
  have h := (P.pull (𝟙 A) l).eval_identity
  rw [AGp.Bi.eval_pull, Sec.map_id, hl, ← Sec.map_addHom] at h
  simp only [Sec.map_hom, Sec.identity_hom, Category.id_comp] at h
  rw [← h, sub_add_cancel, Scheme.pic_inv, map_neg, sub_eq_add_neg]

/-- The shear `(x, y) ↦ (x + y, x)` gives the product square used for Künneth in
van der Geer–Moonen, *Abelian Varieties*, Chapter IX, proof of (9.11). -/
private theorem isPullback_add_fst (A : AGp (Sp k)) :
    IsPullback (AGp.fst A A + AGp.snd A A).alg.hom (AGp.fst A A).alg.hom A.alg.π A.alg.π := by
  -- The kernel of the map to the trivial group is all of A.
  have hp := AGp.torsor_pb (AGp.extension_id_zero A).isPullback
  rw [Category.comp_id] at hp
  have h := SFT.isPullback_hom (AGp.isPullback_alg hp.flip)
  have hz : (0 : A ⟶ AGp.trivialGp (Sp k)).alg = A.alg.toBase := SFT.hom_base _
  rw [hz] at h
  exact h

/-- The computation on the product gives an Euler characteristic times that of
the inverse bundle, relative to the Euler characteristic of the Poincaré bundle. -/
private theorem euler_product_of_polar_isogeny [IsAlgClosed k] {A D : AGp (Sp k)} {P : AGp.Bi A D}
    (hP : AGp.IsDual A D P) (L : A.alg.X.Line) {l : A ⟶ D} (hi : AGp.Isogeny l)
    (hl : AGp.PolarEquation P (A.alg.X.pic L) l) :
    L.euler A.alg.π * (L⁻¹).euler A.alg.π =
      (l.degree : ℤ) * P.euler (A.prod D).alg.π := by
  have := hP.left.proper
  have hprod := euler_external_product (isPullback_add_fst A) L L⁻¹
  rw [(AGp.fst A A + AGp.snd A A).alg.over] at hprod
  rw [← euler_poincare_relative hP hP.left hi (A.alg.X.pic L), polar_pull_twist L hl, hprod]

/-- The relative degree formula. For a fixed dual pair the same factor applies
to every polarization. It need not be evaluated for Rosati positivity. -/
theorem scaled_degree_of_polar_isogeny [IsAlgClosed k] {A D : AGp (Sp k)} {P : AGp.Bi A D}
    (hP : AGp.IsDual A D P) (L : A.alg.X.Line) {l : A ⟶ D} (hi : AGp.Isogeny l)
    (hl : AGp.PolarEquation P (A.alg.X.pic L) l) :
    (l.degree : ℤ) * |P.euler (A.prod D).alg.π| = (L.euler A.alg.π) ^ 2 := by
  have := hP.left.proper
  have h := sq_of_euler_product A.alg.π L (d := 2 * A.dim)
    (a := (l.degree : ℤ) * P.euler (A.prod D).alg.π) (by
      intro n hn
      obtain ⟨hnl, hln, hdeg⟩ := polar_power hP L hi hl hP.left.toGood.rdim_eq n hn
      rw [euler_product_of_polar_isogeny hP _ hnl hln, hdeg, Nat.cast_mul, Nat.cast_pow,
        mul_assoc])
  simpa only [abs_mul, Int.abs_natCast] using h

/-- An isogeny defined by `L` has degree `χ(L)²`. Compare Milne, *Abelian Varieties*,
Theorem 13.3(a), and van der Geer–Moonen, *Abelian Varieties*, Chapter IX, proof of
Theorem (9.11), equations (8)–(12). Apply the product calculation to
every positive tensor power and factor the resulting Euler polynomial. -/
theorem degree_of_polar_isogeny [IsAlgClosed k] {A D : AGp (Sp k)} {P : AGp.Bi A D}
    (hP : AGp.IsDual A D P) (L : A.alg.X.Line) {l : A ⟶ D} (hi : AGp.Isogeny l)
    (hl : AGp.PolarEquation P (A.alg.X.pic L) l) :
    (l.degree : ℤ) = (L.euler A.alg.π) ^ 2 := by
  have h := euler_poincare_isogeny hP hP.left hi L
  rw [euler_poincare_relative hP hP.left hi] at h
  rw [← scaled_degree_of_polar_isogeny hP L hi hl]
  simpa only [abs_mul, Int.abs_natCast, abs_pow, abs_neg, abs_one, one_pow, one_mul] using
    (congrArg abs h).symm

end SectionConjecture.Standard.Rosati
