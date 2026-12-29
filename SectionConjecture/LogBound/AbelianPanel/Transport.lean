import SectionConjecture.LogBound.AbelianPanel.Frame
import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Calibration

/-!
# Functoriality of the sections and the absolute classes over a Hall
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence Cell
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G T : AGp (Sp H.E)} (p : T ⟶ G)

private lemma section_cart (Y : G.pt (Sp.pt (algebraMap H.E H.A))) :
    (sectionOf G Y).hom ≫ (G.alg.cart (toE H)).hom = Y.val.hom :=
  pullback.lift_fst ..

lemma section_map (Z : T.pt (Sp.pt (algebraMap H.E H.A))) :
    sectionOf T Z ≫ p.alg.baseChange (toE H) = sectionOf G (p.pt _ Z) := by
  apply (G.alg.cart (toE H)).hom_ext
  rw [SFT.comp_hom, Category.assoc, SFT.baseChange_cart, ← Category.assoc, section_cart,
    section_cart]
  rw [← AGp.alg_val, Scheme.pt.hom_pt]

lemma section_zero :
    sectionOf T 0 ≫ p.alg.baseChange (toE H) = sectionOf G 0 := by
  rw [section_map, map_zero]

attribute [local irreducible] DiffSpace.derived LogFam.space LogFam.Map.space
  LogFam.spaceScalar

private lemma natural_cart {A B : Type} [CommRing A] [CommRing B] (σ : A →+* B)
    {X Y : SchFT A} (u : X ⟶ Y) (x : (single Y).HN 1) :
    pullN 1 (singleMap (u.baseChange (Sp.map σ)))
        ((Along.singleCart (Y.cart (Sp.map σ))).pullN 1 x) =
      (Along.singleCart (X.cart (Sp.map σ))).pullN 1
        (pullN 1 (singleMap u) x) :=
  PeriodRelations.Marked.pullN_comm (A := A) (B := B) (i := 1) (u := σ)
    (X := single X) (Y := single Y)
    (U := single (X.baseChange (Sp.map σ))) (V := single (Y.baseChange (Sp.map σ)))
    (x := Along.singleCart (X.cart (Sp.map σ))) (y := Along.singleCart (Y.cart (Sp.map σ)))
    (a := singleMap (u.baseChange (Sp.map σ))) (b := singleMap u)
    (Along.comm_singleCart (SFT.comm_baseChange u (Sp.map σ))) x

lemma pull_absolute (v : (single G.alg).HN 1) :
    pullN 1 (singleMap (p.alg.baseChange (Sp.map (algebraMap H.E H.A))))
        ((Along.singleCart (G.alg.cart (Sp.map (algebraMap H.E H.A)))).pullN 1 v) =
      (Along.singleCart (T.alg.cart (Sp.map (algebraMap H.E H.A)))).pullN 1
        (pullN 1 (singleMap p.alg) v) :=
  natural_cart (algebraMap H.E H.A) p.alg v

end SectionConjecture.LogBound.AbelianPanel
