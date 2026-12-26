import SectionConjecture.LogBound.AbelianPanel.Frame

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

private lemma natural {A B : Type} [CommRing A] [CommRing B] {σ : A →+* B}
    {X Y : Cell (SchFT A)} {X' Y' : Cell (SchFT B)}
    {f : Along X' X (Sp.map σ)} {g : Along Y' Y (Sp.map σ)} {u : X' ⟶ Y'} {v : X ⟶ Y}
    (h : f.Comm g u v) (x : Y.HN 1) :
    pullN 1 u (g.pullN 1 x) = f.pullN 1 (pullN 1 v x) := by
  simp only [Along.pullN_apply, pullN, Cx.Hom.HLinear_apply]
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, ← Cx.Hom.comp_H, h.pull (P := Geo.N B) (Q := Geo.N A) (Geo.Nbase σ)]

lemma pull_absolute (v : (single G.alg).HN 1) :
    pullN 1 (singleMap (p.alg.baseChange (Sp.map (algebraMap H.E H.A))))
        ((Along.singleCart (G.alg.cart (Sp.map (algebraMap H.E H.A)))).pullN 1 v) =
      (Along.singleCart (T.alg.cart (Sp.map (algebraMap H.E H.A)))).pullN 1
        (pullN 1 (singleMap p.alg) v) :=
  natural (A := H.E) (B := H.A) (σ := algebraMap H.E H.A)
    (X := single T.alg) (Y := single G.alg)
    (X' := single (overHall T)) (Y' := single (overHall G))
    (Along.comm_singleCart (SFT.comm_baseChange p.alg (Sp.map (algebraMap H.E H.A)))) v

end SectionConjecture.LogBound.AbelianPanel
