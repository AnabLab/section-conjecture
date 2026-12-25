import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.Geo.QC.SectionsBC
import SectionConjecture.Standard.PicardAbelMap

/-!
# Vanishing of global sections at a point after flat base change
-/

namespace SectionConjecture.AbelUnramified

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore (star)

/-- If every global section of a line bundle vanishes at a point over a field, then
every global section after base change also vanishes at the induced point. This applies
to the dual-number thickening in the infinitesimal Abel map argument (Milne,
`Jacobian varieties`, Proposition 2.3). -/
theorem rawMap_eq_zero_of_flat_baseChange {K A : Type} [Field K] [CommRing A]
    (Y : SchFT K) (p : star K ⟶ Y) (L : Y.X.Line)
    (h : ∀ t : Y.X.Raw, L.Reg t → p.hom.rawMap t = 0)
    (σ : K →+* A) {T : Scheme.{0}} (a : T ⟶ Y.X) (b : T ⟶ Sp A)
    (sq : IsPullback a b Y.π (Sp.map σ)) (j : Sp A ⟶ T)
    (ja : j ≫ a = Sp.map σ ≫ p.hom) (t : T.Raw) (ht : (a.lineMap L).Reg t) :
    j.rawMap t = 0 := by
  have : CompactSpace Y.X := QuasiCompact.compactSpace_of_compactSpace Y.π
  have : QuasiSeparatedSpace Y.X := quasiSeparatedSpace_of_quasiSeparated Y.π
  have hσ : σ.Flat := by
    let := σ.toAlgebra
    exact inferInstanceAs (Module.Flat K A)
  let N := (a.map𝒪.lineMap L).toMod.Sections
  let : Module K L.toMod.Sections := Module.compHom _ Y.π.spSections
  let : Module A N := Module.compHom _ b.spSections
  let v : N := (a.lineMap L).toMod.sheets.mkGlobal t (LineBundle.toMod_global.mpr ht)
  have hbc : IsBC σ (a.map𝒪.mapLine L).sections :=
    (a.map𝒪.mapLine L).isBC_sections_flat sq hσ L.qc (a.map𝒪.isBC_mapLine L)
  change j.rawMap (fun x ↦ v x ()) = 0
  refine hbc.induction (motive := fun u ↦ j.rawMap (fun x ↦ u x ()) = 0) ?_ ?_ v
  · intro c s
    let u : Y.X.Raw := fun x ↦ s x ()
    have hu : L.Reg u := LineBundle.toMod_global.mp s.isGlobal
    have hz : j.rawMap (a.rawMap u) = 0 := by
      calc
        j.rawMap (a.rawMap u) = (j ≫ a).rawMap u := by
          simp only [Scheme.Hom.comp_rawMap, RingHom.comp_apply]
        _ = 0 := by rw [ja, Scheme.Hom.comp_rawMap, RingHom.comp_apply, h u hu, map_zero]
    change j.rawMap (b.spCoord c * a.rawMap u) = 0
    rw [map_mul, hz, mul_zero]
  · intro u v hu hv
    change j.rawMap ((fun x ↦ u x ()) + fun x ↦ v x ()) = 0
    rw [map_add, hu, hv, add_zero]

end SectionConjecture.AbelUnramified
