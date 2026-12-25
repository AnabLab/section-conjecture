import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import SectionConjecture.Standard.AbelMapUnramified.Thickening

/-!
# A point divisor determines its infinitesimal deformation
-/

namespace SectionConjecture.AbelUnramified

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open PicBaseChange
open scoped DualNumber

/-- To test formal unramifiedness it suffices to check that a dual-number
point above a constant point is constant. -/
theorem formallyUnramified_of_constant_lifts {X Y : Scheme.{0}} (f : X ⟶ Y)
    [LocallyOfFiniteType f]
    (h : ∀ (K : Type) [Field K] (x : Sp K ⟶ X) (t : Sp K[ε] ⟶ X),
      t ≫ f = Sp.map (algebraMap K K[ε]) ≫ x ≫ f →
      t = Sp.map (algebraMap K K[ε]) ≫ x) : FormallyUnramified f := by
  apply Scheme.Hom.formallyUnramified_iff_forall_mapOs.mpr
  intro z
  let x := X.ptRes z
  have he : x.support = z := Scheme.pt.support_ptRes _
  rw [← he, Scheme.Hom.formallyUnramified_iff_subsingleton_tangent x
    (LocallyOfFiniteType.stalkMap f _)]
  have heq (v : f.Tangent x) : v.dualPt.hom =
      Sp.map (algebraMap _ _) ≫ x.hom :=
    h _ _ _ (congrArg Scheme.pt.hom v.pt_dualPt)
  exact ⟨fun v w ↦ Scheme.Hom.Tangent.dualPt_injective
    (Scheme.pt.ext ((heq v).trans (heq w).symm))⟩

private theorem vanish_of_pic_eq {X T : Scheme.{0}} (j : T ⟶ X) {L M : X.Line}
    (e : X.pic L = X.pic M) (h : ∀ t : X.Raw, M.Reg t → j.rawMap t = 0)
    (s : X.Raw) (hs : L.Reg s) : j.rawMap s = 0 := by
  obtain ⟨u, hu⟩ := X.pic_eq.mp e
  let w : X.Rawˣ := u
  have hz := h (w.val * s) (by rw [← hu]; exact LineBundle.reg_principal_mul.mpr hs)
  rw [map_mul] at hz
  exact (w.isUnit.map j.rawMap).mul_right_eq_zero.mp hz

variable {k K : Type} [Field k] [Field K] {X : SchFT k} {Y : SchFT K}
    {i : Sp K ⟶ Sp k}

/-- Slicing the diagonal at a point of the base change cuts out that point
scheme-theoretically. -/
theorem isHypersurface_slice (c : SFT.Cart i Y X) (p : star K ⟶ Y)
    (s : (pullback X.π X.π).Raw) (hΔ : (pullback.diagonal X.π).IsHypersurface s) :
    p.hom.IsHypersurface ((fiberObj c (cartPoint c p)).rawMap s) := by
  let j := fiberObj c (cartPoint c p)
  have hf : j ≫ pullback.fst X.π X.π = c.hom := fiberObj_fst ..
  have hg : j ≫ pullback.snd X.π X.π = Y.π ≫ p.hom ≫ c.hom := fiberObj_snd ..
  change p.hom.IsHypersurface (j.rawMap s)
  apply hΔ.pull (b := p.hom ≫ c.hom)
  refine IsPullback.mk' ?_ (fun _ _ _ _ he ↦ by simpa [p.over] using he =≫ Y.π) ?_
  · apply pullback.hom_ext
    · simp [hf]
    · simp [hg, reassoc_of% p.over]
  intro T a b e
  have h₁ : a = b ≫ c.hom := by simpa [hf] using e =≫ pullback.fst _ _
  have h₂ : a = b ≫ Y.π ≫ p.hom ≫ c.hom := by simpa [hg] using e =≫ pullback.snd _ _
  refine ⟨b ≫ Y.π, (Category.assoc _ _ _).trans h₂.symm, c.pb.hom_ext ?_ ?_⟩
  · simp only [Category.assoc]
    exact h₂.symm.trans h₁
  · simp [p.over]

variable {A : Type} [CommRing A]

/-- Pull the family of point divisors back to an arbitrary test ring. If every
section of the resulting bundle vanishes at a fixed point, the moving point
must coincide with it. -/
theorem eq_of_vanishing {u : Sp A ⟶ Sp k} (t : Over.mk u ⟶ PicCore.over X)
    (x : Sp A ⟶ X.X) (hx : x ≫ X.π = u)
    (L : (pullback X.π X.π).Line) (s : (pullback X.π X.π).Raw) (hs : L.Reg s)
    (hΔ : (pullback.diagonal X.π).IsHypersurface s)
    (M : (pullback X.π u).Line)
    (he : specializeLine X t (Scheme.pic _ L) = Scheme.pic _ M)
    (h : ∀ v : (pullback X.π u).Raw, M.Reg v →
      (pullback.lift x (𝟙 _) (hx.trans (Category.id_comp _).symm)).rawMap v = 0) :
    t.left = x := by
  let j := pullback.lift x (𝟙 _) (hx.trans (Category.id_comp _).symm)
  let a := changeParam X t
  change a.picMap (Scheme.pic _ L) = _ at he
  rw [Scheme.Hom.picMap_pic] at he
  have hz : (j ≫ a).rawMap s = 0 := by
    rw [Scheme.Hom.comp_rawMap, RingHom.comp_apply]
    exact vanish_of_pic_eq j he h _ (hs.pull a)
  obtain ⟨b, hb⟩ := hΔ.lift _ hz
  have e : (j ≫ a) ≫ pullback.snd X.π X.π = (j ≫ a) ≫ pullback.fst X.π X.π := by
    rw [← hb, Category.assoc, Category.assoc, pullback.diagonal_snd, pullback.diagonal_fst]
  have hf : a ≫ pullback.fst X.π X.π = pullback.fst X.π u := changeParam_fst X t
  have hg : a ≫ pullback.snd X.π X.π = pullback.snd X.π u ≫ t.left := changeParam_snd X t
  rw [Category.assoc, hg, ← Category.assoc, pullback.lift_snd, Category.id_comp,
    Category.assoc, hf, pullback.lift_fst] at e
  exact e

/-- Suppose all sections of the line bundle of a rational point vanish there.
Over a test algebra, a moving point with the same divisor class as the constant
point must be that constant point. -/
theorem eq_of_diagonal_class (c : SFT.Cart i Y X) (p : star K ⟶ Y)
    (L : (pullback X.π X.π).Line) (s : (pullback X.π X.π).Raw) (hs : L.Reg s)
    (hΔ : (pullback.diagonal X.π).IsHypersurface s)
    (h : ∀ t : Y.X.Raw, ((fiberObj c (cartPoint c p)).lineMap L).Reg t → p.hom.rawMap t = 0)
    (σ : K →+* A) (t u : Over.mk (Sp.map σ ≫ i) ⟶ PicCore.over X)
    (hu : u.left = Sp.map σ ≫ p.hom ≫ c.hom)
    (he : specializeLine X t (Scheme.pic _ L) = specializeLine X u (Scheme.pic _ L)) :
    t.left = u.left := by
  let T := pullback X.π (Sp.map σ ≫ i)
  let a : T ⟶ X.X := pullback.fst _ _
  let b : T ⟶ Sp A := pullback.snd _ _
  have hab : a ≫ X.π = (b ≫ Sp.map σ) ≫ i := by
    rw [Category.assoc]
    exact pullback.condition
  let g : T ⟶ Y.X := c.pb.lift a (b ≫ Sp.map σ) hab
  have ga : g ≫ c.hom = a := c.pb.lift_fst ..
  have gb : g ≫ Y.π = b ≫ Sp.map σ := c.pb.lift_snd ..
  have sq : IsPullback g b Y.π (Sp.map σ) := by
    refine IsPullback.of_right ?_ gb c.pb
    rw [ga]
    exact IsPullback.of_hasPullback _ _
  have hx : u.left ≫ X.π = Sp.map σ ≫ i := u.w
  let j : Sp A ⟶ T := pullback.lift u.left (𝟙 _) (hx.trans (Category.id_comp _).symm)
  have ja : j ≫ g = Sp.map σ ≫ p.hom := by
    apply c.pb.hom_ext
    · rw [Category.assoc, ga, Category.assoc, ← hu]
      exact pullback.lift_fst ..
    · rw [Category.assoc, gb, ← Category.assoc, show j ≫ b = 𝟙 _ from pullback.lift_snd _ _ _,
        Category.id_comp, Category.assoc, p.over, Category.comp_id]
  let d := fiberObj c (cartPoint c p)
  have eq : changeParam X u = g ≫ d := by
    have df : d ≫ pullback.fst X.π (PicCore.over X).hom = c.hom := fiberObj_fst ..
    have ds : d ≫ pullback.snd X.π (PicCore.over X).hom = Y.π ≫ p.hom ≫ c.hom := fiberObj_snd ..
    apply pullback.hom_ext
    · rw [changeParam_fst, Category.assoc, df]
      exact ga.symm
    · rw [changeParam_snd, Category.assoc, ds, ← Category.assoc, gb, Category.assoc, hu]
      rfl
  apply eq_of_vanishing t u.left hx L s hs hΔ (g.lineMap (d.lineMap L))
  · rw [he, specializeLine, eq, Scheme.Hom.picMap_pic, Scheme.Hom.comp_lineMap]
    rfl
  · exact rawMap_eq_zero_of_flat_baseChange Y p (d.lineMap L) h σ g b sq j ja

end SectionConjecture.AbelUnramified
