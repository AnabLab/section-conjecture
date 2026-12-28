import SectionConjecture.LogBound.AbelianPanel
import OAI.NumberTheory.Transcendence.MixedTate.AV.Division
import OAI.NumberTheory.Transcendence.MixedTate.AV.Flat

/-!
# The finite étale cover of division points of a section

Use the actual affine pullback of multiplication by N. Its universal
division point specializes along solutions in the finite étale fibre
functor, even if the auxiliary scheme is disconnected.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)}

/-- The coordinate algebra and tautological point of the pullback of [N] along Y. -/
structure DivisionCover (Y : G.pt (Sp.pt (algebraMap H.E H.A))) (N : ℕ) where
  B : Type
  [ring : CommRing B]
  [alg : Algebra H.A B]
  [finite : Module.Finite H.A B]
  [etale : Algebra.Etale H.A B]
  [faithful : Module.FaithfullyFlat H.A B]
  D : G.pt ((Sp.pt (algebraMap H.E H.A)).map (algebraMap H.A B))
  square : IsPullback D.val.hom (Sp.map (algebraMap H.A B)) (N : G.End).alg.hom Y.val.hom

attribute [instance] DivisionCover.ring DivisionCover.alg DivisionCover.finite
  DivisionCover.etale DivisionCover.faithful

/-- All the geometric hypotheses used here already follow from `h.toGood`
for an abelian variety `h`. -/
def divisionCover (h : G.Good) (Y : G.pt (Sp.pt (algebraMap H.E H.A)))
    {N : ℕ} (hn : 0 < N) : DivisionCover Y N := by
  let f := (N : G.End).alg.hom
  obtain ⟨hf, he, hs⟩ : IsFinite f ∧ Etale f ∧ Surjective f :=
    h.division (n := N) (Nat.cast_ne_zero.mpr hn.ne')
  have := isAffine_of_isAffineHom (pullback.snd f Y.val.hom)
  let B := Γ(pullback f Y.val.hom, ⊤)
  let i : Sp B ≅ pullback f Y.val.hom := (pullback f Y.val.hom).isoSpec.symm
  let g : H.A →+* B := Sp.pre (i.hom ≫ pullback.snd f Y.val.hom)
  letI : Algebra H.A B := g.toAlgebra
  have hg : Sp.map (algebraMap H.A B) = i.hom ≫ pullback.snd f Y.val.hom :=
    Sp.map_pre _
  let d : G.alg.X.pt B := ⟨i.hom ≫ pullback.fst f Y.val.hom⟩
  have pb : IsPullback d.hom (Sp.map (algebraMap H.A B)) f Y.val.hom := by
    rw [hg]
    refine IsPullback.of_iso_pullback ⟨?_⟩ i rfl rfl
    change (i.hom ≫ pullback.fst f Y.val.hom) ≫ f = _
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hf' : IsFinite (Sp.map (algebraMap H.A B)) :=
    MorphismProperty.of_isPullback (P := @IsFinite) pb hf
  have he' : Etale (Sp.map (algebraMap H.A B)) :=
    MorphismProperty.of_isPullback (P := @Etale) pb he
  have hs' : Surjective (Sp.map (algebraMap H.A B)) :=
    MorphismProperty.of_isPullback (P := @Surjective) pb hs
  letI : Module.Finite H.A B :=
    RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp hf')
  letI : Algebra.Etale H.A B :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp he')
  letI : Module.FaithfullyFlat H.A B :=
    Sp.faithfullyFlat_iff.mpr ⟨inferInstance, hs'⟩
  have hd : f.pt d = Y.val.map (algebraMap H.A B) := Scheme.pt.ext pb.w
  have hd' : G.alg.π.pt d = (Sp.pt (algebraMap H.E H.A)).map (algebraMap H.A B) := by
    calc
      _ = G.alg.π.pt (f.pt d) := by
        rw [← Scheme.pt.pt_comp, show f ≫ G.alg.π = G.alg.π from (N : G.End).alg.over]
      _ = _ := by rw [hd, Scheme.pt.pt_map, AGp.pt.property]
  exact { B := B, D := G.mkPt d hd', square := pb }

namespace DivisionCover

variable {Y : G.pt (Sp.pt (algebraMap H.E H.A))} {N : ℕ} (C : DivisionCover Y N)
    {R : Type} [CommRing R] {s : (Sp H.E).pt R}

private lemma nsmul_hom (n : ℕ) (d : G.pt s) :
    (n • d).val.hom = d.val.hom ≫ (n : G.End).alg.hom := by
  rw [← Scheme.pt.hom_pt, AGp.alg_val, AGp.natCast_pt, AddMonoidHom.smul_apply,
    AddMonoidHom.id_apply]

/-- The tautological division equation holds over the entire cover. -/
lemma divides : N • C.D = G.map (algebraMap H.A C.B) rfl Y := by
  apply AGp.pt.ext
  apply Scheme.pt.ext
  rw [nsmul_hom, AGp.val_map, Scheme.pt.hom_map]
  exact C.square.w

variable {x : H.A →+* R} (hx : (Sp.pt (algebraMap H.E H.A)).map x = s)

/-- Specialize the universal point along a solution over x. -/
def specialize (b : Sol x C.B) : G.pt s :=
  G.map b.toRingHom (by
    rw [Scheme.pt.map_map, show b.toRingHom.comp (algebraMap H.A C.B) = x from
      RingHom.ext b.commutes', hx]) C.D

lemma specialize_nsmul (b : Sol x C.B) :
    N • C.specialize hx b = G.map x hx Y := by
  unfold specialize
  rw [← map_nsmul, C.divides]
  apply AGp.pt.ext
  rw [AGp.val_map, AGp.val_map, AGp.val_map, Scheme.pt.map_map,
    show b.toRingHom.comp (algebraMap H.A C.B) = x from RingHom.ext b.commutes']

/-- The pullback represents division points in every fibre. In particular
`C.lift (map_eval v) d hd` applies to `hd : N • d = atMark G Y v`. -/
theorem lift (d : G.pt s) (hd : N • d = G.map x hx Y) :
    ∃! b : Sol x C.B, C.specialize hx b = d := by
  have w : d.val.hom ≫ (N : G.End).alg.hom = Sp.map x ≫ Y.val.hom := by
    rw [← nsmul_hom, hd, AGp.val_map, Scheme.pt.hom_map]
  obtain ⟨l, hl, hl'⟩ := C.square.exists_lift d.val.hom (Sp.map x) w
  have e : (Sp.pre l).comp (algebraMap H.A C.B) = x := by
    apply Function.LeftInverse.injective Sp.pre_map
    rw [Sp.map_comp, Sp.map_pre, hl']
  let b : Sol x C.B := ⟨Sp.pre l, DFunLike.congr_fun e⟩
  refine ⟨b, ?_, ?_⟩
  · apply AGp.pt.ext
    apply Scheme.pt.ext
    change Sp.map (Sp.pre l) ≫ C.D.val.hom = d.val.hom
    rw [Sp.map_pre, hl]
  · intro a ha
    have ea : a.toRingHom.comp (algebraMap H.A C.B) = x := RingHom.ext a.commutes'
    have ha' : Sp.map a.toRingHom ≫ C.D.val.hom = d.val.hom :=
      congrArg (fun z : G.pt s => z.val.hom) ha
    have eq : Sp.map a.toRingHom = l := by
      apply C.square.hom_ext
      · rw [hl, ha']
      · rw [hl', ← Sp.map_comp, ea]
    apply Sol.ext
    intro z
    have hz : a.toRingHom = Sp.pre l := by rw [← eq, Sp.pre_map]
    exact DFunLike.congr_fun hz z

end DivisionCover

end SectionConjecture.LogBound.AbelianPanel
