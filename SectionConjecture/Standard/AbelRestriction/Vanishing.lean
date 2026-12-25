import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.SerreVanishing
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.HilbertSchemes.Sections
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.OfEquiv
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Lines
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

/-!
# Uniform Serre vanishing for the projection of a product

One exponent suffices for every Noetherian affine change of parameter. First apply
Serre vanishing on a finite cover, then pass to fibres and use cohomology and base change.
-/

open AlgebraicGeometry CategoryTheory Limits Filter
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD

namespace SectionConjecture.JacobianExistence.AbelRestriction

variable {X S : Scheme.{0}} {f : X ⟶ S} [IsProper f] [Flat f]

/-- Fibrewise vanishing implies vanishing after Noetherian affine base change. -/
lemma acyclic_of_fields (W : X.Line)
    (h : ∀ {K : Type} [Field K] {Z : Scheme.{0}} {j : Z ⟶ X} {g : Z ⟶ Sp K} {u : Sp K ⟶ S},
      IsPullback j g f u → (j.lineMap W).toMod.Acyclic)
    {R : Type} [CommRing R] [IsNoetherianRing R] {Z : Scheme.{0}}
    {i : Z ⟶ X} {g : Z ⟶ Sp R} {u : Sp R ⟶ S} (sq : IsPullback i g f u) :
    (i.lineMap W).toMod.Acyclic := by
  have : IsProper g := MorphismProperty.of_isPullback sq inferInstance
  have : Flat g := MorphismProperty.of_isPullback sq inferInstance
  let L := i.lineMap W
  intro n hn
  suffices hh : L.toMod.FiberDim g n 0 from hh.vanish L.fp (L.vb.flatOver g)
  intro K _ σ
  have ac := h ((IsPullback.of_hasPullback g (Sp.map σ)).paste_horiz sq)
  rw [Scheme.Hom.comp_lineMap, MonoidHom.comp_apply] at ac
  have := (ac.of_equiv (ModSh.pbLine (pullback.fst g (Sp.map σ)) L).symm) n hn
  let := (L.toMod.pb (pullback.fst g (Sp.map σ))).scalar
    (Scheme.Hom.spSections (pullback.snd g (Sp.map σ)))
  exact Module.finrank_eq_zero_of_subsingleton _ _

/-- It suffices to obtain acyclicity on a collection of affine charts through
which every field-valued point factors. -/
lemma acyclic_of_charts (W : X.Line) {I : Type} {A : I → Type} [∀ a, CommRing (A a)]
    [∀ a, IsNoetherianRing (A a)] (u : ∀ a, Sp (A a) ⟶ S)
    (hc : ∀ {K : Type} [Field K] (x : Sp K ⟶ S), ∃ a, ∃ σ : A a →+* K, Sp.map σ ≫ u a = x)
    (ha : ∀ a, ((pullback.fst f (u a)).lineMap W).toMod.Acyclic)
    {K : Type} [Field K] {Z : Scheme.{0}} {j : Z ⟶ X} {g : Z ⟶ Sp K} {x : Sp K ⟶ S}
    (sq : IsPullback j g f x) : (j.lineMap W).toMod.Acyclic := by
  obtain ⟨a, σ, rfl⟩ := hc x
  let p := IsPullback.of_hasPullback f (u a)
  have pb := IsPullback.of_right' sq p
  apply PeriodRelations.Picard.Moduli.S.acyclic_res (ha a) pb
  rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, IsPullback.lift_fst]

/-- A sufficiently positive fixed line on the curve kills higher cohomology in
the entire family. A finite affine cover gives one exponent valid on every fibre. -/
lemma eventually_acyclic_family {k : Type} [Field k] (Y T : SchFT k)
    [IsProper Y.π] [Flat Y.π] (P : (pullback Y.π T.π).Line) (J : Y.X.Line) (hJ : J.IsAmple) :
    ∀ᶠ n : ℕ in atTop, ∀ {R : Type} [CommRing R] [IsNoetherianRing R] {Z : Scheme.{0}}
      {i : Z ⟶ pullback Y.π T.π} {g : Z ⟶ Sp R} {u : Sp R ⟶ T.X},
      IsPullback i g (pullback.snd Y.π T.π) u →
      (i.lineMap ((pullback.fst Y.π T.π).lineMap (J ^ n) * P)).toMod.Acyclic := by
  have := QuasiCompact.compactSpace_of_compactSpace T.π
  have := T.π.noetherian_dom
  let c := T.X.affineCover.finiteSubcover
  let A (a : c.I₀) := Γ(c.X a, ⊤)
  let (a : c.I₀) : IsNoetherianRing (A a) :=
    IsLocallyNoetherian.component_noetherian (X := c.X a) ⟨⊤, isAffineOpen_top _⟩
  let u (a : c.I₀) : Sp (A a) ⟶ T.X := (c.X a).isoSpec.inv ≫ c.f a
  have hc : ∀ {K : Type} [Field K] (x : Sp K ⟶ T.X), ∃ a, ∃ σ : A a →+* K, Sp.map σ ≫ u a = x := by
    intro K _ x
    let a := c.idx (x (IsLocalRing.closedPoint K))
    have hr : Set.range x ⊆ Set.range (c.f a) := by
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
      exact c.covers _
    let z := IsOpenImmersion.lift (c.f a) x hr
    refine ⟨a, Sp.pre (z ≫ (c.X a).isoSpec.hom), ?_⟩
    rw [Sp.map_pre]
    simp [u, z]
  let f := pullback.snd Y.π T.π
  let j := pullback.fst Y.π T.π
  have ac : ∀ᶠ n : ℕ in atTop, ∀ a, ((pullback.fst f (u a)).lineMap
      (j.lineMap (J ^ n) * P)).toMod.Acyclic := by
    apply eventually_all.mpr
    intro a
    let i := pullback.fst f (u a)
    let g := pullback.snd f (u a)
    have pb := (IsPullback.of_hasPullback f (u a)).paste_horiz
      (IsPullback.of_hasPullback Y.π T.π)
    have : IsAffineHom (i ≫ j) :=
      MorphismProperty.of_isPullback (P := @IsAffineHom) pb.flip
        (inferInstanceAs (IsAffineHom (u a ≫ T.π)))
    have ample := hJ.pull_affine (i ≫ j)
    filter_upwards [(i.lineMap P).fp.eventually_acyclic_nat g ample] with n hn
    rw [Scheme.Hom.comp_lineMap, MonoidHom.comp_apply] at hn
    rw [map_mul, map_pow, map_pow, LineBundle.toMod_mul]
    exact hn
  filter_upwards [ac] with n hn
  intro R _ _ Z i g v sq
  exact acyclic_of_fields _ (acyclic_of_charts _ u hc hn) sq

end SectionConjecture.JacobianExistence.AbelRestriction
