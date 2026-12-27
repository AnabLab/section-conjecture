import SectionConjecture.Standard.CohomologyBaseChangeLocal
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.CutFiltration
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pic
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC
import OAI.NumberTheory.Transcendence.Geo.QC.CohBC
import OAI.NumberTheory.Transcendence.Geo.QC.Push
import OAI.NumberTheory.Transcendence.Geo.QC.Affine
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Finiteness

/-!
# Relative divisors that do not move

Let `𝒳` be a proper flat scheme over a noetherian ring `R`, let `T` be any `R`-scheme, and let
`D ⊆ 𝒳_T` be a hypersurface, finite and flat over `T`, given by a section `s` of a line bundle
`L`, with `h⁰(L_t) = 1` and `h¹(L_t) = 0` on every fibre. Then a section of `L ⊗ N`, for a line
bundle `N` on `T`, vanishes on `D` (`HypersurfaceRigidity.exists_fac`). Compare EGA III₂, 7.7.5
and 7.7.10; `T` is not assumed noetherian and no approximation is used.

The statement is reduced to the local rings `A` of `T`. There `𝒪 → L` is onto on global sections by
`LocalBaseChange.surjective_H_zero` (`HypersurfaceRigidity.rawMap_eq_zero`).
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Function OAI.NumberTheory.Transcendence

namespace SectionConjecture.HypersurfaceRigidity

section SectionHom

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)} {L : LineBundle R} {s : R.Raw}

/-- The map `𝒪_X → L` given by a section `s` of the line bundle `L`. -/
def sectionHom (hs : L.Reg s) : (1 : LineBundle R).toMod.Hom L.toMod where
  stalk x := s x • (LinearMap.id : R x →ₗ[R x] R x)
  good := Sheets.map_of_regAt fun x a h => by
    have := (hs x).left_mul (t := a) h
    rw [mul_comm] at this
    exact this

lemma sectionHom_apply (hs : L.Reg s) (x : X) (a : R x) :
    sectionHom hs x a = s x * a := rfl

end SectionHom

variable {X : Scheme.{0}}

/-- The pullback map `L → p_* p^* L`. -/
abbrev pullLine {Y : Scheme.{0}} (p : Y ⟶ X) (L : X.Line) :
    ModSh.Map p.map𝒪 L.toMod (p.lineMap L).toMod :=
  p.map𝒪.mapLineOfEq rfl

/-- The exact sequence `0 → 𝒪_X → L → L|_Z → 0`. -/
lemma shortExact_section {L : X.Line} {s : X.Raw} (hs : L.Reg s) (hreg : ∀ x, IsRegular (s x))
    {Z : Scheme.{0}} {i : Z ⟶ X} (hi : i.IsHypersurface s) :
    ModSh.ShortExact (sectionHom hs) (pullLine i L).transpose := by
  have := hi.closed
  have hu := i.map𝒪.isBC_mapLineOfEq (L := L) (L' := i.lineMap L) rfl
  exact ⟨fun x _ _ h => (hreg x).left h, hi.exact_transpose hu, hu.surjective_transpose_closed⟩

/-- `RΓ` of a sheaf of modules, as a complex. -/
abbrev rgamma (M : X.Mod) : Cx.{0} := (M.ab.single 0).Rsections

/-- The map on `RΓ` of a map of sheaves of modules. -/
abbrev rgammaHom {M N : X.Mod} (u : M.Hom N) : rgamma M ⟶ₖ rgamma N := (u.ab.single 0).rg

/-- The pullback map `RΓ(X, M) → RΓ(Y, N)` of a map `M → p_* N`. -/
abbrev rgammaMap {Y : Scheme.{0}} {p : Y ⟶ X} {M : X.Mod} {N : Y.Mod}
    (u : ModSh.Map p.map𝒪 M N) : rgamma M ⟶ₖ rgamma N := (u.arrow.single 0).rg

/-- `RΓ` of `𝒪 → L` is compatible with pullback. -/
lemma rgamma_square {Y : Scheme.{0}} (p : Y ⟶ X) {L : X.Line} {s : X.Raw} (hs : L.Reg s) :
    (rgammaHom (sectionHom (hs.pull p))).comp (rgammaMap (p.map𝒪.mapLineOfEq (map_one _))) =
      (rgammaMap (pullLine p L)).comp (rgammaHom (sectionHom hs)) := by
  rw [rgammaHom, rgammaHom, ← CxSh.Hom.rg_arrow, ← CxSh.Hom.rg_arrow, ← CxSh.Arrow.rg_comp,
    ← CxSh.Arrow.rg_comp]
  congr 1
  refine CxSh.Arrow.ext_apply
    ((Geom.comp_id _).trans (Geom.id_comp _).symm) fun y _ i x => ?_
  refine Cx.single.ext ?_
  exact (map_mul (p.map𝒪 y) _ _).symm

section Finite

variable {A : Type} [CommRing A] {Z : Scheme.{0}} (g : Z ⟶ Sp A) [IsFinite g] [Flat g]

/-- Sections of a line bundle on a finite flat `A`-scheme form a finite flat `A`-module. -/
lemma finite_flat_H (L : Z.Line) :
    letI := L.toMod.scalar g.spSections
    Module.Finite A (L.toMod.H 0) ∧ Module.Flat A (L.toMod.H 0) := by
  let := L.toMod.scalar g.spSections
  have : IsAffine Z := isAffine_of_isAffineHom g
  have hv : L.toMod.VB := LineBundle.vb L
  have hU : IsAffineOpen (⊤ : Z.Opens) := isAffineOpen_top Z
  let e : L.toMod.ab.Sec ⊤ ≃ₗ[A] L.toMod.H 0 :=
    (QC.MV.all A L.toMod.ab).symm.trans (L.toMod.hZeroLinear g.spSections)
  let := Module.compHom (L.toMod.Sec ⊤) (g.spSec ⊤)
  have hflat : Module.Flat A (L.toMod.ab.Sec ⊤) := (hv.flatOver g).flat_sec hv.fp.qc hU
  have hfin : Module.Finite A (L.toMod.ab.Sec ⊤) := by
    have h1 : (g.spSec ⊤).Finite := by
      have e : g.spSec ⊤ = (Z.secEquiv ⊤).toRingHom.comp
          ((g.appLE ⊤ ⊤ le_top).hom.comp Sp.global.toRingHom) :=
        RingHom.ext (g.spSec_eq ⊤)
      rw [e]
      refine (RingHom.Finite.of_surjective _ (Z.secEquiv ⊤).surjective).comp
        (RingHom.Finite.comp ?_ (RingHom.Finite.of_surjective _ Sp.global.surjective))
      have := g.finite_app ⊤ (isAffineOpen_top _)
      rwa [← g.appLE_eq_app] at this
    let := (g.spSec ⊤).toAlgebra
    have : IsScalarTower A (Z.𝒪.Sec ⊤) (L.toMod.Sec ⊤) := .of_algebraMap_smul fun _ _ => rfl
    have : Module.Finite A (Z.𝒪.Sec ⊤) := h1
    have := hv.fp.finite_sec hU
    have : Module.Finite A (L.toMod.Sec ⊤) := Module.Finite.trans (Z.𝒪.Sec ⊤) (L.toMod.Sec ⊤)
    exact this
  exact ⟨Module.Finite.equiv e, Module.Flat.of_linearEquiv e.symm⟩

end Finite

/-- Line bundles on the spectrum of a local ring are trivial. -/
lemma pic_eq_zero_of_isLocalRing {A : Type} [CommRing A] [IsLocalRing A] (c : (Sp A).Pic) :
    c = 0 := by
  obtain ⟨L, rfl⟩ := (Sp A).pic_surjective c
  obtain ⟨u, hu⟩ := L.exists_frame' (IsLocalRing.closedPoint A)
  obtain ⟨U, hU, h⟩ := hu.exists_regOn
  have hreg : L.Reg u.val := fun x =>
    h ((IsLocalRing.closedPoint_mem_iff U).mp hU ▸ TopologicalSpace.Opens.mem_top x)
  rw [hreg.eq_principalLine, Scheme.pic_principalLine]

/-- A flat morphism is injective on stalks. -/
lemma mapOs_injective {X Y : Scheme.{0}} (f : X ⟶ Y) [Flat f] (x : X) :
    Injective (f.mapOs x) := by
  let := (f.mapOs x).toAlgebra
  have : Module.Flat (Y.Os (f x)) (X.Os x) := Flat.stalkMap f x
  have : IsLocalHom (algebraMap (Y.Os (f x)) (X.Os x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have : Module.FaithfullyFlat (Y.Os (f x)) (X.Os x) := .of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective (Y.Os (f x)) (X.Os x)

/-- Regular elements of the stalks stay regular under flat pullback. -/
lemma isRegular_rawMap {X Y : Scheme.{0}} (f : X ⟶ Y) [Flat f] {s : Y.Raw}
    (hs : ∀ y, IsRegular (s y)) (x : X) : IsRegular (f.rawMap s x) := by
  let := (f.mapOs x).toAlgebra
  have : Module.Flat (Y.Os (f x)) (X.Os x) := Flat.stalkMap f x
  have h : IsSMulRegular (X.Os x) (s (f x)) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors
      (isRegular_iff_mem_nonZeroDivisors.mp (hs (f x)))
  have h : IsLeftRegular (f.rawMap s x) := h
  exact ⟨h, fun a b e => h (by simpa only [mul_comm] using e)⟩

/-- Let `X₀` be proper and flat over a noetherian ring `R` and let `X` be its base change to a local
`R`-algebra `A` with residue field `k`. Let `Z ⊆ X` be a hypersurface, finite and flat over `A`,
given by a section `s` of a line bundle `L` with `h⁰(L_k) = 1` and `h¹(L_k) = 0`. Then every
section `t` of `L` vanishes on `Z`: it is a multiple of `s` by a function on `X`. -/
theorem rawMap_eq_zero {R A k : Type} [CommRing R] [IsNoetherianRing R] [CommRing A]
    [IsLocalRing A] [Field k] {σ : R →+* A} {τ : A →+* k} (hτ : Surjective τ)
    {X₀ X X' Z : Scheme.{0}} {f₀ : X₀ ⟶ Sp R} [IsProper f₀] [Flat f₀]
    {p : X ⟶ X₀} {f : X ⟶ Sp A} (sq : IsPullback p f f₀ (Sp.map σ))
    {q : X' ⟶ X} {f' : X' ⟶ Sp k} (sq' : IsPullback q f' f (Sp.map τ))
    {L : X.Line} {s : X.Raw} (hs : L.Reg s) (hreg : ∀ x, IsRegular (s x))
    {i : Z ⟶ X} (hi : i.IsHypersurface s) [IsFinite (i ≫ f)] [Flat (i ≫ f)]
    (h0 : (q.lineMap L).toMod.h f' 0 = 1) (h1 : (q.lineMap L).toMod.h f' 1 = 0)
    {t : X.Raw} (ht : L.Reg t) : i.rawMap t = 0 := by
  have : IsProper f := MorphismProperty.of_isPullback sq inferInstance
  have : Flat f := MorphismProperty.of_isPullback sq inferInstance
  have : IsProper f' := MorphismProperty.of_isPullback sq' inferInstance
  have := hi.closed
  have : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace f₀
  have : QuasiSeparatedSpace X₀ := quasiSeparatedSpace_of_quasiSeparated f₀
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  let N := (i.lineMap L).toMod
  let := (1 : X₀.Line).toMod.scalar f₀.spSections
  let := (1 : X.Line).toMod.scalar f.spSections
  let := L.toMod.scalar f.spSections
  let := (1 : X'.Line).toMod.scalar f'.spSections
  let := (q.lineMap L).toMod.scalar f'.spSections
  let := N.scalar (i ≫ f).spSections
  let := (N.fwd i).scalar f.spSections
  have vb₀ : (1 : X₀.Line).toMod.VB := LineBundle.vb 1
  have vb₁ : (1 : X.Line).toMod.VB := LineBundle.vb 1
  have vb₂ : L.toMod.VB := LineBundle.vb L
  have vbN : N.VB := LineBundle.vb _
  have vb' : (q.lineMap L).toMod.VB := LineBundle.vb _
  have fin : Cx.IsHFinite R (rgamma (1 : X₀.Line).toMod) :=
    OAI.NumberTheory.Transcendence.PeriodRelations.Proper.finite_proper f₀ vb₀.fp
  have hα : (rgammaMap (p.map𝒪.mapLineOfEq (map_one _))).RBC σ :=
    ModSh.Map.IsBC.rbc (p.map𝒪.isBC_mapLineOfEq (map_one _)) sq vb₀.fp.qc (vb₀.flatOver f₀)
  have hβ : (rgammaMap (q.map𝒪.mapLineOfEq (map_one _))).RBC τ :=
    ModSh.Map.IsBC.rbc (q.map𝒪.isBC_mapLineOfEq (map_one _)) sq' vb₁.fp.qc (vb₁.flatOver f)
  have hγ : (rgammaMap (pullLine q L)).RBC τ :=
    ModSh.Map.IsBC.rbc (q.map𝒪.isBC_mapLineOfEq (L := L) rfl) sq' vb₂.fp.qc (vb₂.flatOver f)
  have : Fact ((rgammaHom (sectionHom hs)).Linear A) :=
    ⟨(((sectionHom hs).linear_ab f.spSections).single 0).rg⟩
  have : Fact ((rgammaHom (sectionHom (hs.pull q))).Linear k) :=
    ⟨(((sectionHom (hs.pull q)).linear_ab f'.spSections).single 0).rg⟩
  -- the cone of `RΓ(𝒪) → RΓ(L)` is `RΓ(Z, L|_Z)`
  have ses : Cx.ShortExact (rgammaHom (sectionHom hs))
      (rgammaHom (pullLine i L).transpose) :=
    ((shortExact_section hs hreg hi).ab.single 0).rg
  have hover : i.map𝒪.LiesOver (RingHom.id A) f.spSections (i ≫ f).spSections :=
    (i.comp_spSections f).symm
  let e₁ (j : ℤ) : (Cx.cone (rgammaHom (sectionHom hs))).H j ≃ₗ[A] (N.fwd i).H j :=
    LinearEquiv.ofBijective (ses.fromCone.HLinear (ses.linear_fromCone
      ((((pullLine i L).transpose).linear_ab f.spSections).single 0).rg) j)
      (ses.qiso_fromCone j)
  let e₂ (j : ℤ) : (N.fwd i).H j ≃ₗ[A] N.H j :=
    LinearEquiv.ofBijective ((N.counit i).HLinear hover j)
      ((N.isPush_counit i).bijective_H_affine vbN.fp.qc j)
  have : IsAffine Z := isAffine_of_isAffineHom (i ≫ f)
  obtain ⟨hfin, hflat⟩ := finite_flat_H (i ≫ f) (i.lineMap L)
  -- the unit section is not zero on the closed fibre
  have hne : Nonempty X' := by
    by_contra hX
    rw [not_nonempty_iff] at hX
    have : Subsingleton ((q.lineMap L).toMod.H 0) :=
      ModSh.subsingleton_H_of_stalk (fun x => hX.elim x) 0
    rw [ModSh.h_eq_zero f' this] at h0
    exact zero_ne_one h0
  have key := LocalBaseChange.surjective_H_zero hτ fin hα hβ hγ (rgamma_square q hs)
    (fun j hj => ?_) (Module.Finite.equiv ((e₁ 0).trans (e₂ 0)).symm)
    (Module.Flat.of_linearEquiv ((e₁ 0).trans (e₂ 0))) h0 ((vb'.fp.h_eq_zero_iff f' 1).mp h1)
    ((1 : X.Line).toMod.hZero ((1 : X.Line).toMod.sheets.mkGlobal (fun x => (1 : X.𝒪 x))
      (Sheets.global_of_regAt (LineBundle.regAt_one X.𝒪)))) ?_
  · obtain ⟨a, ha⟩ := key (L.toMod.hZero (L.toMod.sheets.mkGlobal t (Sheets.global_of_regAt ht)))
    obtain ⟨a, rfl⟩ := (1 : X.Line).toMod.hZero.surjective a
    have h := L.toMod.hZero.injective
      (((sectionHom hs).H_hZero a).symm.trans ha)
    have h (x : X) : sectionHom hs x (a x ()) = t x :=
      congrArg (fun u : L.toMod.Sections => u x ()) h
    funext z
    have hz : i.map𝒪 z (s (i z)) = 0 := congrFun hi.eq_zero z
    refine (congrArg (i.map𝒪 z) (h (i z))).symm.trans ?_
    rw [sectionHom_apply]
    exact (map_mul (i.map𝒪 z) _ _).trans (by rw [hz, zero_mul]; rfl)
  · have := vbN.fp.qc.acyclic
    have : Subsingleton (N.H j) := by
      rcases lt_or_gt_of_ne hj with h | h
      · exact N.H_neg h
      · exact this j h
    exact ((e₁ j).trans (e₂ j)).injective.subsingleton
  · intro h
    have h := (1 : X'.Line).toMod.hZero.injective
      ((((q.map𝒪.mapLineOfEq (map_one _)).H_hZero _).symm.trans h).trans (map_zero _).symm)
    obtain ⟨x⟩ := hne
    have h' : q.map𝒪 x (1 : X.𝒪 (q x)) = 0 :=
      congrArg (fun u : (1 : X'.Line).toMod.Sections => u x ()) h
    rw [map_one] at h'
    exact one_ne_zero (α := X'.Os x) h'

/-- Let `X₀` be proper and flat over a noetherian ring `R` and let `T` be any `R`-scheme. Let
`Z ⊆ X₀ ×_R T` be a hypersurface, finite and flat over `T`, given by a section of a line bundle `L`
with `h⁰(L_x) = 1` and `h¹(L_x) = 0` for all `x ∈ T`. Let `Z'` be a hypersurface given by a section
of a line bundle `M ≅ L ⊗ N`, where `N` comes from `T`. Then `Z ⊆ Z'`. -/
theorem exists_fac {R : Type} [CommRing R] [IsNoetherianRing R] {X₀ T : Scheme.{0}}
    (f₀ : X₀ ⟶ Spec (.of R)) [IsProper f₀] [Flat f₀] (g : T ⟶ Spec (.of R)) {Z Z' : Scheme.{0}}
    {i : Z ⟶ pullback f₀ g} {j : Z' ⟶ pullback f₀ g}
    {L M : (pullback f₀ g).Line} {s t : (pullback f₀ g).Raw}
    (hs : L.Reg s) (hreg : ∀ x, IsRegular (s x)) (hi : i.IsHypersurface s)
    (ht : M.Reg t) (hj : j.IsHypersurface t)
    [IsFinite (i ≫ pullback.snd f₀ g)] [Flat (i ≫ pullback.snd f₀ g)]
    (h0 : ∀ x : T, (((pullback.snd f₀ g).fiberι x).lineMap L).toMod.h (k := T.residueField x)
      ((pullback.snd f₀ g).fiberToSpecResidueField x) 0 = 1)
    (h1 : ∀ x : T, (((pullback.snd f₀ g).fiberι x).lineMap L).toMod.h (k := T.residueField x)
      ((pullback.snd f₀ g).fiberToSpecResidueField x) 1 = 0)
    (N : T.Pic) (hN : Scheme.pic _ M = Scheme.pic _ L + (pullback.snd f₀ g).picMap N) :
    ∃ b : Z ⟶ Z', b ≫ j = i := by
  refine hj.lift i (funext fun z => ?_)
  set π := pullback.snd f₀ g
  -- pass to the local ring of `T` at the image `x` of `z`
  let x : T := π (i z)
  let A := T.presheaf.stalk x
  let l : Spec A ⟶ T := T.fromSpecStalk x
  let a : pullback π l ⟶ pullback f₀ g := pullback.fst π l
  let f : pullback π l ⟶ Sp A := pullback.snd π l
  have : Flat l := inferInstanceAs (Flat (T.fromSpecStalk x))
  have : Flat a := inferInstance
  obtain ⟨σ, hσ⟩ : ∃ σ : R →+* A, Sp.map σ = l ≫ g :=
    ⟨(Spec.preimage (l ≫ g)).hom, Spec.map_preimage (l ≫ g)⟩
  have sq : IsPullback (a ≫ pullback.fst f₀ g) f f₀ (Sp.map σ) := by
    rw [hσ]
    exact ((IsPullback.of_hasPullback π l).flip.paste_vert
      (IsPullback.of_hasPullback f₀ g).flip).flip
  let τ : A →+* T.residueField x := (T.residue x).hom
  have hτ : Surjective τ := T.residue_surjective x
  let ρ : Spec (T.residueField x) ⟶ Sp A := Spec.map (T.residue x)
  have hl : ρ ≫ l = T.fromSpecResidueField x := rfl
  let q : π.fiber x ⟶ pullback π l :=
    pullback.lift (π.fiberι x) (π.fiberToSpecResidueField x ≫ ρ)
      (by rw [Category.assoc, hl]; exact pullback.condition)
  have hqa : q ≫ a = π.fiberι x := pullback.lift_fst ..
  have sq' : IsPullback q (π.fiberToSpecResidueField x) f ρ := by
    refine IsPullback.of_right (h₁₂ := a) (v₁₃ := π) (h₂₂ := l) ?_ (pullback.lift_snd ..)
      (IsPullback.of_hasPullback π l)
    rw [hqa, hl]
    exact IsPullback.of_hasPullback _ _
  -- the base change of `Z`
  let Z₁ := pullback i a
  let i₁ : Z₁ ⟶ pullback π l := pullback.snd i a
  have hi₁ : i₁.IsHypersurface (a.rawMap s) := hi.pull (IsPullback.of_hasPullback i a)
  have sqZ : IsPullback (pullback.fst i a) (i₁ ≫ f) (i ≫ π) l :=
    ((IsPullback.of_hasPullback i a).flip.paste_horiz (IsPullback.of_hasPullback π l).flip).flip
  have : IsFinite (i₁ ≫ f) := MorphismProperty.of_isPullback sqZ inferInstance
  have : Flat (i₁ ≫ f) := MorphismProperty.of_isPullback sqZ inferInstance
  -- the two line bundles become isomorphic
  have hNl : l.picMap N = 0 := pic_eq_zero_of_isLocalRing (A := T.presheaf.stalk x) _
  have hpic : Scheme.pic _ (a.lineMap M) = Scheme.pic _ (a.lineMap L) := by
    rw [← Scheme.Hom.picMap_pic, ← Scheme.Hom.picMap_pic, hN, map_add, add_eq_left,
      Scheme.Hom.picMap_picMap, show a ≫ π = f ≫ l from pullback.condition,
      ← Scheme.Hom.picMap_picMap, hNl, map_zero]
  obtain ⟨u, hu⟩ := (Scheme.pic_eq _).mp hpic
  let v : (pullback π l).Raw := u.val
  have ht₁ : (a.lineMap L).Reg (v * a.rawMap t) := by
    rw [← hu]
    exact LineBundle.reg_principalLine_mul.mpr (ht.pull a)
  have key := rawMap_eq_zero hτ sq sq' (hs.pull a) (isRegular_rawMap a hreg) hi₁
    (by rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, hqa]; exact h0 x)
    (by rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, hqa]; exact h1 x) ht₁
  rw [map_mul] at key
  have key : i₁.rawMap (a.rawMap t) = 0 :=
    (((show IsUnit v from u.isUnit).map i₁.rawMap).mul_right_eq_zero).mp key
  -- descend along the flat map `Z₁ → Z`, whose image contains `z`
  have key : (pullback.fst i a).rawMap (i.rawMap t) = 0 := by
    rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, pullback.condition,
      Scheme.Hom.comp_rawMap]
    exact key
  obtain ⟨y, hy, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := π) (g := l) (i z)
    (IsLocalRing.closedPoint A) T.fromSpecStalk_closedPoint.symm
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := i) (g := a) z y hy.symm
  have : Flat (pullback.fst i a) := inferInstance
  have hz : i.rawMap t (pullback.fst i a w) = 0 :=
    mapOs_injective (pullback.fst i a) w ((congrFun key w).trans (map_zero _).symm)
  exact congrArg (fun z => i.rawMap t z = 0) hw ▸ hz

end SectionConjecture.HypersurfaceRigidity
