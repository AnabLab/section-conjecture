import SectionConjecture.Standard.RelativePicFunctor

/-!
# The rigidified relative `Pic⁰` on all schemes, and the group law of a representing scheme

For a separated finite-type scheme `𝒳` over `S` with a section `s`, this file sets up the
rigidified relative `Pic⁰` (`RelPic.Neutral`, `RelPic.Based`) as a presheaf on the category of all
schemes, the form in which Mathlib's gluing theorem
(`AlgebraicGeometry.Scheme.LocalRepresentability`, The Stacks Project, Tag 01JJ) represents
sheaves, and the group law of a scheme representing it.

* `RelPic.famFunctor`: over a scheme `Y`, a map `Y → S` with a neutral based family on `𝒳 ×_S Y`
  (`RelPic.Fam`).
* `RelPic.existsUnique_of_representableBy`: if a scheme `J` represents `famFunctor`, then every
  neutral based family is the pullback of the family classified by `𝟙 J` along a unique map.
* `RelPic.representsZero_groupScheme`: an `S`-scheme `J` of finite type with a family `P` such that
  every neutral based family is the pullback of `P` along a unique map is a commutative group
  scheme representing the rigidified `Pic⁰` (`RelPic.RepresentsZero`): the points of `J` are
  neutral based families, a group under the tensor product, and by the Yoneda lemma the group law
  of `J` pulls `P` back to the tensor product of its two pullbacks.
-/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD

namespace SectionConjecture.RelPic

variable {S : Scheme.{0}} (𝒳 : SFT S) (s : SFT.base S ⟶ 𝒳)

/-- Pulling a family back along the identity does nothing. -/
@[simp] lemma specializeLine_id (T : Over S) (L : Lines 𝒳 T) : specializeLine 𝒳 (𝟙 T) L = L := by
  have : changeParam 𝒳 (𝟙 T) = 𝟙 _ := pullback.hom_ext (by simp) (by simp)
  rw [specializeLine, this, Scheme.Hom.id_picMap]
  rfl

variable {𝒳} in
/-- The pullback of a family along a map of parameter schemes depends only on the map of
schemes. -/
lemma specializeLine_congr {T U : Over S} {f g : T ⟶ U} (h : f.left = g.left)
    (L : Lines 𝒳 U) : specializeLine 𝒳 f L = specializeLine 𝒳 g L := by
  rw [Over.OverMorphism.ext h]

/-- The neutral based families on `𝒳 ×_S T`, a subgroup of `Lines 𝒳 T`. -/
def famSubgroup (T : Over S) : AddSubgroup (Lines 𝒳 T) where
  carrier := {L | Neutral 𝒳 L ∧ Based 𝒳 s L}
  add_mem' {L M} hL hM := by
    refine ⟨fun {K} _ _ i t ↦ ?_, ?_⟩
    · rw [map_add]
      exact (hL.1 i t).add (hM.1 i t)
    · change atBase 𝒳 s (L + M) = 0
      rw [map_add, hL.2, hM.2, add_zero]
  zero_mem' := by
    refine ⟨fun {K} _ _ i t ↦ ?_, map_zero _⟩
    rw [map_zero]
    exact PicCore.algTrivial_zero
  neg_mem' {L} hL := by
    refine ⟨fun {K} _ _ i t ↦ ?_, ?_⟩
    · rw [map_neg]
      exact (hL.1 i t).neg
    · change atBase 𝒳 s (-L) = 0
      rw [map_neg, hL.2, neg_zero]

variable {𝒳 s}

/-- Membership in `RelPic.famSubgroup`. -/
lemma mem_famSubgroup {T : Over S} {L : Lines 𝒳 T} :
    L ∈ famSubgroup 𝒳 s T ↔ Neutral 𝒳 L ∧ Based 𝒳 s L := Iff.rfl

/-- The pullback of a neutral based family is neutral and based. -/
lemma specialize_mem_famSubgroup {T U : Over S} (f : T ⟶ U) {L : Lines 𝒳 U}
    (hL : L ∈ famSubgroup 𝒳 s U) : specializeLine 𝒳 f L ∈ famSubgroup 𝒳 s T :=
  ⟨Neutral.specialize _ hL.1 _, Based.specialize _ _ _ hL.2⟩

/-- Pull back a neutral based family along a map of parameter schemes. -/
def famSpec {T U : Over S} (f : T ⟶ U) : famSubgroup 𝒳 s U →+ famSubgroup 𝒳 s T :=
  ((specializeLine 𝒳 f).comp (famSubgroup 𝒳 s U).subtype).codRestrict _
    fun L ↦ specialize_mem_famSubgroup f L.2

/-- The family underlying `RelPic.famSpec`. -/
@[simp] lemma coe_famSpec {T U : Over S} (f : T ⟶ U) (L : famSubgroup 𝒳 s U) :
    (famSpec f L : Lines 𝒳 T) = specializeLine 𝒳 f L := rfl

/-- Pulling back in two steps is pulling back along the composite. -/
lemma famSpec_famSpec {T U V : Over S} (f : T ⟶ U) (g : U ⟶ V) (L : famSubgroup 𝒳 s V) :
    famSpec f (famSpec g L) = famSpec (f ≫ g) L :=
  Subtype.ext (specializeLine_specializeLine _ _ _ _)

/-- Pulling back along the identity does nothing. -/
@[simp] lemma famSpec_id {T : Over S} (L : famSubgroup 𝒳 s T) : famSpec (𝟙 T) L = L :=
  Subtype.ext (specializeLine_id _ _ _)

/-- `RelPic.famSpec` depends only on the map of schemes. -/
lemma famSpec_congr {T U : Over S} {f g : T ⟶ U} (h : f.left = g.left)
    (L : famSubgroup 𝒳 s U) : famSpec f L = famSpec g L := by
  rw [Over.OverMorphism.ext h]

variable (𝒳 s) in
/-- A section of the rigidified `Pic⁰` over a scheme `Y`: a map `f : Y → S` with a neutral based
family on `𝒳 ×_S Y`. -/
abbrev Fam (Y : Scheme.{0}) := Σ f : Y ⟶ S, famSubgroup 𝒳 s (Over.mk f)

/-- A neutral based family on `𝒳 ×_S T`, as a section over `T`. -/
def Fam.mk {T : Over S} (L : famSubgroup 𝒳 s T) : Fam 𝒳 s T.left := ⟨T.hom, L⟩

/-- A neutral based family is determined by its section. -/
lemma Fam.mk_injective {T : Over S} {L M : famSubgroup 𝒳 s T} (h : Fam.mk L = Fam.mk M) :
    L = M :=
  eq_of_heq (Sigma.mk.inj h).2

/-- Two pullbacks of the same family to the same scheme agree as sections if the maps of
schemes agree. -/
lemma Fam.mk_famSpec_congr {Y : Scheme.{0}} {f₁ f₂ : Y ⟶ S} {U : Over S} (a₁ : Over.mk f₁ ⟶ U)
    (a₂ : Over.mk f₂ ⟶ U) (h : a₁.left = a₂.left) (L : famSubgroup 𝒳 s U) :
    Fam.mk (famSpec a₁ L) = Fam.mk (famSpec a₂ L) := by
  have hf : f₁ = f₂ := (Over.w a₁).symm.trans (h ▸ Over.w a₂)
  subst hf
  rw [Over.OverMorphism.ext h]

/-- Pull a section back along `g : Y' → Y`. -/
def Fam.pull {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) (p : Fam 𝒳 s Y) : Fam 𝒳 s Y' :=
  Fam.mk (T := Over.mk (g ≫ p.1))
    (famSpec (Over.homMk g rfl : Over.mk (g ≫ p.1) ⟶ Over.mk p.1) p.2)

/-- The map to `S` of a pulled back section. -/
@[simp] lemma Fam.pull_fst {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) (p : Fam 𝒳 s Y) :
    (p.pull g).1 = g ≫ p.1 := rfl

/-- Pulling back a section is pulling back the family. -/
lemma Fam.pull_mk {T U : Over S} (a : T ⟶ U) (L : famSubgroup 𝒳 s U) :
    (Fam.mk L).pull a.left = Fam.mk (famSpec a L) :=
  Fam.mk_famSpec_congr (f₁ := a.left ≫ U.hom) (f₂ := T.hom) (U := U)
    (Over.homMk a.left rfl) (a : Over.mk T.hom ⟶ U) rfl L

/-- Pulling back a section along the identity does nothing. -/
lemma Fam.pull_id {Y : Scheme.{0}} (p : Fam 𝒳 s Y) : p.pull (𝟙 Y) = p := by
  obtain ⟨f, L⟩ := p
  refine (Fam.mk_famSpec_congr (U := Over.mk f) (Over.homMk (𝟙 Y) rfl) (𝟙 _) rfl L).trans ?_
  rw [famSpec_id]
  rfl

/-- Pulling back a section in two steps is pulling it back along the composite. -/
lemma Fam.pull_pull {Y Y' Y'' : Scheme.{0}} (g : Y' ⟶ Y) (g' : Y'' ⟶ Y') (p : Fam 𝒳 s Y) :
    (p.pull g).pull g' = p.pull (g' ≫ g) := by
  obtain ⟨f, L⟩ := p
  change Fam.mk (famSpec (Over.homMk g' rfl : Over.mk (g' ≫ g ≫ f) ⟶ Over.mk (g ≫ f))
      (famSpec (Over.homMk g rfl : Over.mk (g ≫ f) ⟶ Over.mk f) L)) =
    Fam.mk (famSpec (Over.homMk (g' ≫ g) rfl : Over.mk ((g' ≫ g) ≫ f) ⟶ Over.mk f) L)
  rw [famSpec_famSpec]
  exact Fam.mk_famSpec_congr _ _ (by simp) L

variable (𝒳 s) in
/-- **The rigidified `Pic⁰` on all schemes.** Over a scheme `Y`, a map `f : Y → S` with a neutral
based family on `𝒳 ×_S Y` (`RelPic.Fam`). -/
def famFunctor : Scheme.{0}ᵒᵖ ⥤ Type where
  obj Y := Fam 𝒳 s Y.unop
  map g := ↾Fam.pull g.unop
  map_id _ := ConcreteCategory.hom_ext _ _ fun p ↦ Fam.pull_id p
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun p ↦ (Fam.pull_pull _ _ p).symm

/-- The maps of `RelPic.famFunctor` pull sections back. -/
@[simp] lemma famFunctor_map_apply {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) (p : Fam 𝒳 s Y) :
    (famFunctor 𝒳 s).map g.op p = p.pull g := rfl

/-! ### A representing scheme -/

section Representable

/-- The section classified by a map `x : Y → J` is the pullback along `x` of the section classified
by `𝟙 J`. -/
lemma homEquiv_eq_pull_of_representableBy {J : Scheme.{0}}
    (e : (famFunctor 𝒳 s).RepresentableBy J) {Y : Scheme.{0}} (x : Y ⟶ J) :
    e.homEquiv x = (e.homEquiv (𝟙 J)).pull x := by
  have := e.homEquiv_comp x (𝟙 J)
  simp only [Category.comp_id] at this
  exact this

/-- If a scheme `J` represents `famFunctor`, the family classified by the identity of `J` is
universal: every neutral based family on `𝒳 ×_S T` is its pullback along a unique `T → J`. -/
theorem existsUnique_of_representableBy {J : Scheme.{0}} (e : (famFunctor 𝒳 s).RepresentableBy J)
    {T : Over S} (L : famSubgroup 𝒳 s T) :
    ∃! f : T ⟶ Over.mk (e.homEquiv (𝟙 J)).1, famSpec f (e.homEquiv (𝟙 J)).2 = L := by
  set u : Fam 𝒳 s J := e.homEquiv (𝟙 J)
  have key (f : T ⟶ Over.mk u.1) : e.homEquiv f.left = Fam.mk (famSpec f u.2) := by
    rw [← Fam.pull_mk, homEquiv_eq_pull_of_representableBy]
    rfl
  obtain ⟨x, hx⟩ := e.homEquiv.surjective (Fam.mk L)
  have hx' : e.homEquiv x = u.pull x := homEquiv_eq_pull_of_representableBy e x
  have hxT : x ≫ u.1 = T.hom := by
    rw [← Fam.pull_fst x u, ← hx', hx]
    rfl
  refine ⟨Over.homMk x hxT, Fam.mk_injective ((key _).symm.trans hx), fun f hf ↦ ?_⟩
  ext
  exact e.homEquiv.injective ((key f).trans ((congrArg Fam.mk hf).trans hx.symm))

end Representable

/-! ### The group structure of a representing scheme -/

section Group

variable {J : SFT S} {P : Lines 𝒳 («over» J)}

/-- The map of parameter schemes `Spec A → J` given by a point of `J` over `t`. -/
def ptOver {A : Type} [CommRing A] {t : S.pt A} (x : J.pt t) : Over.mk t.hom ⟶ «over» J :=
  Over.homMk x.val.hom (congrArg Scheme.pt.hom x.property)

/-- The family classified by the image of a point is the pullback of the family classified by
the point. -/
lemma famSpec_ptOver_pt {K : SFT S} (f : K ⟶ J) {A : Type} [CommRing A] {t : S.pt A}
    (x : K.pt t) (L : famSubgroup 𝒳 s («over» J)) :
    famSpec (ptOver (f.pt x)) L = famSpec (ptOver x) (famSpec (toOver f) L) := by
  rw [famSpec_famSpec]
  exact famSpec_congr rfl L

variable (hP : P ∈ famSubgroup 𝒳 s («over» J))
  (hu : ∀ {T : Over S} (L : Lines 𝒳 T), Neutral 𝒳 L → Based 𝒳 s L →
    ∃! f : T ⟶ «over» J, specializeLine 𝒳 f P = L)

include hu in
/-- A point of `J` over `t` is the same as a neutral based family over `t`. -/
lemma bijective_famSpec_ptOver {A : Type} [CommRing A] (t : S.pt A) :
    Function.Bijective fun x : J.pt t ↦ famSpec (ptOver x) ⟨P, hP⟩ := by
  constructor
  · intro x y hxy
    have hxy' : specializeLine 𝒳 (ptOver x) P = specializeLine 𝒳 (ptOver y) P :=
      congrArg Subtype.val hxy
    have hy := specialize_mem_famSubgroup (ptOver y) hP
    obtain ⟨f, -, huniq⟩ := hu _ hy.1 hy.2
    have e : ptOver x = ptOver y := (huniq _ hxy').trans (huniq _ rfl).symm
    exact Subtype.ext (Scheme.pt.ext (congrArg CommaMorphism.left e))
  · intro L
    obtain ⟨f, hf, -⟩ := hu L.1 L.2.1 L.2.2
    refine ⟨⟨⟨f.left⟩, Scheme.pt.ext (Over.w f)⟩, Subtype.ext ?_⟩
    change specializeLine 𝒳 (ptOver _) P = L.1
    rw [← hf]
    exact specializeLine_congr rfl _

/-- **The group structure of a representing scheme.** If `J`, with the family `P`, represents the
rigidified `Pic⁰` as a set-valued functor, then the points of `J` over `t` are the neutral based
families over `t`, a group under the tensor product, naturally in the ring. -/
def groupPresentation : AGp.Presentation J where
  fiber t := famSubgroup 𝒳 s (Over.mk t.hom)
  coord t := Equiv.ofBijective _ (bijective_famSpec_ptOver hP hu t)
  act {R R'} _ _ {t t'} φ h :=
    famSpec (Over.homMk (Sp.map φ) (by subst h; rfl) : Over.mk t'.hom ⟶ Over.mk t.hom)
  naturality φ h x := by
    change famSpec (ptOver _) ⟨P, hP⟩ = famSpec _ (famSpec (ptOver x) ⟨P, hP⟩)
    rw [famSpec_famSpec]
    exact famSpec_congr rfl _

/-- The commutative group scheme `J` of `RelPic.groupPresentation`. -/
abbrev groupScheme : AGp S := (groupPresentation hP hu).obj

/-- **The group law of a representing scheme is the tensor product.** If `J`, with the family
`P`, represents the rigidified `Pic⁰` as a set-valued functor, then with the group structure of
`RelPic.groupPresentation` it represents it as a commutative group scheme
(`RelPic.RepresentsZero`). -/
theorem representsZero_groupScheme : RepresentsZero 𝒳 s (groupScheme hP hu) P where
  neutral := hP.1
  based := hP.2
  universal := hu
  add := by
    let P' : famSubgroup 𝒳 s («over» J) := ⟨P, hP⟩
    let M : famSubgroup 𝒳 s («over» (J.prod J)) :=
      famSpec (toOver (SFT.fst J J)) P' + famSpec (toOver (SFT.snd J J)) P'
    obtain ⟨m, hm, -⟩ := hu M.1 M.2.1 M.2.2
    let m' : J.prod J ⟶ J := ⟨m.left, Over.w m⟩
    have key : (groupScheme hP hu).addHom = m' := by
      apply (groupScheme hP hu).run_ext
      intro A _ t z
      apply ((groupPresentation hP hu).equiv t).injective
      rw [AGp.run_addHom, map_add]
      calc famSpec (ptOver ((SFT.fst J J).pt z)) P' + famSpec (ptOver ((SFT.snd J J).pt z)) P'
          = famSpec (ptOver z) (famSpec (toOver (SFT.fst J J)) P') +
              famSpec (ptOver z) (famSpec (toOver (SFT.snd J J)) P') :=
            congrArg₂ (· + ·) (famSpec_ptOver_pt (SFT.fst J J) z P')
              (famSpec_ptOver_pt (SFT.snd J J) z P')
        _ = famSpec (ptOver z) M := (map_add _ _ _).symm
        _ = famSpec (ptOver z) (famSpec m P') := congrArg _ (Subtype.ext hm.symm)
        _ = famSpec (ptOver (m'.pt z)) P' := (famSpec_ptOver_pt m' z P').symm
    have e : toOver (groupScheme hP hu).addHom = m :=
      Over.OverMorphism.ext (congrArg SFT.Hom.hom key)
    rw [e]
    exact hm

end Group

end SectionConjecture.RelPic
