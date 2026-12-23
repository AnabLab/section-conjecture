import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageProper
import OAI.NumberTheory.Transcendence.MixedTate.AV.NFProof
import SectionConjecture.Inputs.LogBound.Tate
import SectionConjecture.LogBound.Projection.FieldModel
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import SectionConjecture.LogBound.Projection.BaseChange

/-!
# Fixed field of definition, Proposition 11.1 (`prop:kummer2`)

Only finitely many endomorphisms must be descended simultaneously.
Scalar extension of endomorphisms is allowed by the pullback property.
The finite list can be chosen over k before any field is specified.
-/

open SAV CategoryTheory AlgebraicGeometry

namespace SectionConjecture.LogBound.Projection

open AV Kummer Kummer.Two Counterexample.Coordinates

attribute [local instance] completedAlgebra

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G A : AbVar k}

open FixedField

/-- The target descends A as a scheme. -/
def Cartesian (P : Projector A p) : Prop :=
  IsPullback P.morphism A.sch.hom P.A.sch.hom (Spec.map (CommRingCat.ofHom P.incl))

/-- Endomorphisms on either side have the same action on corresponding
geometric points. -/
def Matches (P : Projector A p) (f : ring A ℂ_[p]) (g : ring P.A ℂ_[p]) : Prop :=
  ∀ x, g.val (P.point x) = P.point (f.val x)

namespace Cartesian

variable {P : Projector A p}

/-- For Proposition 11.1 (`prop:kummer2`), equality of dimensions
under base extension via the pullback isomorphism and TauCeti
`topologicalKrullDim_pullback_Spec_map_of_field`. -/
theorem dimension (h : Cartesian P) : A.dim = (P.a : WithBot ℕ∞) := by
  let := P.incl.toAlgebra
  rw [← P.dim]
  exact h.isoPullback.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.trans
    (TauCeti.AlgebraicGeometry.topologicalKrullDim_pullback_Spec_map_of_field P.A.sch.hom)

/-- For Proposition 11.1 (`prop:kummer2`), injectivity on the chosen
geometric points. Use joint monicity of a pullback and `P.interp`.
The second composite is the fixed structure map. -/
theorem injective (h : Cartesian P) : Function.Injective P.point := by
  intro x y hxy
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  apply h.hom_ext
  · rw [← P.interp, ← P.interp, hxy]
  · rw [Over.w, Over.w]

/-- For Proposition 11.1 (`prop:kummer2`), extend any arithmetic
endomorphism to the geometric base. Lift through the cartesian square,
and check the additive law on points after applying `P.point`. -/
theorem lift (h : Cartesian P) (g : ring P.A ℂ_[p]) :
    ∃ f : ring A ℂ_[p], Matches P f g := by
  obtain ⟨u, hu⟩ := g.property
  let l : A.sch.left ⟶ A.sch.left := IsPullback.lift h (P.morphism ≫ u.left) A.sch.hom
    (by rw [Category.assoc, Over.w, P.over])
  have hl : l ≫ P.morphism = P.morphism ≫ u.left := IsPullback.lift_fst h _ _ _
  let v : A.sch ⟶ A.sch := Over.homMk l (IsPullback.lift_snd h _ _ _)
  let F (x : A.Point ℂ_[p]) : A.Point ℂ_[p] := Additive.ofMul (Additive.toMul x ≫ v)
  have hF (x : A.Point ℂ_[p]) : g.val (P.point x) = P.point (F x) := by
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    refine (congrArg (fun q => q.left) (hu (P.point x))).trans ?_
    change (Additive.toMul (P.point x)).left ≫ u.left = _
    rw [P.interp, P.interp]
    change _ = ((Additive.toMul x).left ≫ l) ≫ P.morphism
    rw [Category.assoc, Category.assoc, hl]
  refine ⟨⟨⟨⟨F, h.injective ?_⟩, fun x y => h.injective ?_⟩, v, fun _ => rfl⟩, hF⟩
  · rw [← hF, map_zero, map_zero]
  · change P.point (F (x + y)) = P.point (F x + F y)
    rw [← hF, map_add, map_add, map_add, hF, hF]

end Cartesian

/-- For Proposition 11.1 (`prop:kummer2`), descend all endomorphisms
from a generating tuple by taking integral combinations. -/
theorem matches_span {P : Projector A p} {r : ℕ} {b : Fin r → ring A ℂ_[p]}
    (hb : Submodule.span ℤ (Set.range b) = ⊤)
    (h : ∀ i, ∃ g, Matches P (b i) g) :
    ∀ f, ∃ g, Matches P f g := by
  intro f
  have hf : f ∈ Submodule.span ℤ (Set.range b) := hb ▸ Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | zero => exact ⟨0, fun x => (map_zero P.point).symm⟩
  | add u v _ _ hu hv =>
    obtain ⟨g, hg⟩ := hu
    obtain ⟨g', hg'⟩ := hv
    refine ⟨g + g', fun x => ?_⟩
    change g.val (P.point x) + g'.val (P.point x) = P.point (u.val x + v.val x)
    rw [hg, hg', map_add]
  | smul n u _ hu =>
    obtain ⟨g, hg⟩ := hu
    refine ⟨n • g, fun x => ?_⟩
    change n • g.val (P.point x) = P.point (n • u.val x)
    rw [hg, map_zsmul]

/-- For Proposition 11.1 (`prop:kummer2`), the change of endomorphism
rings, by conjugation on geometric points. Verify the ring laws by
surjectivity of `P.point`. -/
theorem matches_equiv {P : Projector A p} (hi : Function.Injective P.point)
    (h₁ : ∀ f, ∃ g, Matches P f g) (h₂ : ∀ g, ∃ f, Matches P f g) :
    ∃ e : ring A ℂ_[p] ≃+* ring P.A ℂ_[p], ∀ f, Matches P f (e f) := by
  choose e he using h₁
  have huniq {f g g'} (h : Matches P f g) (h' : Matches P f g') : g = g' := by
    apply Subtype.ext
    ext y
    obtain ⟨x, rfl⟩ := P.surj y
    exact (h x).trans (h' x).symm
  have hinj : Function.Injective e := fun f f' h => by
    apply Subtype.ext
    ext x
    apply hi
    rw [← he, ← he, h]
  have hsurj : Function.Surjective e := fun g => by
    obtain ⟨f, hf⟩ := h₂ g
    exact ⟨f, huniq (he f) hf⟩
  refine ⟨{ Equiv.ofBijective e ⟨hinj, hsurj⟩ with map_mul' := ?_, map_add' := ?_ }, he⟩
  · exact fun f g => huniq (he _) fun x => (congrArg (e f).val (he g x)).trans (he f _)
  · refine fun f g => huniq (he _) fun x => ?_
    change (e f).val _ + (e g).val _ = P.point (f.val x + g.val x)
    rw [he, he, map_add]

/-- For Proposition 11.1 (`prop:kummer2`), the image of the geometric
point `y` is defined over the field of definition `P.F`. -/
def Rational (P : Projector A p) (y : A.Point ℂ_[p]) : Prop :=
  ∃ z : P.A.Point P.F, P.A.map (Algebra.ofId P.F ℂ_[p]) z = P.point y

/-- For Proposition 11.1 (`prop:kummer2`), the target `P'` keeps the
descended endomorphisms and the rational points of `P`. This holds
for the base change of `P` to a larger number field. -/
def Refines (P P' : Projector A p) : Prop :=
  (∀ f g, Matches P f g → ∃ g', Matches P' f g') ∧ ∀ y, Rational P y → Rational P' y

namespace Refines

/-- Every target refines itself. -/
theorem refl (P : Projector A p) : Refines P P :=
  ⟨fun _ g hg => ⟨g, hg⟩, fun _ hy => hy⟩

/-- Refinement is transitive. -/
theorem trans {P P' P'' : Projector A p} (h : Refines P P') (h' : Refines P' P'') :
    Refines P P'' := by
  refine ⟨fun f g hg => ?_, fun y hy => h'.2 y (h.2 y hy)⟩
  obtain ⟨g', hg'⟩ := h.1 f g hg
  exact h'.1 f g' hg'

end Refines

/-- The two finiteness conditions in `spread`: an endomorphism has a
counterpart on the target, and a point over the base is rational. -/
def Descends (P : Projector A p) : ring A ℂ_[p] ⊕ A.Point k → Prop :=
  Sum.elim (fun f => ∃ g, Matches P f g)
    (fun y => Rational P (A.map (Algebra.ofId k ℂ_[p]) y))

/-- A refinement keeps both finiteness conditions. -/
theorem Refines.descends {P P' : Projector A p} (h : Refines P P')
    {e : ring A ℂ_[p] ⊕ A.Point k} (he : Descends P e) : Descends P' e := by
  cases e with
  | inl f =>
    obtain ⟨g, hg⟩ := he
    exact h.1 f g hg
  | inr y => exact h.2 _ he

section Descent

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Spread
open IntermediateField

/-- The number fields in the image of `k`, before a projector has been chosen. -/
private abbrev ModelField (k : Type) [Field k] (p : ℕ) [Fact p.Prime]
    [Algebra k (PadicAlgCl p)] :=
  {E : IntermediateField ℚ ℂ_[p] // FiniteDimensional ℚ E ∧ E ≤ kRange k p}

local instance (i : ModelField k p) : FiniteDimensional ℚ i.1 := i.2.1

local instance : Nonempty (ModelField k p) := ⟨⟨⊥, inferInstance, bot_le⟩⟩

local instance : IsDirectedOrder (ModelField k p) where
  directed i j :=
    ⟨⟨i.1 ⊔ j.1, finiteDimensional_sup _ _, sup_le i.2.2 j.2.2⟩,
      le_sup_left (a := i.1), le_sup_right (a := i.1)⟩

/-- Invert the given embedding on each number field in its image. -/
private def modelIncl (i : ModelField k p) : i.1 →+* k :=
  (algebraMap k ℂ_[p]).rangeRestrictFieldEquiv.symm.toRingHom.comp
    ((algebraMap i.1 ℂ_[p]).codRestrict (algebraMap k ℂ_[p]).fieldRange fun x => i.2.2 x.2)

private theorem modelIncl_apply (i : ModelField k p) (x : i.1) :
    algebraMap k ℂ_[p] (modelIncl i x) = x :=
  RingHom.rangeRestrictFieldEquiv_apply_symm_apply _ _

/-- The filtered system of number fields with apex `k`. -/
private abbrev modelTower (k : Type) [Field k] (p : ℕ) [Fact p.Prime]
    [Algebra k (PadicAlgCl p)] : RingTower (WithTop (ModelField k p)) :=
  (RingTower.intermediateFieldsStages (fun i : ModelField k p => i.1)
    (fun _ _ h => h)).withTop (A := CommRingCat.of k)
      (fun i => CommRingCat.ofHom (modelIncl i)) (fun _ _ _ => by ext; rfl)

/-- For Proposition 11.1, every element of `k` comes from a finite stage. -/
local instance [CharZero k] [Algebra.IsAlgebraic ℚ k] : (modelTower k p).Good := by
  apply RingTower.good_withTop
  · intro (x : k)
    have hx : IsIntegral ℚ (algebraMap k ℂ_[p] x) :=
      (Algebra.IsIntegral.isIntegral x).map (algebraMap k ℂ_[p]).toRatAlgHom
    let i : ModelField k p := ⟨ℚ⟮algebraMap k ℂ_[p] x⟯, adjoin.finiteDimensional hx,
      adjoin_simple_le_iff.mpr ⟨x, rfl⟩⟩
    refine ⟨i, (⟨_, mem_adjoin_simple_self ℚ _⟩ : i.1), ?_⟩
    exact (algebraMap k ℂ_[p]).injective (modelIncl_apply i _)
  · intro i a b e
    obtain rfl : a = b := (modelIncl i).injective e
    exact ⟨i, le_rfl, rfl⟩

/-- The proper geometrically integral group scheme of an OAI abelian variety. -/
private abbrev asAbVar {K : Type} [Field K] {B : AGp (Sp K)} (hB : B.AbVar) : AbVar K where
  sch := B.over
  proper := (B.abVar_iff_of_field.mp hB).1
  integral := (B.abVar_iff_of_field.mp hB).2
  group := B.overGrp

/-- Evaluation identifies the two descriptions of the group of points. -/
private def evalPoints {K : Type} [Field K] {B : AGp (Sp K)} (hB : B.AbVar)
    (R : Type) [CommRing R] [Algebra K R] :
    (asAbVar hB).Point R ≃+ B.pt (Sp.pt (algebraMap K R)) where
  toEquiv := Additive.toMul.trans (B.evalOver (Sp.pt (algebraMap K R)))
  map_add' x y := B.evalOver_mul (s := Sp.pt (algebraMap K R))
    (Additive.toMul x) (Additive.toMul y)

/-- For Proposition 11.1, the cartesian group arrow identifies the two fibres
over the compatible embeddings in `ℂ_[p]`. -/
private theorem cartesian_of_cart {B : AGp (Sp k)} (hB : B.AbVar) (i : ModelField k p)
    (H : AGp (Sp i.1)) (b : AGp.Cart (Sp.map (modelIncl i)) B H) :
    ∃ P : Projector (asAbVar hB) p, Cartesian P := by
  have hH := b.desc_abVar hB
  have e : (Sp.map (modelIncl i)).pt (Sp.pt (algebraMap k ℂ_[p])) =
      Sp.pt (algebraMap i.1 ℂ_[p]) := by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    exact congrArg Sp.pt (RingHom.ext (modelIncl_apply i))
  let f := ((evalPoints hB ℂ_[p]).trans (b.pt e)).trans (evalPoints hH ℂ_[p]).symm
  exact ⟨{
    F := i.1
    A := asAbVar hH
    a := H.dim
    dim := hH.toGood.topologicalKrullDim
    incl := modelIncl i
    compatible := modelIncl_apply i
    morphism := b.alg.hom
    «over» := b.alg.over
    point := f.toAddMonoidHom
    surj := f.surjective
    interp := fun _ => rfl
  }, b.alg.pb⟩

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

/-- For Proposition 11.1, spread the group law together with its scheme of
finite presentation and use the cartesian arrow at the first stage obtained. -/
private theorem cartesian_of_agp {B : AGp (Sp k)} (hB : B.AbVar) :
    ∃ P : Projector (asAbVar hB) p, Cartesian P := by
  have fp : IsFP B.alg.π := by
    have : LocallyOfFinitePresentation B.alg.π :=
      LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
    constructor
  obtain ⟨i, L, ⟨U⟩⟩ := (spread_agp (modelTower k p).spec B fp).exists
  let H : AGp (Sp i.1) := L.val (.of i le_rfl)
  exact cartesian_of_cart hB i H (U.cart (i := Scope.of i le_rfl) le_top)

end Descent

variable [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k]

/-- Proposition 11.1 (`prop:kummer2`), first step. Use `AGp.covered` to retain the
given group law and `Spread.spread_agp` over the number fields in the image of
`k` in `ℂ_[p]`. Properness and geometric integrality descend along the resulting
cartesian arrow, which also induces the equivalence on geometric points. -/
theorem exists_cartesian : ∃ P : Projector A p, Cartesian P := by
  obtain ⟨X, hp, hi, g⟩ := A
  obtain ⟨B, hB, rfl, rfl⟩ := OAI.NumberTheory.Transcendence.AGp.covered X
  exact cartesian_of_agp hB

/-- Proposition 11.1 (`prop:kummer2`), one geometric endomorphism. A
representing morphism over k descends to a finite extension of `P.F`
inside k (EGA IV 8.8.2 (i), Mathlib
`Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation`). Base
change of `P` to that field keeps the old data. See OAI
`Descent/CMVariety/AbelianEndomorphism.lean`. -/
theorem Cartesian.exists_matches {P : Projector A p} (h : Cartesian P)
    (f : ring A ℂ_[p]) :
    ∃ P' : Projector A p, Cartesian P' ∧ Refines P P' ∧ ∃ g, Matches P' f g := by
  obtain ⟨i, g, hg⟩ := Stage.exists_stage_matches P h f
  exact ⟨i.projector, i.isPullback h,
    ⟨fun f g hg => i.exists_matches f g hg, fun y hy => i.rational y hy⟩, g, hg⟩

/-- Proposition 11.1 (`prop:kummer2`), one point over k. Through the
cartesian square it is a k-point of the target. It lies in an affine
chart of finite type and is defined over a finite extension of `P.F`
inside k (EGA IV 8.8.2 (i)). Base change `P` to that field. -/
theorem Cartesian.exists_rational {P : Projector A p} (h : Cartesian P) (y : A.Point k) :
    ∃ P' : Projector A p, Cartesian P' ∧ Refines P P' ∧
      Rational P' (A.map (Algebra.ofId k ℂ_[p]) y) := by
  obtain ⟨i, z, hz⟩ := Stage.exists_stage_rational P y
  exact ⟨i.projector, i.isPullback h,
    ⟨fun f g hg => i.exists_matches f g hg, fun y hy => i.rational y hy⟩, z, hz⟩

/-- For Proposition 11.1 (`prop:kummer2`), finitely many endomorphisms
and points over k descend to a common target, by repeated enlargement. -/
theorem Cartesian.exists_descends {P : Projector A p} (h : Cartesian P)
    (l : List (ring A ℂ_[p] ⊕ A.Point k)) :
    ∃ P' : Projector A p, Cartesian P' ∧ Refines P P' ∧ ∀ e ∈ l, Descends P' e := by
  induction l with
  | nil => exact ⟨P, h, Refines.refl P, fun _ he => absurd he List.not_mem_nil⟩
  | cons e l ih =>
    obtain ⟨P₁, h₁, r₁, hl⟩ := ih
    obtain ⟨P₂, h₂, r₂, he⟩ : ∃ P₂ : Projector A p, Cartesian P₂ ∧ Refines P₁ P₂ ∧
        Descends P₂ e := by
      cases e with
      | inl f => exact h₁.exists_matches f
      | inr y => exact h₁.exists_rational y
    refine ⟨P₂, h₂, r₁.trans r₂, fun e' he' => ?_⟩
    rcases List.mem_cons.mp he' with rfl | he'
    · exact he
    · exact r₂.descends (hl e' he')

/-- Proposition 11.1 (`prop:kummer2`), the fixed enlargement of the
base. Descend a proper group scheme and finitely many morphisms to
a common number field, then include the coordinates of the four-torsion.
This is the part using finite presentation. See OAI
`ArithmeticGeometry/Models/SpreadingOut` and
`Descent/CMVariety/AbelianEndomorphism.lean`. -/
theorem spread (A : AbVar k) (p : ℕ) [Fact p.Prime] [Algebra k (PadicAlgCl p)]
    {r : ℕ} (b : Fin r → ring A ℂ_[p]) :
    ∃ P : Projector A p, Cartesian P ∧ (∀ i, ∃ g, Matches P (b i) g) ∧
      ∀ (σ : ℂ_[p] ≃ₐ[P.F] ℂ_[p]) (x : P.A.Point ℂ_[p]),
        (4 : ℕ) • x = 0 → P.A.map σ.toAlgHom x = x := by
  obtain ⟨P₀, h₀⟩ := exists_cartesian (A := A) (p := p)
  have hS := PowAPI.finite A k (n := 4) (by norm_num)
  obtain ⟨P, hP, -, hl⟩ := h₀.exists_descends
    (List.ofFn (fun i => Sum.inl (b i)) ++ hS.toFinset.toList.map Sum.inr)
  refine ⟨P, hP, fun i => hl (.inl (b i)) (List.mem_append_left _ ?_), fun σ x hx => ?_⟩
  · exact List.mem_ofFn.mpr ⟨i, rfl⟩
  obtain ⟨y, rfl⟩ := P.surj x
  have hy : (4 : ℕ) • y = 0 := hP.injective (by rw [map_nsmul, hx, map_zero])
  obtain ⟨y₀, hy₀, rfl⟩ := PowAPI.desc A (n := 4) (by norm_num) (Algebra.ofId k ℂ_[p]) y hy
  obtain ⟨z, hz⟩ := hl (.inr y₀) (List.mem_append_right _
    (List.mem_map_of_mem (Finset.mem_toList.mpr (hS.mem_toFinset.mpr hy₀))))
  rw [← hz, ← AbVar.map_comp]
  exact congrArg (fun φ => P.A.map φ z) (Subsingleton.elim _ _)

theorem forms (hi : IntegralEndomorphisms) (p : ℕ) [Fact p.Prime] [Algebra k (PadicAlgCl p)]
    (A : AbVar k) : Nonempty (Form A p) := by
  have := (hi k ℂ_[p] A).1
  obtain ⟨r, b, hb⟩ := Module.Finite.exists_fin (R := ℤ) (M := ring A ℂ_[p])
  obtain ⟨P, hP, he, h₄⟩ := spread A p b
  obtain ⟨e, h⟩ := matches_equiv hP.injective (matches_span hb he) hP.lift
  exact ⟨⟨P, hP.injective, hP.dimension, e, h, h₄⟩⟩

end
end SectionConjecture.LogBound.Projection
