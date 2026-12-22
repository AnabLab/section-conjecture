import SectionConjecture.Inputs.LogBound.Tate
import SectionConjecture.LogBound.Projection.FieldModel
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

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

variable [CharZero k] [Algebra.IsAlgebraic ℚ k] [IsAlgClosed k]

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
  sorry

theorem forms (hi : IntegralEndomorphisms) (p : ℕ) [Fact p.Prime] [Algebra k (PadicAlgCl p)]
    (A : AbVar k) : Nonempty (Form A p) := by
  have := (hi k ℂ_[p] A).1
  obtain ⟨r, b, hb⟩ := Module.Finite.exists_fin (R := ℤ) (M := ring A ℂ_[p])
  obtain ⟨P, hP, he, h₄⟩ := spread A p b
  obtain ⟨e, h⟩ := matches_equiv hP.injective (matches_span hb he) hP.lift
  exact ⟨⟨P, hP.injective, hP.dimension, e, h, h₄⟩⟩

end
end SectionConjecture.LogBound.Projection
