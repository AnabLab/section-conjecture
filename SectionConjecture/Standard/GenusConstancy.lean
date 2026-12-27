import SectionConjecture.Standard.EulerConstancy
import SectionConjecture.Standard.JacobianGenus
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Spread
import OAI.NumberTheory.Transcendence.Geo.Limit.SNC
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Genus

/-!
# The genus is constant in a smooth proper family of curves (#1031)

Let `R` be a domain and `f : Y → Spec R` proper and smooth of relative dimension one. If two base
changes of `Y` to fields are smooth projective geometrically integral curves, then they have the
same `h¹(𝒪)` (`h_one_fibre_eq`), and their function fields have the same genus (`genus_fibre_eq`).

`R` need not be Noetherian; the application is to `𝒪_{ℂ_p}`. Therefore `Y` is first descended to a
finitely generated subring of `R` (`exists_noetherian_model`). There `h⁰ - h¹` is constant
(`EulerConstancy.exists_euler_fibre_eq`), and `h⁰ = 1` on both curves
(`SmoothProjCurve.h_zero_eq_one`).

## References

* R. Hartshorne, *Algebraic geometry*, Corollary III.9.10.
* D. Mumford, *Abelian varieties*, §5, Corollary (b).
* Q. Liu, *Algebraic geometry and arithmetic curves*, Prop. 8.3.28 (the reference in #1031).
-/

noncomputable section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open Spread

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

section Connected

variable {K : Type} [Field K]

/-- `h⁰(𝒪) = 1` for a proper geometrically integral scheme over an algebraically closed field. -/
theorem h_zero_eq_one_of_isAlgClosed [IsAlgClosed K] {Z : Scheme.{0}} (r : Z ⟶ Sp K)
    [IsProper r] [IsIntegral Z] : Z.𝒪.self.h r 0 = 1 := by
  let : Z.Over (Spec (.of K)) := ⟨r⟩
  have : CompactSpace Z := (quasiCompact_iff_compactSpace r).mp inferInstance
  obtain ⟨x, -, hx⟩ := (isClosed_univ (X := Z)).exists_closed_singleton Set.univ_nonempty
  have : UniversallyClosed (Z ↘ Spec (.of K)) := inferInstanceAs (UniversallyClosed r)
  exact (JacobianGenus.h_eq_finrank_cohomology Z K r 0).trans
    (TauCeti.AlgebraicGeometry.finrank_cohomology_zero_trivial_eq_one K
      (pointOfClosedPoint_comp r x hx))

/-- `h⁰(𝒪) = 1` for a smooth projective geometrically integral curve. -/
theorem _root_.SectionConjecture.SmoothProjCurve.h_zero_eq_one (X : SmoothProjCurve K) :
    X.toOver.left.𝒪.self.h X.toOver.hom 0 = 1 := by
  let σ := algebraMap K (AlgebraicClosure K)
  have sq := IsPullback.of_hasPullback X.toOver.hom (Sp.map σ)
  have : IsIntegral (pullback X.toOver.hom (Sp.map σ)) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ sq
  have : CompactSpace X.toOver.left :=
    (quasiCompact_iff_compactSpace X.toOver.hom).mp inferInstance
  have : QuasiSeparatedSpace X.toOver.left := quasiSeparatedSpace_of_quasiSeparated X.toOver.hom
  rw [← (pullback.fst X.toOver.hom (Sp.map σ)).map𝒪.isBC_toMod.h_eq sq
    X.toOver.left.𝒪.vb_self.qc 0]
  exact h_zero_eq_one_of_isAlgClosed _

end Connected

section Descent

/-- Smoothness of relative dimension `n` spreads out in cofiltered limits. -/
private theorem spreads_smoothOfRelativeDimension (n : ℕ) :
    Spreads (@SmoothOfRelativeDimension.{0} n) := by
  constructor
  intro I _ _ _ X S _ _ f cart fp hp
  obtain ⟨sm, dim⟩ := Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mp hp
  filter_upwards [cart.spread @Smooth fp sm, cart.spread_rdim fp (· = n) sm dim] with i sm dim
  exact Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨sm, dim⟩

/-- **A proper smooth curve over any ring descends to a finitely generated subring**, which is
Noetherian: the ring is the filtered union of these subrings (EGA IV₃, 8.8.2, 8.10.5; IV₄, 17.7.8).
-/
theorem exists_noetherian_model {R : Type} [CommRing R] {Y : Scheme.{0}} (f : Y ⟶ Sp R)
    [IsProper f] [SmoothOfRelativeDimension 1 f] :
    ∃ (A : Subalgebra ℤ R) (Y₀ : Scheme.{0}) (g : Y₀ ⟶ Sp A) (u : Y ⟶ Y₀),
      IsNoetherianRing A ∧ IsProper g ∧ SmoothOfRelativeDimension 1 g ∧
        IsPullback u f g (Sp.map A.val.toRingHom) := by
  have := spreads_smoothOfRelativeDimension 1
  have : BasicFacts.{0} := BasicFacts.assemblyStep
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have hf : IsFP f := .mk
  let T := (RingTower.fg ℤ R).spec
  have : @IsFP Y (T.obj ⊤) f := hf
  let P : MorphismProperty Scheme.{0} := @IsProper
  let Q : MorphismProperty Scheme.{0} := @SmoothOfRelativeDimension 1
  have hPQ : (P ⊓ Q) f := ⟨‹IsProper f›, ‹SmoothOfRelativeDimension 1 f›⟩
  obtain ⟨i, hi, Y₀, g, u, -, sq, h₁, h₂⟩ :=
    (Tower.descendsWith_of_spreads (X := T) (P ⊓ Q) (f := f) hPQ).exists_stage
  obtain ⟨i, rfl⟩ := WithTop.ne_top_iff_exists.mp hi
  have := RingTower.finiteType_fg ℤ R i
  exact ⟨Algebra.adjoin ℤ (i : Set R), Y₀, g, u, Algebra.FiniteType.isNoetherianRing ℤ _,
    h₁, h₂, sq⟩

end Descent

/-- **`h¹(𝒪)` is constant in a smooth proper family of curves** over a domain, Noetherian or not
(Hartshorne, *Algebraic geometry*, III.9.10). -/
theorem h_one_fibre_eq {R : Type} [CommRing R] [IsDomain R] {Y : Scheme.{0}} (f : Y ⟶ Sp R)
    [IsProper f] [SmoothOfRelativeDimension 1 f] {k k' : Type} [Field k] [Field k']
    {σ : R →+* k} {σ' : R →+* k'} (X : SmoothProjCurve k) (X' : SmoothProjCurve k')
    {q : X.toOver.left ⟶ Y} {q' : X'.toOver.left ⟶ Y}
    (sq : IsPullback q X.toOver.hom f (Sp.map σ))
    (sq' : IsPullback q' X'.toOver.hom f (Sp.map σ')) :
    X.toOver.left.𝒪.self.h X.toOver.hom 1 = X'.toOver.left.𝒪.self.h X'.toOver.hom 1 := by
  obtain ⟨A, Y₀, g, u, _, _, _, sq₀⟩ := exists_noetherian_model f
  obtain ⟨c, hc⟩ := EulerConstancy.exists_euler_fibre_eq g
  have h := hc k (σ.comp A.val.toRingHom) _ (q ≫ u) X.toOver.hom
    (by rw [Sp.map_comp]; exact sq.paste_horiz sq₀)
  have h' := hc k' (σ'.comp A.val.toRingHom) _ (q' ≫ u) X'.toOver.hom
    (by rw [Sp.map_comp]; exact sq'.paste_horiz sq₀)
  rw [X.h_zero_eq_one] at h
  rw [X'.h_zero_eq_one] at h'
  omega

/-- **The genus is constant in a smooth proper family of curves** (Hartshorne, *Algebraic
geometry*, III.9.10). Let `X` and `X'` be smooth projective curves that are base changes to fields
`k` and `k'` of the same proper smooth `Y → Spec R` of relative dimension one, for a domain `R`.
Then their function fields `E / k` and `E' / k'`, given by flat monomorphisms `Spec E → X` and
`Spec E' → X'`, have the same genus. -/
theorem genus_fibre_eq {R : Type} [CommRing R] [IsDomain R] {Y : Scheme.{0}} (f : Y ⟶ Sp R)
    [IsProper f] [SmoothOfRelativeDimension 1 f] {k k' : Type} [Field k] [Field k']
    {σ : R →+* k} {σ' : R →+* k'} {X : SmoothProjCurve k} {X' : SmoothProjCurve k'}
    {q : X.toOver.left ⟶ Y} {q' : X'.toOver.left ⟶ Y}
    (sq : IsPullback q X.toOver.hom f (Sp.map σ))
    (sq' : IsPullback q' X'.toOver.hom f (Sp.map σ'))
    {E E' : Type} [Field E] [Algebra k E] [Field E'] [Algebra k' E']
    (hE : IsCurveFunctionField k E) (η : SAV.spec k E ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left)
    (hE' : IsCurveFunctionField k' E') (η' : SAV.spec k' E' ⟶ X'.toOver)
    (hη' : Flat η'.left ∧ Mono η'.left) :
    TauCeti.genus k E = TauCeti.genus k' E' := by
  rw [← genus_eq_tauCeti, ← genus_eq_tauCeti,
    ← JacobianGenus.finrank_cohomology_one_eq_genus hE X η hη,
    ← JacobianGenus.finrank_cohomology_one_eq_genus hE' X' η' hη']
  exact (JacobianGenus.h_eq_finrank_cohomology _ k X.toOver.hom 1).symm.trans
    ((h_one_fibre_eq f X X' sq sq').trans
      (JacobianGenus.h_eq_finrank_cohomology _ k' X'.toOver.hom 1))

end SectionConjecture.Standard
