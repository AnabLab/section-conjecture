import SectionConjecture.Standard.LineDescent.Limit
import SectionConjecture.Standard.RelativePicFunctor
import OAI.NumberTheory.Transcendence.Geo.Limit.Examples

/-!
# Line bundles over a limit come from a finite stage

A family of line bundles on `𝒳 ×_R T`, for `𝒳` of finite type over a noetherian ring `R`, comes
locally on `T` from a family parametrized by an `R`-algebra of finite type.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace SectionConjecture.RelPic

open Spread

/-- Pulling a good tower back along a separated morphism of finite type preserves goodness.
Hence the family descends along a transition map of the parameter tower. -/
private theorem exists_descent_tower {Y : Scheme.{0}} (𝒳 : SFT Y)
    {I : Type} [Preorder I] [OrderTop I] [Stages I] {S : Tower I} [S.Good]
    {p : ∀ i, S.obj i ⟶ Y} (hp : S.Natural (.const _ Y) p) (L : Lines 𝒳 (Over.mk (p ⊤))) :
    ∃ i ≠ ⊤, ∃ (g : Over.mk (p ⊤) ⟶ Over.mk (p i)) (Q : Lines 𝒳 (Over.mk (p i))),
      specializeLine 𝒳 g Q = L := by
  have hx := Tower.cartesian_const (I := I) 𝒳.π
  let V := Tower.pb hx.natural hp
  have : V.Good := (hx.pb_snd hp).good_of_qcqs (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
  obtain ⟨i, hi, Q, hQ⟩ := LineDescent.descends_pic V L
  let h : i ≤ ⊤ := le_top
  let g : Over.mk (p ⊤) ⟶ Over.mk (p i) := Over.homMk _ ((hp h).trans (Category.comp_id _))
  have hg : changeParam 𝒳 g = V.map h := by
    apply pullback.hom_ext
    · rw [changeParam_fst]
      exact ((Tower.natural_pb_fst hx.natural hp h).trans (Category.comp_id _)).symm
    · rw [changeParam_snd]
      exact (Tower.natural_pb_snd hx.natural hp h).symm
  refine ⟨i, hi, g, Q, ?_⟩
  exact (congrArg (fun f ↦ Scheme.Hom.picMap f Q) hg).trans hQ

private theorem exists_descent_of_finite_stages {R : Type} [CommRing R]
    (𝒳 : SFT (Spec (.of R))) {T : Over (Spec (.of R))} (L : Lines 𝒳 T)
    {I : Type} [Preorder I] [OrderTop I] [Stages I] {S : Tower I} [S.Good]
    {p : ∀ i, S.obj i ⟶ Sp R} (hp : S.Natural (.const _ (Sp R)) p)
    (ht : Over.mk (p ⊤) = T)
    (hstage : ∀ i, i ≠ ⊤ → ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A)
      (_ : Algebra.FiniteType R A),
      Over.mk (p i) = Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A)))) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.FiniteType R A)
      (g : T ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))
      (L₀ : Lines 𝒳 (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))),
      specializeLine 𝒳 g L₀ = L := by
  subst T
  obtain ⟨i, hi, H⟩ := exists_descent_tower 𝒳 hp L
  obtain ⟨A, cA, aA, ft, h⟩ := hstage i hi
  refine ⟨A, cA, aA, ft, ?_⟩
  rwa [h] at H

/-- On an affine parameter scheme use the tower of spectra of finitely generated subalgebras.
The pullback tower is good since `𝒳` is quasi-compact and quasi-separated over the base.
This is the relative version of the tower used in openai/math's
`PeriodRelations/Picard/Moduli/Components.lean`, for a general commutative base ring. -/
private theorem exists_descent_affine {R B : Type} [CommRing R] [CommRing B]
    (𝒳 : SFT (Spec (.of R))) (b : Spec (.of B) ⟶ Spec (.of R)) (L : Lines 𝒳 (Over.mk b)) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.FiniteType R A)
      (g : Over.mk b ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))
      (L₀ : Lines 𝒳 (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))),
      specializeLine 𝒳 g L₀ = L := by
  classical
  obtain ⟨φ, rfl⟩ : ∃ φ, Sp.map φ = b := ⟨_, Sp.map_pre _⟩
  let := φ.toAlgebra
  let S := (RingTower.fg R B).spec
  let p : ∀ i, S.obj i ⟶ Sp R := fun i ↦
    WithTop.recTopCoe (Sp.map φ)
      (fun s ↦ Sp.map (algebraMap R (Algebra.adjoin R (s : Set B)))) i
  have hp : S.Natural (.const _ (Sp R)) p := by
    intro i j h
    change S.map h ≫ p i = p j ≫ 𝟙 _
    rw [Category.comp_id]
    induction i using WithTop.recTopCoe with
    | top =>
      obtain rfl : j = ⊤ := top_le_iff.mp h
      rw [Tower.map_refl, Category.id_comp]
    | coe i => induction j using WithTop.recTopCoe <;> exact (Sp.map_comp ..).symm
  refine exists_descent_of_finite_stages 𝒳 L hp rfl ?_
  intro i hi
  obtain ⟨s, rfl⟩ := WithTop.ne_top_iff_exists.mp hi
  exact ⟨Algebra.adjoin R (s : Set B), inferInstance, inferInstance, RingTower.finiteType_fg R B s,
    rfl⟩

/-- **Noetherian approximation of line bundles.** Let `R` be a noetherian ring,
`𝒳` a separated `R`-scheme of finite type and `L` a family of line bundles on `𝒳 ×_R T` for an
`R`-scheme `T`. Every point `t ∈ T` has an open neighbourhood `U` with an `R`-morphism
`g : U → Spec A`, for an `R`-algebra `A` of finite type, and a family `L₀` on `𝒳 ×_R Spec A`
such that `L|_U ≅ g^* L₀`.

Take `U = Spec B` affine and write `B` as the directed union of its finitely generated
`R`-subalgebras `B_λ`. Then `𝒳 ×_R U = lim_λ 𝒳 ×_R Spec B_λ`, a limit of quasi-compact and
quasi-separated schemes with affine transition maps, and an invertible sheaf on the limit is the
pullback of an invertible sheaf at some stage: EGA IV₃, Théorème 8.5.2 (ii) and
Proposition 8.5.5; The Stacks Project, Lemma 32.10.3 (2) (Tag 0B8W).
Here the descent of an invertible sheaf is proved in `LineDescent.descends_pic` by
descending transition functions on a finite affine cover. -/
theorem exists_descent_finiteType {R : Type} [CommRing R] [IsNoetherianRing R]
    (𝒳 : SFT (Spec (.of R))) {T : Over (Spec (.of R))} (L : Lines 𝒳 T) (t : T.left) :
    ∃ (U : T.left.Opens) (_ : t ∈ U) (A : Type) (_ : CommRing A) (_ : Algebra R A)
      (_ : Algebra.FiniteType R A)
      (g : Over.mk (U.ι ≫ T.hom) ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))
      (L₀ : Lines 𝒳 (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R A))))),
      specializeLine 𝒳 g L₀ =
        specializeLine 𝒳 (Over.homMk U.ι : Over.mk (U.ι ≫ T.hom) ⟶ T) L := by
  obtain ⟨U, hU, ht, -⟩ := exists_isAffineOpen_mem_and_subset
    (show t ∈ (⊤ : T.left.Opens) from trivial)
  have : IsAffine U.toScheme := hU
  let e := U.toScheme.isoSpec
  let b := e.inv ≫ U.ι ≫ T.hom
  let j : Over.mk b ⟶ T := Over.homMk (e.inv ≫ U.ι) (Category.assoc ..)
  let a : Over.mk (U.ι ≫ T.hom) ⟶ Over.mk b :=
    Over.homMk e.hom (by simp [b])
  obtain ⟨A, cA, aA, ft, g, L₀, hL⟩ := exists_descent_affine 𝒳 b (specializeLine 𝒳 j L)
  refine ⟨U, ht, A, cA, aA, ft, a ≫ g, L₀, ?_⟩
  have h : a ≫ j = Over.homMk U.ι := by
    apply Over.OverMorphism.ext
    exact e.hom_inv_id_assoc _
  refine (specializeLine_specializeLine 𝒳 a g L₀).symm.trans ?_
  exact (congrArg (specializeLine 𝒳 a) hL).trans
    ((specializeLine_specializeLine 𝒳 a j L).trans (congrArg (fun f ↦ specializeLine 𝒳 f L) h))

end SectionConjecture.RelPic
