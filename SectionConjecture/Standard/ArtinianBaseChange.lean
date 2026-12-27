import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.HopkinsLevitzki
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.IntegralDimension

/-!
# Base change to local Artinian schemes

Let `Spec B → S` be a morphism from a local Artinian scheme.

* If the residue field of `B` is of finite type over `S`, the base change to `Spec B` of a scheme
  over `S` has the dimension of the fibre below (`topologicalKrullDim_pullback`).
* A thickening `Spec B₀ → Spec B` is surjective (`surjective_specMap`), and morphisms from spectra
  of fields factor through it (`exists_factor_field`).
-/

open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open OAI.ArithmeticGeometry.OrdinaryLocus.Openness.IntegralDimension.Construction

namespace SectionConjecture.ArtinianLifting

variable {B B₀ : Type} [CommRing B] [CommRing B₀] [IsLocalRing B] [IsArtinianRing B]

/-- A surjection from a local Artinian ring onto a non-zero ring is surjective on spectra. -/
theorem surjective_specMap [Nontrivial B₀] (g : B →+* B₀) :
    Surjective (Spec.map (CommRingCat.ofHom g)) := by
  refine ⟨fun z ↦ ?_⟩
  let y : Spec (.of B₀) := Nonempty.some (inferInstanceAs (Nonempty (PrimeSpectrum B₀)))
  exact ⟨y, Subsingleton.elim (α := PrimeSpectrum B) _ _⟩

/-- The geometric points of `Spec B` are those of a closed subscheme `Spec B₀`. -/
theorem exists_factor_field [Nontrivial B₀] {g : B →+* B₀} (hg : Function.Surjective g)
    {K : Type} [Field K] (t : Spec (.of K) ⟶ Spec (.of B)) :
    ∃ t₀ : Spec (.of K) ⟶ Spec (.of B₀), t₀ ≫ Spec.map (CommRingCat.ofHom g) = t := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective t
  have hker : RingHom.ker g ≤ RingHom.ker φ.hom := by
    have h₁ : RingHom.ker g ≤ maximalIdeal B := le_maximalIdeal (RingHom.ker_ne_top g)
    have h₂ : IsNilpotent (maximalIdeal B) := 
      isArtinianRing_iff_isNilpotent_maximalIdeal B |>.mp ‹_›
    obtain ⟨n, hn⟩ := h₂
    intro x hx
    have : x ^ n = 0 := by
      have := Ideal.pow_mem_pow (h₁ hx) n
      rwa [hn] at this
    rw [RingHom.mem_ker]
    exact eq_zero_of_pow_eq_zero (n := n) (by rw [← map_pow, this, map_zero])
  refine ⟨Spec.map (CommRingCat.ofHom (g.liftOfSurjective hg ⟨φ.hom, hker⟩)), ?_⟩
  rw [← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ ?_))
  exact RingHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv hg)
    ⟨φ.hom, hker⟩ x

/-- Let `Spec B → S` be a morphism from a local Artinian scheme whose residue field is of finite
type over `S`. The base change `X ×_S Spec B` has the dimension of a fibre of `X → S`. -/
theorem topologicalKrullDim_pullback {X S : Scheme.{0}} (π : X ⟶ S) (b : Spec (.of B) ⟶ S)
    (hb : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (residue B)) ≫ b)) :
    ∃ t : S, topologicalKrullDim ↥(pullback π b) = topologicalKrullDim (π.fiber t) := by
  let K := ResidueField B
  let i : Spec (.of K) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom (residue B))
  -- `Spec K → S` factors through the residue field of a point `t` of `S`.
  obtain ⟨⟨t, e⟩, he⟩ := (Scheme.SpecToEquivOfField K S).symm.surjective (i ≫ b)
  replace he : Spec.map e ≫ S.fromSpecResidueField t = i ≫ b := he
  refine ⟨t, ?_⟩
  -- `X ×_S Spec K → X ×_S Spec B` is a surjective closed immersion.
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ residue_surjective
  have : Surjective i := surjective_specMap (residue B)
  let p : pullback π (i ≫ b) ⟶ pullback π b :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ i)
      (by rw [Category.assoc]; exact pullback.condition)
  have hp : IsPullback p (pullback.snd _ _) (pullback.snd _ _) i := by
    refine .of_right (t := IsPullback.of_hasPullback π b) ?_ (pullback.lift_snd _ _ _)
    have : p ≫ pullback.fst π b = pullback.fst _ _ := pullback.lift_fst _ _ _
    rw [this]
    exact IsPullback.of_hasPullback _ _
  have : IsClosedImmersion p := MorphismProperty.of_isPullback hp.flip ‹IsClosedImmersion i›
  have : Surjective p := MorphismProperty.of_isPullback hp.flip ‹Surjective i›
  -- `X ×_S Spec K` is integral over the fibre of `t`.
  have h₁ : LocallyOfFiniteType (Spec.map e) :=
    have : LocallyOfFiniteType (Spec.map e ≫ S.fromSpecResidueField t) := he ▸ hb
    locallyOfFiniteType_of_comp _ (S.fromSpecResidueField t)
  have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have h₂ : IsFinite (Spec.map e) := isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr h₁
  have h₃ : Surjective (Spec.map e) := inferInstance
  let q : pullback π (i ≫ b) ⟶ π.fiber t :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map e)
      (by rw [Category.assoc, he]; exact pullback.condition)
  have hq : IsPullback q (pullback.snd _ _) (pullback.snd _ _) (Spec.map e) := by
    refine .of_right (t := IsPullback.of_hasPullback π (S.fromSpecResidueField t)) ?_
      (pullback.lift_snd _ _ _)
    have : q ≫ pullback.fst π (S.fromSpecResidueField t) = 
        pullback.fst _ _ := pullback.lift_fst _ _ _
    rw [this, he]
    exact IsPullback.of_hasPullback _ _
  have : IsFinite q := MorphismProperty.of_isPullback hq.flip h₂
  have : Surjective q := MorphismProperty.of_isPullback hq.flip h₃
  rw [← topologicalKrullDim_eq_of_integral_surjective p,
    topologicalKrullDim_eq_of_integral_surjective q]

end SectionConjecture.ArtinianLifting
