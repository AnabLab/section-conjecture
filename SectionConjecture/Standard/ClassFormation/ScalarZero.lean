import SectionConjecture.Ported.TauCeti.Euler.Discrete
import SectionConjecture.Standard.ClassFormation.FiniteComparison
import SectionConjecture.Standard.ClassFormation.Scalar
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Unit

namespace SectionConjecture.Standard.FiniteComparison

open CategoryTheory TopRep TauCeti
open TauCeti.ContinuousCohomology (coeffMap degreeZeroClass continuousCohomologyFunctor)

universe u

variable {k G : Type u} [CommRing k] [TopologicalSpace k] [DiscreteTopology k] [Group G]

/-- Equipping the underlying algebraic representation of a discrete topological
representation with the discrete topology recovers the original representation. -/
noncomputable def discretePresentation (X : TopRep.{u} k G) [DiscreteTopology X.V] :
    discreteTopRep k G (underlyingRep X) ≅ X := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact { hom' := {
      toContinuousLinearMap := ⟨LinearMap.id, continuous_of_discreteTopology⟩
      isIntertwining' := fun g ↦ by ext x; rfl } }
  · exact { hom' := {
      toContinuousLinearMap := ⟨LinearMap.id, continuous_of_discreteTopology⟩
      isIntertwining' := fun g ↦ by ext x; rfl } }
  · ext x
    rfl
  · ext x
    rfl

variable [TopologicalSpace G] [IsTopologicalGroup G]

private abbrev trivialScalar : TopRep.{u} k G := TopRep.of (ContRepresentation.trivial k G k)

private theorem scalarCup_coeffMap {X Y : TopRep.{u} k G} (f : X ⟶ Y)
    (m n : ℕ) (x : continuousCohomology m (trivialScalar : TopRep k G))
    (b : continuousCohomology n X) :
    coeffMap f (m + n) ((scalarPairing X).cup m n x b) =
      (scalarPairing Y).cup m n x (coeffMap f n b) :=
  (scalarPairing X).cup_coeffMap_left_id (scalarPairing Y) f f
    (fun r y ↦ map_smul f.hom r y) m n x b

/-- Scalar cup product with the degree-zero class of an invariant vector is the
coefficient map sending a scalar to its multiple of that vector. -/
theorem scalarCup_degreeZero {Y : TopRep.{u} k G}
    (f : (trivialScalar : TopRep k G) ⟶ Y) (a : Y.V) (ha : ∀ g, Y.ρ g a = a)
    (hf : ∀ r : k, f.hom r = r • a) (m : ℕ)
    (x : continuousCohomology m (trivialScalar : TopRep k G)) :
    (scalarPairing Y).cup m 0 x (degreeZeroClass Y a ha) = coeffMap f m x := by
  let T : TopRep.{u} k G := trivialScalar
  let e := degreeZeroClass T (1 : k) (fun _ ↦ rfl)
  have hc := scalarCup_coeffMap f m 0 x e
  have hu : (scalarPairing T).cup m 0 x e = x :=
    (scalarPairing T).cup_one_right (1 : k) (fun r ↦ mul_one r) (fun _ ↦ rfl) m x
  have ha' : coeffMap f 0 e = degreeZeroClass Y a ha := by
    have h := TauCeti.ContinuousCohomology.map_degreeZeroClass (X := T)
      (ContinuousMonoidHom.id G) f (1 : k) (fun _ ↦ rfl)
    have h1 : f.hom (1 : k) = a := by rw [hf, one_smul]
    exact h.trans (by subst a; rfl)
  change coeffMap f m ((scalarPairing T).cup m 0 x e) =
    (scalarPairing Y).cup m 0 x (coeffMap f 0 e) at hc
  rw [hu, ha'] at hc
  exact hc.symm

/-- An isomorphism of coefficient representations carries a class inducing a bijective
scalar cup product to a class inducing a bijective scalar cup product. -/
theorem scalarCup_bijective_of_iso {X Y : TopRep.{u} k G} (e : X ≅ Y) (m n : ℕ)
    (b : continuousCohomology n X)
    (hb : Function.Bijective (fun x : continuousCohomology m (trivialScalar : TopRep k G) ↦
      (scalarPairing X).cup m n x b)) :
    Function.Bijective (fun x : continuousCohomology m (trivialScalar : TopRep k G) ↦
      (scalarPairing Y).cup m n x (coeffMap e.hom n b)) := by
  have hmap : Function.Bijective (coeffMap e.hom (m + n)) :=
    ConcreteCategory.bijective_of_isIso ((continuousCohomologyFunctor k G (m + n)).mapIso e).hom
  have heq : (fun x : continuousCohomology m (trivialScalar : TopRep k G) ↦
        (scalarPairing Y).cup m n x (coeffMap e.hom n b)) =
      ⇑(coeffMap e.hom (m + n)) ∘ (fun x ↦ (scalarPairing X).cup m n x b) :=
    funext fun x ↦ (scalarCup_coeffMap e.hom m n x b).symm
  rw [heq]
  exact hmap.comp hb

end SectionConjecture.Standard.FiniteComparison
