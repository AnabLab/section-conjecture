import SectionConjecture.Standard.IdeleClassFormation.LayerVanishing
import SectionConjecture.Ported.TauCeti.LocalCohomology.Units
import SectionConjecture.Standard.IdeleClassFormation.CohomologyComparison

/-!
# Vanishing for the kernel of the projection to S-idèles

Pass from the cohomology of finite quotients to continuous cohomology and
then to Ext in the category of discrete Galois modules.
-/

noncomputable section

namespace SectionConjecture.Standard

open CategoryTheory Abelian DiscreteMod TauCeti TauCeti.ContCohomology NumberField PartI

/-- A discrete module has zero Ext from the trivial module in degree n when every
finite quotient has zero cohomology with the corresponding fixed coefficients. -/
theorem subsingleton_ext_of_finiteQuotients
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G]
    (M : Type) [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M]
    [DiscreteTopology M] [ContinuousSMul G M] (n : ℕ)
    (h : ∀ V : OpenNormalSubgroup G, Limits.IsZero (groupCohomology
      (Rep.ofDistribMulAction ℤ (G ⧸ V.toSubgroup) (FixedPoints.addSubgroup V.toSubgroup M)) n)) :
    Subsingleton (Ext (trivialZ G) (DiscreteMod.of G M) n) := by
  obtain ⟨c⟩ := nonempty_extComparison G
  suffices Subsingleton (continuousCohomology n (ofDiscreteModule ℤ G M)) from
    (c.iso n M).injective.subsingleton
  suffices hz : ∀ x : continuousCohomology n (ofDiscreteModule ℤ G M), x = 0 from
    ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
  intro x
  obtain ⟨V, z, rfl⟩ := exists_continuousFiniteQuotientComparisonApp_eq x
  obtain ⟨e⟩ := nonempty_continuousCohomology_addEquiv_groupCohomology
    (G ⧸ V.toSubgroup) (FixedPoints.addSubgroup V.toSubgroup M) n
  have := ModuleCat.subsingleton_of_isZero (h V)
  rw [e.injective.subsingleton.elim z 0, map_zero]

private theorem invTop_of_square {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A B C D : DiscreteMod G} {f : A ⟶ B} {g : B ⟶ D} {i : A ⟶ C} {j : C ⟶ D}
    (hsq : f ≫ g = i ≫ j) (inv : ∀ U : Subgroup G, cohSub U B 2 →+ AddCircle (1 : ℚ))
    (h : Function.Bijective (cohSubMap ⊤ g 2)) (x : Ext (trivialZ G) A 2) :
    invTop (transportInvariant g inv)
      ((x.comp (Ext.mk₀ i) (add_zero 2)).comp (Ext.mk₀ j) (add_zero 2)) =
      invTop inv (x.comp (Ext.mk₀ f) (add_zero 2)) := by
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, ← hsq,
    ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero]
  exact invTop_transportInvariant g inv h _

variable (K : Type) [Field K] [NumberField K] (S : Finset ℕ)

local notation "G" => GalS K (SeparableClosure K) S
local notation "M" => unitsOutsideLimit K S
local notation "C" => ShortComplex.X₃ (restrictedSequence K S)
local notation "Cₛ" => ideleClassesS K (SeparableClosure K) S

/-- The units away from S have trivial positive cohomology at every open subgroup. -/
theorem subsingleton_cohSub_unitsOutsideLimit (U : Subgroup G) (hU : IsOpen (U : Set G))
    (n : ℕ) [NeZero n] : Subsingleton (cohSub U (DiscreteMod.of G M) n) := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU).isCompact
  exact subsingleton_ext_of_finiteQuotients M n
    (fun V ↦ isZero_groupCohomology_fixedPoints_unitsOutsideLimit S U hU V n)

/-- The corresponding vanishing over the whole Galois group. -/
theorem subsingleton_ext_unitsOutsideLimit (n : ℕ) [NeZero n] :
    Subsingleton (Ext (trivialZ G) (DiscreteMod.of G M) n) := by
  have := subsingleton_cohSub_unitsOutsideLimit K S ⊤ isOpen_univ n
  exact (bijective_resExt_top (DiscreteMod.of G M) n).injective.subsingleton

/-- Projection to the S-idèles induces a bijection in positive degrees. -/
theorem bijective_projectionSequence_postcomp (n : ℕ) [NeZero n] :
    Function.Bijective
      ((Ext.mk₀ (projectionSequence K S).g).postcomp (trivialZ G) (add_zero n)) :=
  bijective_postcomp_of_shortExact (projectionSequence_exact K S) n
    (subsingleton_ext_unitsOutsideLimit K S n) (subsingleton_ext_unitsOutsideLimit K S (n + 1))

/-- Projection on idèle classes induces a bijection in positive degrees at every
open subgroup. -/
theorem bijective_cohSubMap_classProjection (U : Subgroup G) (hU : IsOpen (U : Set G))
    (n : ℕ) [NeZero n] : Function.Bijective (cohSubMap U (classProjection K S) n) :=
  bijective_classProjection_cohSub K S U n
    (subsingleton_cohSub_unitsOutsideLimit K S U hU n)
    (subsingleton_cohSub_unitsOutsideLimit K S U hU (n + 1))

variable (inv : ∀ U : Subgroup (GalS K (SeparableClosure K) S),
  cohSub U (restrictedSequence K S).X₃ 2 →+ AddCircle (1 : ℚ))

/-- Every p-class formation on the full idèle classes fixed by the ramification
kernel induces a p-class formation on S-idèle classes. -/
theorem isPClassFormation_ideleClassesS_of_restricted
    {p : ℕ} (h : IsPClassFormation p C inv) :
    IsPClassFormation p Cₛ (transportInvariant (classProjection K S) inv) :=
  isPClassFormation_of_classProjection K S (fun U hU n hn _ ↦ by
    have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    exact subsingleton_cohSub_unitsOutsideLimit K S U hU n) inv h

/-- To compute the transported invariant of an S-idèle class, it suffices to use
the original invariant on any lift to the restricted idèles. -/
theorem invTop_transportInvariant_projection
    (x : Ext (trivialZ G) (restrictedSequence K S).X₂ 2) :
    invTop (transportInvariant (classProjection K S) inv)
      ((x.comp (Ext.mk₀ (projectionSequence K S).g) (add_zero 2)).comp
        (Ext.mk₀ (ideleShortComplexS K (SeparableClosure K) S).g) (add_zero 2)) =
      invTop inv (x.comp (Ext.mk₀ (restrictedSequence K S).g) (add_zero 2)) :=
  invTop_of_square (classProjection_mk K S) inv
    (bijective_cohSubMap_classProjection K S ⊤ isOpen_univ 2) x

end SectionConjecture.Standard
