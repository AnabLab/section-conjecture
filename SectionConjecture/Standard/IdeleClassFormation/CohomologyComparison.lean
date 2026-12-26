import SectionConjecture.Standard.IdeleClassFormation.ClassProjection
import SectionConjecture.Standard.ClassFormation.Shapiro

/-!
# Comparison on positive cohomology and transport of invariants

A short exact sequence whose first term has vanishing positive cohomology over
open subgroups induces an isomorphism on positive cohomology. Transport the
invariants of a p-class formation along these isomorphisms. We apply this to the
comparison on idèle classes, isolating the vanishing needed for the units outside S.
-/

noncomputable section

namespace SectionConjecture.Standard

open CategoryTheory Abelian

namespace DiscreteMod

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B C : DiscreteMod G}

/-- The coefficient map on the cohomology of a subgroup. -/
def cohSubMap (U : Subgroup G) (f : B ⟶ C) (n : ℕ) :
    cohSub U B n →+ cohSub U C n :=
  (Ext.mk₀ ((res (subgroupIncl U)).map f)).postcomp (trivialZ U) (add_zero n)

/-- Restriction of Ext classes commutes with a change of coefficients. -/
theorem resExt_comp_mk₀ {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : H →ₜ* G) (f : B ⟶ C) (n : ℕ) (x : Ext (trivialZ G) B n) :
    resExt φ C n (x.comp (Ext.mk₀ f) (add_zero n)) =
      (resExt φ B n x).comp (Ext.mk₀ ((res φ).map f)) (add_zero n) := by
  rw [resExt_apply, resExt_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  rfl

/-- Coefficient maps on subgroup cohomology commute with restriction. -/
theorem resSub_cohSubMap {U V : Subgroup G} (h : V ≤ U) (f : B ⟶ C) (n : ℕ)
    (x : cohSub U B n) :
    resSub h C n (cohSubMap U f n x) = cohSubMap V f n (resSub h B n x) :=
  resExt_comp_mk₀ (subgroupInclusion h) ((res (subgroupIncl U)).map f) n x

/-- A short exact sequence induces a bijection on Ext if the first object has
zero Ext in the two adjacent degrees. -/
theorem bijective_postcomp_of_shortExact {D : ShortComplex (DiscreteMod G)} (hD : D.ShortExact)
    (n : ℕ) (hn : Subsingleton (Ext (trivialZ G) D.X₁ n))
    (hs : Subsingleton (Ext (trivialZ G) D.X₁ (n + 1))) :
    Function.Bijective ((Ext.mk₀ D.g).postcomp (trivialZ G) (add_zero n)) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₂ (trivialZ G) hD x hx
    have hy0 : y = 0 := hn.elim _ _
    rw [← hy, hy0, Ext.zero_comp]
  · intro x
    exact Ext.covariant_sequence_exact₃ (trivialZ G) hD x rfl (hs.elim _ _)

/-- For a short exact sequence, vanishing in the two adjacent degrees for the
kernel makes the map on cohomology an isomorphism. -/
theorem bijective_cohSubMap {D : ShortComplex (DiscreteMod G)} (hD : D.ShortExact)
    (U : Subgroup G) (n : ℕ) (hn : Subsingleton (cohSub U D.X₁ n))
    (hs : Subsingleton (cohSub U D.X₁ (n + 1))) :
    Function.Bijective (cohSubMap U D.g n) :=
  bijective_postcomp_of_shortExact (hD.map_of_exact (res (subgroupIncl U))) n hn hs

variable (f : B ⟶ C) (inv : ∀ U : Subgroup G, cohSub U B 2 →+ AddCircle (1 : ℚ))

/-- Transport the invariant using the inverse on H². Its value at subgroups
where the coefficient map fails to be bijective is immaterial. -/
def transportInvariant (U : Subgroup G) : cohSub U C 2 →+ AddCircle (1 : ℚ) := by
  classical
  exact if h : Function.Bijective (cohSubMap U f 2) then
    (inv U).comp (AddEquiv.ofBijective (cohSubMap U f 2) h).symm.toAddMonoidHom
  else 0

/-- On the image of an isomorphism the transported invariant is the original one. -/
theorem transportInvariant_apply (U : Subgroup G) (h : Function.Bijective (cohSubMap U f 2))
    (x : cohSub U B 2) :
    transportInvariant f inv U (cohSubMap U f 2 x) = inv U x := by
  rw [transportInvariant, dite_eq_left h]
  exact congrArg (inv U) ((AddEquiv.ofBijective (cohSubMap U f 2) h).symm_apply_apply x)

/-- Compatibility at the top subgroup in the form used in the invariant sum. -/
theorem invTop_transportInvariant (h : Function.Bijective (cohSubMap ⊤ f 2))
    (x : Ext (trivialZ G) B 2) :
    invTop (transportInvariant f inv) (x.comp (Ext.mk₀ f) (add_zero 2)) = invTop inv x := by
  rw [invTop, AddMonoidHom.comp_apply, resExt_comp_mk₀]
  exact transportInvariant_apply f inv ⊤ h (resExt (subgroupIncl ⊤) B 2 x)

/-- A map inducing isomorphisms in degrees 1 and 2 on all open subgroups
transports each p-class formation. -/
theorem isPClassFormation_transport {p : ℕ} (h : IsPClassFormation p B inv)
    (h₁ : ∀ U : Subgroup G, IsOpen (U : Set G) → Function.Bijective (cohSubMap U f 1))
    (h₂ : ∀ U : Subgroup G, IsOpen (U : Set G) → Function.Bijective (cohSubMap U f 2)) :
    IsPClassFormation p C (transportInvariant f inv) where
  subsingleton_one U hU := by
    have := h.subsingleton_one U hU
    exact (h₁ U hU).surjective.subsingleton
  inv_injective U hU := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := (h₂ U hU).surjective x
    obtain ⟨b, rfl⟩ := (h₂ U hU).surjective y
    rw [transportInvariant_apply f inv U (h₂ U hU),
      transportInvariant_apply f inv U (h₂ U hU)] at hxy
    exact congrArg _ (h.inv_injective U hU hxy)
  inv_resSub U V hV hle x := by
    have hU := Subgroup.isOpen_mono hle hV
    obtain ⟨a, rfl⟩ := (h₂ U hU).surjective x
    rw [resSub_cohSubMap, transportInvariant_apply f inv V (h₂ V hV),
      transportInvariant_apply f inv U (h₂ U hU), h.inv_resSub U V hV hle]
  inv_ker_resSub U V hV hle hn a ha := by
    obtain ⟨x, hx, hxa⟩ := h.inv_ker_resSub U V hV hle hn a ha
    refine ⟨cohSubMap U f 2 x, ?_, ?_⟩
    · rw [resSub_cohSubMap, hx, map_zero]
    · rw [transportInvariant_apply f inv U (h₂ U (Subgroup.isOpen_mono hle hV)), hxa]
  inv_surjective_pPrimary U hU a ha := by
    obtain ⟨x, hx⟩ := h.inv_surjective_pPrimary U hU a ha
    exact ⟨cohSubMap U f 2 x, (transportInvariant_apply f inv U (h₂ U hU) x).trans hx⟩

end DiscreteMod

open DiscreteMod NumberField PartI

variable (K : Type) [Field K] [NumberField K] (S : Finset ℕ)
local notation "G" => GalS K (SeparableClosure K) S
local notation "M" => DiscreteMod.of G (unitsOutsideLimit K S)
local notation "C" => ShortComplex.X₃ (restrictedSequence K S)
local notation "Cₛ" => ideleClassesS K (SeparableClosure K) S

/-- The comparison map induces an isomorphism on the cohomology of idèle classes
whenever the groups of units outside S have zero cohomology in adjacent degrees. -/
theorem bijective_classProjection_cohSub (U : Subgroup G) (n : ℕ)
    (hn : Subsingleton (cohSub U M n)) (hs : Subsingleton (cohSub U M (n + 1))) :
    Function.Bijective (cohSubMap U (classProjection K S) n) :=
  bijective_cohSubMap (classProjectionSequence_exact K S) U n hn hs

/-- Vanishing for units outside S in degrees 1 to 3 suffices to transfer the
class formation from the full idèle classes fixed by inertia to the S-idèle classes. -/
theorem isPClassFormation_of_classProjection
    (hv : ∀ U : Subgroup G, IsOpen (U : Set G) →
      ∀ n : ℕ, 1 ≤ n → n ≤ 3 → Subsingleton (cohSub U M n))
    (inv : ∀ U : Subgroup G, cohSub U C 2 →+ AddCircle (1 : ℚ))
    {p : ℕ} (h : IsPClassFormation p C inv) :
    IsPClassFormation p Cₛ (transportInvariant (classProjection K S) inv) :=
  isPClassFormation_transport _ inv h
    (fun U hU ↦ bijective_classProjection_cohSub K S U 1
      (hv U hU 1 le_rfl (by decide)) (hv U hU 2 (by decide) (by decide)))
    (fun U hU ↦ bijective_classProjection_cohSub K S U 2
      (hv U hU 2 (by decide) (by decide)) (hv U hU 3 (by decide) le_rfl))

end SectionConjecture.Standard
