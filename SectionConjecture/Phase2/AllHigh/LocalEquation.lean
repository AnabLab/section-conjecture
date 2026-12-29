import OAI.NumberTheory.Transcendence.Geo.Ideal.Basic

/-! # Local equations and stalks of vanishing ideals -/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped Topology

namespace SectionConjecture.Phase2.AllHigh

/-- A raw function regular near a point and vanishing there along a given subset. -/
def LocalEquation (X : Scheme) (Z : Set X) (p : X) (s : X.Raw) : Prop :=
  ∀ᶠ q in 𝓝 p, X.RegAt q s ∧ (q ∈ Z → ¬ IsUnit (s q))

/-- A morphism that preserves the subsets pulls back local equations. -/
theorem LocalEquation.pull {X Y : Scheme} {Z : Set X} {W : Set Y}
    {p : X} {q : Y} {s : X.Raw} (hs : LocalEquation X Z p s) (f : Y ⟶ X)
    (hp : f q = p) (h : Set.MapsTo f W Z) : LocalEquation Y W q (f.rawMap s) := by
  subst p
  exact (f.continuous.continuousAt.eventually hs).mono fun x hx ↦
    ⟨hx.1.map f x, fun hxW hunit ↦ hx.2 (h hxW)
      ((isUnit_map_iff (f.mapOs x) (s (f x))).mp hunit)⟩

/-- A local equation for a closed subset is a regular germ in the stalk of its vanishing ideal. -/
theorem localEquation_iff {X : Scheme} (D : Closeds X) (p : X) (s : X.Raw) :
    LocalEquation X D p s ↔
      X.RegAt p s ∧ s p ∈ (Scheme.IdealSheafData.vanishingIdeal D).stalk p := by
  unfold LocalEquation
  let I := Scheme.IdealSheafData.vanishingIdeal D
  constructor
  · intro h
    obtain ⟨U, hp, hU⟩ := Scheme.IdealSheafData.exists_affine_nhds h
    have hreg : X.RegOn U.1 s := fun q hq ↦ (hU q hq).1
    obtain ⟨t, ht⟩ := hreg.exists_section
    have hmem : t ∈ I.ideal U := by
      change t ∈ PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (D : Set X))
      rw [PrimeSpectrum.mem_vanishingIdeal]
      intro q hq
      by_contra hnot
      have hqu : U.2.fromSpec q ∈ U.1 :=
        U.2.range_fromSpec.le (Set.mem_range_self q)
      have hbasic : U.2.fromSpec q ∈ X.basicOpen t := by
        change q ∈ U.2.fromSpec ⁻¹ᵁ X.basicOpen t
        rw [U.2.fromSpec_preimage_basicOpen]
        exact (PrimeSpectrum.mem_basicOpen t q).mpr hnot
      exact (hU _ hqu).2 hq (by
        rw [← ht _ hqu]
        exact (X.mem_basicOpen t _ hqu).mp hbasic)
    refine ⟨hreg p hp, ?_⟩
    rw [← ht p hp]
    exact I.germOs_mem_stalk hmem p hp
  · rintro ⟨hreg, hmem⟩
    filter_upwards [hreg.eventually, I.eventually_mem_stalk hreg hmem] with q hq hm
    refine ⟨hq, fun hqD ↦ I.mem_support_iff_stalk_le.mp ?_ hm⟩
    change q ∈ ((Scheme.IdealSheafData.vanishingIdeal D).support : Set X)
    rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal]

end SectionConjecture.Phase2.AllHigh
