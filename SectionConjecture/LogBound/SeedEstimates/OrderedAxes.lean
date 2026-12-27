import SectionConjecture.LogBound.SeedEstimates.GeometricCoordinates
import SectionConjecture.LogBound.SeedCategory.FixedTemplate

/-!
# Ordered coordinates of the two rays of a marked detector

For #2721. The same equivalences feed both calls of Formula.packet_flags
in the construction of PairLift. The regauging may change the adapted
frame at the point, but it preserves both sets of indices.
-/

set_option autoImplicit false
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Nonstandard SeedCategory
open scoped Classical

/-- Ordered reindexing for the gauge of a fixed detector. The label and
the axis equivalence both agree with the given ordinary indices. -/
theorem ordered_axes [Tangent.Current] {n : FI} (Y : HodgeEstimate n) :
    ∀ᵂ M, ∀ {X : EstimateFamily ☆n} (g : Gauge Y) (e : SeedCategory.Labels n),
      ☆(X = regauge Y g e) →
      ∃ (b : n.α ≃ Ix.E ☆n) (u : Y.ι ≃ Ax X),
        Coordinates n b ∧ (∀ a : n, ☆(HEq ⬡(b a) a)) ∧ (∀ i : Y.ι, ☆(HEq ⬡(u i) i)) := by
  have heqOf (i : n.α) : ∀ᵂ M, ∀ y : Ix.E ☆n,
      ☆((⟨⬡(☆n), ⬡y⟩ : Σ k : FI, k.α) = ⟨n, i⟩) → ☆(HEq ⬡y i) := by
    eventually M =>
    intro y h
    transfer [h]
    exact (Sigma.mk.inj h).2
  have coord (i : Y.ι) : ∀ᵂ M, ∀ {X : EstimateFamily ☆n} (g : Gauge Y)
      (e : SeedCategory.Labels n), ☆(X = regauge Y g e) → ∃ y : Ax X, ☆(HEq ⬡y i) := by
    eventually M =>
    intro X g e hr
    transfer [hr]
    subst X
    exact ⟨i, HEq.rfl⟩
  have unique (ij : Y.ι × Y.ι) : ∀ᵂ M, ∀ {X : EstimateFamily ☆n} (g : Gauge Y)
      (e : SeedCategory.Labels n), ☆(X = regauge Y g e) →
      ∀ y : Ax X, ☆(HEq ⬡y ij.1) → ☆(HEq ⬡y ij.2) → ij.1 = ij.2 := by
    eventually M =>
    intro X g e hr y h k
    by_contra hne
    transfer +keep [hr, h, k]
    subst X
    exact hne (eq_of_heq (h.symm.trans k))
  have count : ∀ᵂ M, ∀ {X : EstimateFamily ☆n} (g : Gauge Y) (e : SeedCategory.Labels n),
      ☆(X = regauge Y g e) → (axes X).card = ☆(Fintype.card Y.ι) := by
    eventually M =>
    intro X g e hr
    transfer [hr]
    subst X
    rfl
  have hn := Filter.eventually_all.mpr heqOf
  have hc := Coordinates.fixed n
  have co := Filter.eventually_all.mpr coord
  have un := Filter.eventually_all.mpr unique
  eventually M =>
  intro X g e hr
  have := ‡indexWorld
  obtain ⟨b, hb⟩ := ‡hc
  have hk := ‡count g e hr
  have hk' : (axes X).card = ((Fintype.card Y.ι : ℕ) : ★ℕ) :=
    hk.trans (‡(natCast_fixed (Fintype.card Y.ι))).symm
  have : Finite (Ax X) := IndexWorld.finite (axes X) (Fintype.card Y.ι) hk'.le
  choose f hf using fun i => ‡co i g e hr
  refine ⟨b, Equiv.ofBijective f ?_, hb, fun a => ‡hn a (b a) (hb.2 a), hf⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro i j hij
    exact ‡un (i, j) g e hr (f j) (hij ▸ hf i) (hf j)
  · apply Nat.cast_injective (R := ★ℕ)
    rw [IndexWorld.card]
    exact hk'.symm

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
