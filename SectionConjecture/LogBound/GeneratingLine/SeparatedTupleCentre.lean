import SectionConjecture.LogBound.GeneratingLine.TupleCentre
import SectionConjecture.LogBound.TorusCharts.SeparatedCentre

/-!
# One final centre: ordered tuples and a separated coordinate

Trmark 155–186. `TupleOrigin.common_centre` chooses the final centre
`H` after ordering the tuples; `Centre.separate` makes one chart
coordinate minus one a unit. Both hold on the same `H`: add the image
of that coordinate minus one to the generic list before choosing `H`.
Its unit on the cover then comes from the base, by injectivity of the
generic embedding and faithful flatness.

Step 3 of the split of `ordinary_seed_algebraic` (#3672, doubt 13).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.TupleOrigin

open SAV OAI.NumberTheory.Transcendence
open Vertical AV TorusCharts MvPolynomial
open scoped Polynomial

variable {k : Type} [Field k] {G : AbVar k} {g N N₀ : ℕ} {V : Universal G g}
    {U : ScalarOpen V.family} {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra K ℂ]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] {L₀ : IntermediateField K Ω}
    (B : Centre U N₀ K L₀) (τ : Ω →+* ℂ)
    {R J : Type} [CommRing R] {p : B.ring[X] →+* R} {q : R →+* B.ring}
    (o : J → TupleOrigin B.spreadChart p q (τ.comp B.M.genericPoint))
    [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    [CharZero K] [IsFractionRing (MvPolynomial (Fin g) U.C.R) K] [Finite J]

/-- The conclusion of `common_centre`, together with the unit of
`Centre.separate` for one chart coordinate `i`, on the same final centre.
Then `Centre.ne_zero` gives `H.T ≠ 0` from the value one at zero. -/
theorem common_centre_separated {P : V.family.B k} (regular : U.At P) (hN : 0 < N)
    (extendsK : τ.comp (algebraMap K Ω) = algebraMap K ℂ)
    (i : Fin (g + (model G).dim)) :
    ∃ L : IntermediateField K ℂ, FiniteDimensional K L ∧
      ∀ t : Set L, t.Finite → ∃ H : Centre U N K L,
        Nonempty (Comparisons B τ o H) ∧
        t ⊆ Set.range H.M.e ∧ (∀ y ∈ t, y ≠ 0 → ∃ u : H.ringˣ, H.M.e u = y) ∧
        Nonempty H.Fibre ∧ Nat.card H.Fibre = Module.finrank K L ∧
        IsUnit ((H.chart.y i).val - 1) := by
  obtain ⟨L, fd, hL⟩ := common_centre B τ o regular hN extendsK
  refine ⟨L, fd, fun t ht => ?_⟩
  let r : MvPolynomial (Fin g) U.C.R := U.z i - 1
  let y₀ : L := algebraMap K L (algebraMap _ K r)
  have hy₀ : y₀ ≠ 0 := by
    have hr : r ≠ 0 := sub_ne_zero.mpr (U.coordinate_ne_one regular i)
    exact (map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective _ K)).mpr hr)
  obtain ⟨H, m, hsub, hunit, hne, hcard⟩ := hL (insert y₀ t) (ht.insert y₀)
  refine ⟨H, m, (Set.subset_insert _ _).trans hsub,
    fun y hy => hunit y (Set.mem_insert_of_mem _ hy), hne, hcard, ?_⟩
  obtain ⟨u, hu⟩ := hunit y₀ (Set.mem_insert _ _) hy₀
  have hfree : Module.Free (Localization.Away (U.h * H.M.b)) H.ring := H.M.free
  have hdom : IsDomain H.ring := H.M.domain
  let yi : Localization.Away (U.h * H.M.b) := (H.chart.y i).val
  have hy : yi - 1 =
      algebraMap (MvPolynomial (Fin g) U.C.R) (Localization.Away (U.h * H.M.b)) r := by
    rw [map_sub, map_one]
    rfl
  have key : (u : H.ring) = algebraMap (Localization.Away (U.h * H.M.b)) H.ring (yi - 1) := by
    apply H.M.injective
    rw [hu, hy]
    exact (H.M.base r).symm
  exact isUnit_of_map_unit (algebraMap (Localization.Away (U.h * H.M.b)) H.ring) (yi - 1)
    (key ▸ u.isUnit)

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.TupleOrigin
