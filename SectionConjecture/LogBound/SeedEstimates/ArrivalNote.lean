import SectionConjecture.LogBound.SeedEstimates.ArrivalDormant
import SectionConjecture.LogBound.SeedEstimates.ArrivalPair

/-!
# A selected note for a paired leaf

The ordered chart at the arrival mark already uses the Betti basis
of the packet. Use the identity rational matrix. The comparison of
the two marked transports enters in the calculation of the move.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport OrdinaryTree MatrixApprox
open FlagInterpolation hiding ht Maps
open scoped LaurentSeries

variable [Tangent.Current]

universe z v
variable {R P : Type} [CommRing R]
  {n : FI} {H : HodgeEstimate n} {j : P → EmbeddingReturn H.B.D}
  {W V : ∀ (K : Type) [Field K], (R →+* K) → FormalTransport K n}
  {Ctr : Type z} {L : Ctr → Type v}

/-- Read the selected lift in its own slot. It suffices to match the
installed flag at this one argument and the note at this one label. -/
theorem PairChart.selected_note {Tag : Type} (tag : Tag) (q : ℕ) :
    ∀ᵂ M, ∀ [IndexWorld M] [AutWorld M] [BandRules M]
      {S : Transport.Scale} {u : Stage R P S} {i : Ix} [Finite i.E]
      {X : EstimateFamily i} {pk : Ctr → S.Pick} {measured : Set S.Pick}
      (r : PairLift u measured X H j W V) (t : PairChart r pk L) (c : Ctr) (l : L c)
      {β : ★ℝ} (h : S.Phase β) {b : ★Arena} {d : ℕ} (_o : OrientationData S.k β b d),
      Limited S.C → 2 * ((d + 3 : ℕ) : ★ℝ) ≤ S.C →
      r.cost + r.cost ≤ q → ∀ (w : β ∈ Set.Icc S.b₀ S.b₁),
      let data := LeafData.pair r t
      let ν := data.node tag
      ν.Genuine →
      ∀ (Φ : LeafFrame Ctr ν) (y : Scale.Sm (ixOf ν.J)),
      Φ c h.s = data.flag c h.s → y = data.note c l h →
      NoteAt pk ν Φ d q c w h y 1 := by
  eventually M =>
  intro _ _ _ S u i _ X pk measured r t c l β h b d o limited depth large w data ν genuine Φ y flag note
  have one (U : Case ν.J) : U.changeBy (1 : GL ν.J (★ℝ)) = U := by
    simp only [Case.changeBy, map_one, Units.val_one, push_one, one_mul]
  simp only [NoteAt, referenceCase, map_one, one, Units.val_one,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, bettiCase, flag, note]
  obtain ⟨reg, polar, cost, move, active⟩ :=
    ‡(PairChart.active (H := H) (j := j) (W := W) (V := V) (L := L)) r t c l h o depth
  refine ⟨reg, polar, cost.trans (Nat.cast_le.mpr large), congrArg Units.val move, active, ?_⟩
  obtain ⟨_, _, sym, _⟩ := genuine
  have pos : 0 ≤ S.C := le_trans (by positivity) depth
  have sector := ‡Displaced.sector_poly o.giant.huge limited pos h
  exact ‡(PairChart.quiet (H := H) (j := j) (W := W) (V := V) (L := L)) r t c l h o w
    (sym.sound.spin _ _ sector) _ active

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
