import SectionConjecture.LogBound.SeedEstimates.ArrivalNote
import SectionConjecture.LogBound.SeedEstimates.CompositeNotes

/-!
# The selected pair at measurement depth

Use the height bound on the common nilpotent to control the spin of the
packet at the selected sector. This gives the dormant comparison without
a symbol for all visitors.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport OrdinaryTree MatrixApprox
open FlagInterpolation hiding ht Maps
open FlagGeneration.GrowthBounds (HeightBound)
open scoped LaurentSeries

variable [Tangent.Current]

/-- The proof of `EstimateFamily.Cert.spin` in the OAI pin
(`Availability/GaugeCost.lean`) only uses the size of the scale. -/
theorem arrival_spin : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {i : Ix} [Finite i.E]
    {X : EstimateFamily i} {S : Transport.Scale} [Giant S.k] {d x j}, X.Cert S d x j →
    ∀ p (τ : ★ℂ), Holds (Poly S.k) τ → Both (Poly S.k) ((X.snap S j).spin p τ) := by
  eventually M =>
  intro _ _ i _ X S _ d x j cert p τ hτ
  rw [(‡EstimateFamily.shotEq X S j p).spin]
  have good := cert.good
  obtain ⟨N, hN⟩ := ‡price_mat i.E i.E ✧X.c.N (standard_natCast d) (by
    transfer [good]
    exact HeightBound.extend good.cuspEstimate.light le_rfl good.K_le)
  let A : iMat ℂ i.E i.E := ✧(τ • X.c.nc)
  have eq : asMat ℂ i.E i.E A = τ • N.map (Rat.castHom (★ℂ)) := by
    have cast : Rat.castHom (★ℂ) = (algebraMap (★ℚ) (★ℂ)).comp (Rat.castHom _) :=
      Subsingleton.elim ..
    rw [cast, RingHom.coe_comp, ← Matrix.map_map, ← hN]
    lin_transfer +zeta
    rfl
  have spin := ‡nilExp_cost (p := Poly S.k) i.E A
    (by transfer +zeta; exact (X.c.nil.map (algebraMap ℚ ℂ).mapMatrix).smul τ)
    (by rw [eq]; exact (max_rat (p := Poly S.k) _).smul hτ)
  convert spin using 1
  apply congrArg (asGL ℂ _)
  transfer +zeta
  rfl

universe z v
variable {R P : Type} [CommRing R]
  {n : FI} {H : HodgeEstimate n} {j : P → EmbeddingReturn H.B.D}
  {W V : ∀ (K : Type) [Field K], (R →+* K) → FormalTransport K n}
  {Ctr : Type z} {L : Ctr → Type v}

/-- Restrict to the chosen centre and lift. The restricted note and
its two frame values are definitionally the original ones. This lets
the centre and label types be chosen after the comparison world. -/
def PairChart.single [M : World] [Arith M] [BandRules M] [AutWorld M] [IndexWorld M]
    {S : Transport.Scale} {u : Stage R P S} {i : Ix} [Finite i.E]
    {X : EstimateFamily i} {pk : Ctr → S.Pick} {measured : Set S.Pick}
    {r : PairLift u measured X H j W V} (t : PairChart r pk L) (c : Ctr) (l : L c) :
    PairChart r (fun _ : Unit => pk c) (fun _ => Unit) where
  depth := t.depth
  limited := t.limited
  step _ _ := t.step c l
  a _ _ := t.a c l
  b _ _ := t.b c l
  ready _ _ := t.ready c l
  first_size _ _ := t.first_size c l
  second_size _ _ := t.second_size c l
  first_hit _ _ := t.first_hit c l
  second_hit _ _ := t.second_hit c l
  first _ := t.first c
  second _ := t.second c
  first_pin _ _ := t.first_pin c l
  second_pin _ _ := t.second_pin c l
  transport _ _ := t.transport c l
  gauge _ _ := t.gauge c l
  dormant _ _ := t.dormant c l

/-- A paired leaf at a single selected lift, with the same sector and turn
in the note and in the measured comparison. -/
theorem PairChart.selected_at (q : ℕ) :
    ∀ᵂ M, ∀ [IndexWorld M] [AutWorld M] [BandRules M]
      {S : Transport.Scale} {u : Stage R P S} {i : Ix} [Finite i.E]
      {X : EstimateFamily i} {pk : Ctr → S.Pick} {measured : Set S.Pick}
      (r : PairLift u measured X H j W V) (t : PairChart r pk L) (c : Ctr) (l : L c)
      {β : ★ℝ} (h : S.Phase β) {b : ★Arena} {d : ℕ} (_o : OrientationData S.k β b d),
      Limited S.C → 2 * ((d + 3 : ℕ) : ★ℝ) ≤ S.C →
      r.cost + r.cost ≤ q → ∀ (w : β ∈ Set.Icc S.b₀ S.b₁),
      (LeafData.pair r t).SelectedNote pk d q c l w h := by
  eventually M =>
  intro _ _ _ S u i _ X pk measured r t c l β h b d o limited depth large w
  have := o.giant
  obtain ⟨reg, polar, cost, move, active⟩ :=
    ‡(PairChart.active (H := H) (j := j) (W := W) (V := V) (L := L)) r t c l h o depth
  refine (LeafData.selectedNote_iff _ _ _ _ _ _ _ _).mpr
    ⟨reg, ⟨polar, cost.trans (Nat.cast_le.mpr large), move, rfl⟩, active, ?_⟩
  have pos : 0 ≤ S.C := le_trans (by positivity) depth
  have sector := ‡Displaced.sector_poly o.giant.huge limited pos h
  have spin := ‡arrival_spin r.cert (pk c) h.sector sector
  exact ‡(PairChart.quiet (H := H) (j := j) (W := W) (V := V) (L := L)) r t c l h o w
    (spin.tens spin.dual) _ active

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
