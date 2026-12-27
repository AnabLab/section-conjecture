import SectionConjecture.LogBound.SeedEstimates.IntegralColumns
import SectionConjecture.LogBound.SeedEstimates.DisplayCosts
import SectionConjecture.LogBound.SeedEstimates.DisplayIntegral
import SectionConjecture.LogBound.SeedEstimates.FuelMeasured
import SectionConjecture.LogBound.SeedEstimates.AnalyticFrame

/-!
# Placing the entire sampled family on the nominated columns

Start with the untwisted measurement in the stage frame. Use the numbered
integral basis of the adjusted lattice on the active and dormant flags, then
the fixed finite reset on the target. The source register and its full label
type are unchanged. The saturated value at zero is a separate comparison.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus Transport Wire Wire.Register
open FlagInterpolation hiding ht Maps
open Schanuel Circuit HodgeBounds MarkedWires Arena DigitWindows OrdinaryTree
open scoped LaurentSeries Alphabet

open ScalarCopy.Labels (columns)

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {m : FI} {B : P → PointComparison m}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ m}
    {d : Plan φ m B F} {l : d.Charts} {u : d.Curves}

local notation "J" => Ix.E (columns m)

set_option maxHeartbeats 400000 in
/-- The analytic disk, the original page, and the display use the same active
flag at every prescribed point. The gauge tests compare the two bases in both
directions. The dyadic reset is fixed for the whole measurement. -/
theorem Plan.rootMeasured.place (d : Plan φ m B F) (l : d.Charts) (u : d.Curves)
    (g : GL m.α ℤ) (b₀ : GL m.α ℂ) (eq : g.val.map (Int.castRingHom ℂ) = b₀.val) :
    ∀ᵂ M, ∀ [IndexWorld M] [BandRules M] [AutWorld M] [Fintype J] [DecidableEq J]
      {S : Transport.Scale} {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      (i : m.α ≃ J) (e : m.α ≃ I), Coordinates m i → Coordinates m e →
      ∀ (y : ★P) (pick : S.Pick) (X : ComparisonFamily S.diagram I)
      (D : S.Pick → GL I (★ℝ)) {a : ★ Arena} {t : Temp} {β : ★ℝ} {v : ℕ} {N : ℕ → ℕ}
      (b : RegisterModel (sLog S.k) a t) (μ : Measure S.k β v N b.toValuedLattice)
      (K : Band) {L : Type} (ph : L → S.Phase β) {U : Wire} (x : L → U.Register a)
      {p : ★ℝ → Prop} [Alcove p] (A : AnalyticFrame p J)
      (G : Tape (★ℂ) J) (H : GL J (★ℝ)) (T : GL J (★ℤ_[2])) (E : Case J) (w : J → ℝ),
      let f := toTable (m := m) g (i.symm.trans e).symm
      let q := fromTable (m := m) g (i.symm.trans e).symm
      let V := fun j => (⟨A.F (ph j).s, G, H⟩ : Case J)
      d.rootMeasured l u y pick X D b μ K ph x → Valid S.k K →
      BoundLE p (Subpower (swell S.k β)) →
      (∀ z, z ≠ 0 → InSmallDisc p z →
        A.F z = asFlt ℂ J ✧(push b₀.val (d.read l u y z))) →
      G = push ((f.map zReal).map cxMap) (quiescent (X.H pick)) →
      ComparisonGauge (Subpower S.k) (D pick) H (f.map zReal) →
      ComparisonGauge (Subpower S.k) H (D pick) (q.map zReal) →
      Active.Markers S.k E w → GaugeClose (Subpower S.k) H E.D →
      (∀ j, (V j).Good S.k) ∧ Reads b x (fun j => untwist (dyGL T) (μ.run K (V j))) := by
  eventually M =>
  intro _ _ _ _ _ S I _ _ _ i e hi he y pick X D a t β v N b μ K L ph U x p _ A G H T E w
    f q V root valid sub active dorm fwd rev mark gauge
  obtain ⟨R, hr, good, read⟩ := root
  let Y := fun j => (⟨asFlt ℂ I (R j), quiescent (X.H pick), D pick⟩ : Case I)
  have fq : f * q = 1 := toTable_fromTable _ _
  have qf : q * f = 1 := fromTable_toTable _ _
  have act (j : L) : (V j).F = push ((f.map zReal).map cxMap) (Y j).F := by
    have wet : InSmallDisc p (ph j).s := by
      change Mist p (cnorm _)
      rw [(ph j).radius, Transport.Scale.rs, RealAPI.exp_neg]
      exact mist_inv μ.gap.upper.nonneg
        (fun h => (poly_iff_not_subpower μ.gap.upper μ.gap.upper).mp μ.gap.upper.cost.poly
          (sub μ.gap.upper.nonneg h))
    have h := ‡(Plan.isRead.move d l u) i e hi he y (ph j).s (R j) (hr j)
    refine (active _ (ph j).nonzero wet).trans (Eq.trans ?_
      (‡(toTable_push (m := m) g b₀.val eq) (i.symm.trans e) _ _ h).symm)
    congr 1
    transfer +merge
    rfl
  have gy (j : L) : (V j).Good S.k := by
    refine good_of_display μ.huge mark gauge
      (B := (q.map zReal).map cxMap) ?_ (good j) (act j) dorm
    rw [← Matrix.map_mul, ← Matrix.map_mul, fq, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_one _ (map_zero _) (map_one _)]
  exact ⟨gy, Reads.integral T valid fq qf Y V good gy act (fun _ => dorm)
    (fun _ => fwd) (fun _ => rev) read⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
