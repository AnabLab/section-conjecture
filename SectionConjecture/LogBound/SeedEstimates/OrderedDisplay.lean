import SectionConjecture.LogBound.SeedEstimates.DisplayCosts
import SectionConjecture.LogBound.SeedEstimates.DisplayGraph
import SectionConjecture.LogBound.SeedEstimates.DisplayWire

/-!
# Ordered display of an issued reading

The last edge of the plan already writes to the displayed integral
lattice. Transport its output through the prescribed column names.
Keep the return in the order in which it acts on those columns.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid PadCalculus Wire Wire.Register ValuedLattice GeometricTree MatrixApprox
open scoped Grid

/-- Keep the issued finite graph unchanged in the coordinates of the grid. -/
theorem ReadsGraph.ordered (i : FI) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M]
    {I J : Type} [Fintype I] [DecidableEq I] [FrameIx I] [Fintype J] [DecidableEq J] [FrameIx J]
    (e : i.α ≃ I) (j : i.α ≃ J), Coordinates i e → Coordinates i j →
    ∀ {k β : ★ℝ} {a : ★ Arena} {t : Temp} {v : ℕ} {N : ℕ → ℕ}
    {b : RegisterModel (sLog k) a t} {μ : Measure k β v N b.toValuedLattice}
    {K : Band} {L : Type} {U : Wire} {x : L → U.Register a}
    {s : Hom U U} (u : iGL ℤ_[2] I) (P : ★(GL i.α ℤ_[2]))
    {V Z : Wire} {code : ★(V.W → Z.W → Prop)}
    (X : L → Case I) (Y : L → Case J) {E : Case J} {w : J → ℝ},
    let A := basisMap (★ℤ) (j.symm.trans e).symm
    let B := basisMap (★ℤ) (j.symm.trans e)
    ☆((⟨⬡(ixOf I), u⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,P⟩) →
    Valid k K → (∀ l, (X l).Good k) → Active.Markers k E w →
    (∀ l, GaugeClose (Subpower k) (Y l).D E.D) →
    (∀ l, (Y l).F = FlagInterpolation.push ((A.map zReal).map cxMap) (X l).F) →
    (∀ l, (Y l).G = FlagInterpolation.push ((A.map zReal).map cxMap) (X l).G) →
    (∀ l, ComparisonGauge (Subpower k) (X l).D (Y l).D (A.map zReal)) →
    (∀ l, ComparisonGauge (Subpower k) (Y l).D (X l).D (B.map zReal)) →
    ReadsGraph (b := b) μ K s (asGL ℤ_[2] I u) 1 code x X (fun _ => 1) →
    (∀ l, (Y l).Good k) ∧ ∃ v : iGL ℤ_[2] J,
      ☆((⟨⬡(ixOf J), v⟩ : Σ n : FI, GL n.α ℤ_[2]) = ⟨i,P⟩) ∧
      ReadsGraph (b := b) μ K s (asGL ℤ_[2] J v) 1 code x Y (fun _ => 1) := by
  eventually M =>
  intro _ _ I J _ _ _ _ _ _ e j he hj k β a t v N b μ K L U x s u P V Z code
    X Y E w A B hu valid gx mark gauge act dorm fwd rev read
  obtain ⟨v', f, hv, eq, word, square⟩ := ‡(Coordinates.display_wire i) e j he hj K u P hu
  have ab : A * B = 1 := basisMap_symm_mul (j.symm.trans e)
  have ba : B * A = 1 := basisMap_mul_symm (j.symm.trans e)
  have gy (l : L) : (Y l).Good k := by
    refine good_of_display μ.huge mark (gauge l)
      (B := (B.map zReal).map cxMap) ?_ (gx l) (act l) (dorm l)
    rw [← Matrix.map_mul, ← Matrix.map_mul, ab, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_one _ (map_zero _) (map_one _)]
  exact ⟨gy, v', hv, ‡ReadsGraph.display _ valid ab ba X Y gx gy act dorm fwd rev
    f eq word square read⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed
