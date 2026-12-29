import SectionConjecture.LogBound.TorusExpansion.SampledTableGerms
import SectionConjecture.LogBound.JointPlan.Centres.PricedTableMatrix
import SectionConjecture.LogBound.JointPlan.Centres.UniformPlayback

/-!
# A paid comparison on the actual marked table

The matrix being replaced is the common scaled Taylor model. Its
coefficient bound follows from the nearby physical lifts. The new
matrix is the encoded flag of the same physical table at the same
logarithm. No additional coordinate or column bound depends on the
particular table.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence Groups PeriodBounds DigitWindows PolyAction
open PadicSchanuel Encoding EncodingParameters Polylogarithm
open Scales PriceBounds Coding OutputJets Components Polynomials Brackets
open Equations.Jet MovingGates.Radial Arith
open TorusExpansion
open FlagInterpolation (push std)
open PolynomialCopies (modelTape)
open scoped Alphabet MvPolynomialNorm

namespace WireSide

open OAI.NumberTheory.RankCircuits.EC
open FactorialColumns (onColumns PhysicalJetBounds)

/-- Take the wire instances from the shape before expanding the concrete
register, as in the definition of `PlaybackAllowance`. -/
abbrev PaidWireColumns (shape : PadicSchanuel.Polylogarithm.Shape)
    (n : ℕ) (k x : ℝ) (F G : FlagInterpolation.Tape ℂ shape.Wire) : Prop :=
  PaidColumns n k x F G

variable {h d R : ℕ} {H : Ranks.Hodge h d R} {S : MarkedWires.Shape} {T W : FI}
  {A : HodgeData S H} {ι : A.jets.equationGenerators.α ↪ T.α}
  {F : Type} [Field F] [NumberField F] {θ : F} {P : Nat.Primes}
  {α : F →+* A.jets.field} {q : Coding.OutputJets.Pair A.jets.pointVariables P θ R}
  {b : Polynomials A.jets.pointVariables q.β R} {hR : 1 < R} {anchor : Fin h}
  {a : ℕ} {B : Band} {m : ℕ} {c : ℝ} {k : ℕ} {x : A.jets.pointVariables.α → PowerSeries F}
  (U : SmallColumns.Table α q b T W d hR (fun i => A.jets.torusAndLie (.inl i))
    (fun i => A.jets.torusAndLie (.inr i)) anchor a B m c k
    (onColumns T W A ι).jets.ordinaryEquationColumn x)
  {side : Bool} (p : Location (onColumns T W A ι) side) (j : Fin R)
  (y : output A.jets.pointVariables → ℂˣ) (Y : output A.jets.pointVariables → ℂ)
  (e : F →ₐ[ℚ] ℂ) {ε s e₀ C : ℝ} {N n : ℕ}

local notation "V₀" => JetData.pointVariables (HodgeData.jets A)
local notation "A₀" => onColumns T W A ι
local notation "z₀" => (fun i => Units.val (y i))
local notation "n₀" => (Fin.val j + 1)
local notation "F₀" => PolynomialCopies.model (scalarShape (onColumns T W A ι) hR anchor) hR anchor (Request h d)
local notation "N₀" => ⌊ramp B k⌋₊

variable {r : ℝ}

set_option maxHeartbeats 400000 in
/-- The long and short coefficient lists use the same comparison. -/
theorem paid_table (last : j.val + 1 = R)
    (limit : ∀ (sel : Fin h → (V₀).α) (i : Fin h),
      ColumnLimit (FactorialColumns.parameters V₀ T W hR sel i) (Request h d) N)
    (inverse : ∀ (sel : Fin h → (V₀).α) (i : Fin h),
      PlaybackAllowance ((FactorialColumns.parameters V₀ T W hR sel i).layout (Request h d)).shape n)
    (paid : PlaybackAt q b hR B c C N ε k) (adm : B.admits e₀ s)
    (time : ‖(y (.inr 0)).val‖ ≤ Real.exp C)
    (basis : ‖(y (.inl (.inr ()))).val‖ ≤ Real.exp C)
    (points : ∀ i, ‖(y (.inl (.inl i))).val‖ ≤ Real.exp (C * (k : ℝ) ^ (B.α + 10 * B.upper)))
    (small : ‖(y (.inr 2)).val‖ ≤ Real.exp (-((k : ℝ) ^ s)))
    (bounds : PhysicalJetBounds R k y Y)
    (base : Base (multiplier P N₀ ^ m) (code B true R R k).H z₀)
    (hz : (y (.inl (.inr ()))).val = A.jets.embedding (α q.β))
    (he : e.toRingHom = A.jets.embedding.comp α)
    (hw : (y (.inr 4)).val = if side then 1 else 2)
    (ht : (y (.inr 0)).val = p.theta) (hs : p.inputScale = (A₀).scales a)
    (germs : U.Germs e side p.theta p.point A.jets.displacement r) :
    PaidWireColumns F₀ n k ((k : ℝ) ^ (1 + ε))
      (modelTape (scalarShape A₀ hR anchor) hR anchor (I := Request h d) Y
        (playbackScale R (q.a * b.a) •
          taylorLifts p j tatePeriodUnit y Y (.inr 2) (.inr 5) hR anchor))
      (push (wireMatrix ((F₀).flag (U.physical.step side) Y)) (std fun l => ((F₀).idx l : ℤ))) := by
  obtain ⟨M, u, shrink, glob, loc, first, second, rate⟩ := germs
  obtain ⟨prices, tiny⟩ := paid.slots adm U side y Y base hw bounds time basis points small
  obtain ⟨near, matrix⟩ := priced_table_matrix (r := r) (v := playbackShrink B k)
    (ρ := playbackShrink B k ^ 2) (M := M) (u := u) U p j y Y e last limit prices bounds base hz he
    hw ht hs shrink glob loc first second rate
  have usable : PlaybackAllowance F₀ n :=
    inverse (fun i => A.jets.torusAndLie (.inl i)) anchor
  exact usable paid.two (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    (U.physical.step side) Y (playbackScale R (q.a * b.a) •
      taylorLifts p j tatePeriodUnit y Y (.inr 2) (.inr 5) hR anchor)
    bounds.log_norm tiny (fun o i l => (near o i l).trans paid.column) matrix

end WireSide
end SectionConjecture.LogBound.JointPlan.Centres
