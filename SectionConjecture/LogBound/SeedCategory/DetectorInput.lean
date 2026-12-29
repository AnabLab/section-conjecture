import SectionConjecture.LogBound.SeedCategory.DetectorReturns
import SectionConjecture.LogBound.SeedCategory.DetectorOpen
import SectionConjecture.LogBound.SeedEstimates.InputCharts

/-!
# The detector's two formal rays on the common open

Trperiod 1129–1155 and trmark 95–111. The chosen axis can be the
detector's test direction or its logarithmic direction. The second
slope is zero. Both use the same pass, frame and return.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.GenericArcs.DetectorOn

open Matrix
open scoped Classical LaurentSeries
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration GeometricDetection
open HodgeMetric Availability Period Pivot
open SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

variable [Tangent.Current] {A : Hall} {I : Type} [Fintype I] (x : A.Mark) (B : I → DetectorOn A)
    {R P : Type} [CommRing R] (f : A.A →+* R) (v : P → EmbeddingReturn A) (φ : P → R →+* ℂ)
    (h : ∀ p, (φ p).comp f = A.eval (v p).y) (hu : IsUnit (f (product x B))) (i : I)

def formula : Formula (chart x B f v φ h hu i) :=
  (Formula.nonempty _).some

local notation "c" => formula x B f v φ h hu i
local notation "g" => chart x B f v φ h hu i

/-- The ordinary input at a prescribed axis and slope. -/
def input (j : (B i).H.ι) (s : R) : Input R P :=
  ⟨_, _, _, Seed.pair (B i).n (regauge (B i).H ((B i).choice x).g ((B i).choice x).e)
    (fun p => (B i).w.give ((v p).pass (B i).a))
    (faceArc (c).frame ((c).conn j) (g).f j s (g).e) (faceArc (c).frame ((c).conn j) (g).f j 0 (g).e)⟩

local notation "L" => input x B f v φ h hu i

def charts (j : (B i).H.ι) (s : R) : Seed.Charts φ (L j s).seed :=
  .pair c j j s 0

theorem shot (j : (B i).H.ι) (s : R) (p : P) :
    let r := (B i).H.shot ((B i).w.give ((v p).pass (B i).a))
    (L j s).shot p = r.tensor r.dual := rfl

theorem transports (j : (B i).H.ι) (s : R) {K : Type} [Field K] (ψ : R →+* K) :
    (L j s).flag K ψ =
      (faceArc (c).frame ((c).conn j) (g).f j s (g).e K ψ).F.tensor
        (dualF (faceArc (c).frame ((c).conn j) (g).f j 0 (g).e K ψ).F) := rfl

theorem ordinary [Algebra ℚ R] (j : (B i).H.ι) (s : R) :
    OrdinaryFuel (L j s).flag :=
  (L j s).seed.ordinary (charts x B f v φ h hu i j s).onChart

/-- Realize either of the detector axes on the common principal open.
The very same recipe works for a further shrink via `input`. -/
def atOpen (j : (B i).H.ι) (s : RingAt x B) : Input (RingAt x B) (Return x B) :=
  input x B (baseAt x B) Subtype.val target target_base (unitAt x B) i j s

def chartsAtOpen (j : (B i).H.ι) (s : RingAt x B) :
    Seed.Charts target (atOpen x B i j s).seed :=
  charts x B (baseAt x B) Subtype.val target target_base (unitAt x B) i j s

end SectionConjecture.LogBound.SeedCategory.GenericArcs.DetectorOn
