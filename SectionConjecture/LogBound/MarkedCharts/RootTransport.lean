import SectionConjecture.LogBound.MarkedCharts.GenericRoot
import SectionConjecture.LogBound.MarkedCharts.VertexPass

/-!
# Transport the normalized room first and the punctured frame second

Trmark 190–218 and 397–425. Both paths are chosen on the one-root
ray before specifying a vertex. The sheet of the normalization is
read only on the first path, and the original frame only on the
second. They agree at the intermediate generic point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors

open AlgebraicGeometry OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds PuiseuxBounds
open MarkedSystems EtalePathAction VolumeComparison Puiseux Arith TraceCharts
open scoped Classical

variable {A G : Type} [CommRing A] [Group G] {C : PuncturedLineData A}
    {c : A} {F : Torsor C.B G} {e : ℕ+}

/-- Inverting the peg at a point of the punctured room recovers its
original level, even if the room carries extra finite data. -/
theorem mark_from_puncture (r : Room c F e) (m : r.M →+* ℂ) :
    let b := m.comp (algebraMap r.E r.M)
    ∃ h : b r.peg ≠ 0, RoomMarks.mark r b h = m.comp r.take := by
  have := r.away
  have hn : m (algebraMap r.E r.M r.peg) ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit r.peg).map m).ne_zero
  intro b
  refine ⟨hn, ?_⟩
  have hp : RoomMarks.punct r b hn = m := by
    apply IsLocalization.ringHom_ext (Submonoid.powers r.peg)
    exact RingHom.ext (RoomMarks.punct_algebraMap r b hn)
  rw [RoomMarks.mark, hp]

end SectionConjecture.LogBound.MarkedCharts.LevelFactors

namespace SectionConjecture.LogBound.MarkedCharts.MarkedChart.RoomLift

open AlgebraicGeometry OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds PuiseuxBounds
open MarkedSystems EtalePathAction VolumeComparison Puiseux Arith TraceCharts LevelFactors
open scoped Classical

variable {S : Bottom} {M : MarkedChart S} {U : Coords S} (L : M.RoomLift U)
    {v : Option Nat.Primes} (ω : qbar →+* completedAt v) (τ : completedAt v →+* ℂ)
    (α : Puiseux Unit qbar →+* ℂ) (z : Unit → completedAt v)

local notation "A₀" => absoluteRing ω (0 : Unit → completedAt v)
local notation "A₁" => absoluteRing ω z
local notation "x₀" => τ.comp (evalRingHom ω (0 : Unit → completedAt v))
local notation "y₀" => α.comp (Subring.subtype A₀)
local notation "x₁" => α.comp (Subring.subtype A₁)
local notation "y₁" => τ.comp (evalRingHom ω z)

def regular : L.r.E →+* ↥(A₀) :=
  (L.vertexPass.comp (algebraMap L.r.E L.r.M)).codRestrict _
    (fun x => (L.vertexPass_centre ω x).1)

def regularBase := (L.regular ω).comp (algebraMap L.r.D L.r.E)

def normalized : Sol (L.regularBase ω) L.r.E := ⟨L.regular ω, fun _ => rfl⟩

variable (ha : ∀ f, Absolute ω z (L.vertexPass (L.r.take f)))

def punctured (ha : ∀ f, Absolute ω z (L.vertexPass (L.r.take f))) : M.F.A →+* ↥(A₁) :=
  (L.vertexPass.comp L.r.take).codRestrict _ ha

def puncturedBase := (L.punctured ω z ha).comp (algebraMap S.C.B M.F.A)

def frameSection : Sol (L.puncturedBase ω z ha) M.F.A :=
  ⟨L.punctured ω z ha, fun _ => rfl⟩

/-- The path chosen at zero carries the actual central marking.
The frame at its generic end is exactly the starting frame of the
other path, which evaluates the given one-root Laurent series. -/
theorem carried [ConnectedSpace (PrimeSpectrum L.r.D)] [ConnectedSpace (PrimeSpectrum S.C.B)]
    (q : Line x₀ y₀) (q' : Line x₁ y₁) :
    let b := sol (restrictLine (L.regularBase ω) q) ((L.normalized ω).map x₀)
    let t := (L.frameSection ω z ha).map x₁
    (∀ x, (L.normalized ω).map x₀ x = τ (ω (MvPowerSeries.constantCoeff (L.δ x)))) ∧
    (∃ h : b.toRingHom L.r.peg ≠ 0, RoomMarks.mark L.r b.toRingHom h = t.toRingHom) ∧
    (∀ f, sol (restrictLine (L.puncturedBase ω z ha) q') t f =
      τ (Puiseux.eval ω z ((TateSeeds.fibre U).run (EndpointBase.vertexMarking L f)))) := by
  have := CompositeHeights.coreDomain Unit qbar
  dsimp only
  rw [restrictLine_sol _ _ _ q _ (L.normalized ω),
    restrictLine_sol _ _ _ q' _ (L.frameSection ω z ha)]
  exact ⟨fun x => congrArg τ (L.vertexPass_centre ω x).2,
    mark_from_puncture L.r (α.comp L.vertexPass), fun f => congrArg (fun u => τ (Puiseux.eval ω z u)) (L.vertexPass_take f)⟩

end SectionConjecture.LogBound.MarkedCharts.MarkedChart.RoomLift
