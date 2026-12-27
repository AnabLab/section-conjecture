import SectionConjecture.LogBound.MarkedCharts.NamedFibre

/-!
# The two nominated endpoints from a pair of geometric lifts

Trmark 386–404. Carry the list of system occurrences unchanged
between the two lifts. Read the long path and the torus entries
from the same nominated tuples. Pair the long paths before cutting
to the band, and use the arc root also in the reference frame.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.Sources

open AlgebraicGeometry OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open PadicSchanuel MarkedWires NominatedFrames TorusCharts.LevelMarkings
open EndpointFlags TerminalFrames LocalWeights PolynomialFrames RegisterMatch
open EtalePathAction (Line)
open scoped Classical

attribute [local instance] EndpointFlags.Paths.group TorusCovariance.Run.fin TorusCovariance.Run.dec

variable {U J : Type} [CommRing U] [ConnectedSpace (PrimeSpectrum U)]
    {A : J → Type} [∀ j, CommRing (A j)] [∀ j, Algebra U (A j)]
    {x y y' : U →+* ℂ} {l : ℕ} {K : Region} {Z : Systems}
    {S : Polylogarithm.Shape} {z : S.Q → ℂˣ}

/-- Use the same systems, names and column ordering at the other lift. -/
def along (s : Sources A x y Z S z l) (p : Line x y')
    (t : TorusActions.RootNames A y' z l) : Sources A x y' Z S z l where
  names := s.names
  raw := s.raw
  positions := s.positions
  useAt := s.useAt
  order := s.order
  path := p
  torus := t

variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ} [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}
    {h d j m : ℕ} {G : Type} [AddCommGroup G] {Y : G}
    (q : Shared b K C i) (D : Ingress Z K h d)
    (s : Sources A x y Z S q.final.start (j + m)) (p : Line x y')
    (t : TorusActions.RootNames A y' q.final.start (j + m))
    (f : Frames A y) (g : Frames A y')
    (path : Frames A y → PathCoordinates.Mark h (2 ^ (j + m)) Y) (T : G)
    (ν : Request h d)
    (hp : PathReadings.Paired m j (path f) T ν)
    (cuts : ℕ) (hl : K.len ≤ j + m) (hb : K.len ≤ (cuts + 1) * m)
    (arc : Frames A y' → Marking.Basis h (2 ^ (j + m)) G)
    (ref : AddAut (Columns Z.moving.α K))
    (basis : Marking.Basis h (2 ^ K.len) G)
    (torus : TorusActions.Endpoint (2 ^ K.len) q.final.start)

/-- The arc root lies over the same target as the common root.
It can be used with every basis of the arc fibre. -/
def arcMark (a : Marking.Basis h (2 ^ (j + m)) G) : PathCoordinates.Mark h (2 ^ (j + m)) Y :=
  ⟨T, by
    obtain ⟨v, rfl, -⟩ := hp a
    exact v.projects, a⟩

/-- The two full moving bases, together with the fixed reference. -/
def frames : EndpointFlags.Paths.Frames q h G (j + m) :=
  ⟨s.moving hl f, (s.along p t).moving hl g, ref, arc g, basis, torus⟩

include hp hb in
/-- The receiver reads exactly the two extracted charts. The equations
on the two endpoint markings specify the nomination on the scalar side. -/
theorem paired_charts
    (hc : q.common = s.torus.atLevel hl f)
    (ha : q.final.reference.left = t.atLevel hl g) :
    let F := frames q s p t f g hl arc ref basis torus
    let a := EndpointFlags.Paths.ofPaired q D (path f) T ν hp cuts hl hb F
    a.a = s.chart hl f path ∧
    a.c = (s.along p t).chart hl g
      (fun u => arcMark f path T ν hp (arc u)) ∧
    a.r.moving = ref ∧ a.r.torus = torus ∧ a.r.path.root = a.c.path.root ∧
    a.a.path.root = (2 ^ (j + m - K.len) : ℕ) • (path f).root ∧
    a.c.path.root = (2 ^ (j + m - K.len) : ℕ) • T := by
  intro F a
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · exact congrArg (fun v => NominatedFrames.Chart.mk (s.moving hl f) (s.chart hl f path).path v) hc
  · exact congrArg (fun v => NominatedFrames.Chart.mk ((s.along p t).moving hl g) a.c.path v) ha

end SectionConjecture.LogBound.MarkedCharts.Sources
