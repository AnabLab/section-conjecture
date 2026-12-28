import SectionConjecture.LogBound.MarkedCharts.NamedSystems
import SectionConjecture.LogBound.TorusActions.NamedRoots
import SectionConjecture.LogBound.JointPlan.Centres.MarkedTargets
import SectionConjecture.LogBound.EndpointFlags.PairedPaths

/-!
# Charts read from one geometric tuple

Trmark 338–419. Use one occurrence list in the original moving
basis, one system of torus roots for both copies, and one long
division point. Do the reduction only after the long markings
have been fixed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts

open AlgebraicGeometry OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open PadicSchanuel MarkedWires NominatedFrames TorusCharts.LevelMarkings
open JointPlan.Centres
open EtalePathAction (Line)

variable {U J : Type} [CommRing U] [ConnectedSpace (PrimeSpectrum U)]
    {A : J → Type} [∀ j, CommRing (A j)] [∀ j, Algebra U (A j)]
    {x y : U →+* ℂ} {l : ℕ} {K : Region} {Z : Systems}
    {S : Polylogarithm.Shape} {z : S.Q → ℂˣ}

/-- Assign each occurrence of a moving summand to a named system.
An occurrence may refer to a system used elsewhere in the sum. -/
structure Sources (A : J → Type) [∀ j, CommRing (A j)] [∀ j, Algebra U (A j)]
    (x y : U →+* ℂ) (Z : Systems) (S : Polylogarithm.Shape) (z : S.Q → ℂˣ) (l : ℕ) where
  names : Type
  raw : SystemNames A x names l
  positions : Type
  useAt : positions → names
  order : Z.moving.α ≃ Σ i, raw.size (useAt i)
  path : Line x y
  torus : TorusActions.RootNames A y z l

namespace Sources

variable (s : Sources A x y Z S z l) (hl : K.len ≤ l) (f : Frames A y)

/-- One transported change of moving coordinates on all occurrences. -/
def moving : AddAut (Columns Z.moving.α K) :=
  let e := (LinearEquiv.piCongrLeft (Word K) (fun _ => Word K) s.order).toAddEquiv
  e.trans ((s.raw.columns s.path f hl s.useAt).trans e.symm)

variable {G : Type} [AddCommGroup G] {Y : G} {h d : ℕ}
    {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}
    (b : RegisterMatch.Layout Z S I d₀) (D : Ingress Z K h d)
    (r : NominatedFrames.Chart Z K h S Y z)
    (p : Frames A y → PathCoordinates.Mark h (2 ^ l) Y)

/-- The one chart associated with a tuple of all the original sections. -/
def chart : NominatedFrames.Chart Z K h S Y z :=
  let e : 2 ^ l = 2 ^ (l - K.len) * 2 ^ K.len := by rw [← pow_add, Nat.sub_add_cancel hl]
  ⟨s.moving hl f, PathLifts.cut (p f) e (by positivity) (by positivity), s.torus.atLevel hl f⟩

/-- Interpret a whole fibre at once. The scalar part is determined
by the very same two endpoints used on the duplicate columns. -/
def fibre {g : ℕ} (e : S.Y ≃ Fin g) : MarkedFibre D (Frames A y) where
  S := S
  J := I
  dup := b.dup
  g := g
  coords := e
  A := G
  Y := Y
  y := z
  base := r
  mark u := s.chart hl u p
  other u := b.others r.torus (s.torus.atLevel hl u)

/-- All intermediate markings give the same raw transition, on the
whole module including the forgotten and cold columns. -/
theorem cancel (c : NominatedFrames.Chart Z K h S Y z) (v : Columns Z.moving.α K) :
    (s.chart hl f p).raw c (r.raw (s.chart hl f p) v) = r.raw c v :=
  r.across (s.chart hl f p) c v

end Sources
end SectionConjecture.LogBound.MarkedCharts
