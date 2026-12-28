import SectionConjecture.LogBound.EndpointFlags.Internal
import SectionConjecture.LogBound.PathReadings.ReceiverMarkings

/-!
# The two receiver readings on one long pair

Keep the requests and the chosen paths in one description, including
the factorization through both internal markings.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.EndpointFlags
open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open PadicSchanuel MarkedWires NominatedFrames RegisterMatch TerminalFrames LocalWeights
open scoped Alphabet Classical

attribute [local instance] Paths.group TorusCovariance.Run.fin TorusCovariance.Run.dec

variable {Z : Systems} {S : Polylogarithm.Shape} {K : Region}
    {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ} [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}
    (q : Shared b K C i) (M M' : AddAut (Columns Z.moving.α K))
    (common arc : TorusActions.Endpoint (2 ^ K.len) q.final.start)

/-- Use the supplied long pair, for instance `PathReadings.at_index`.
The basis and the arc root in the reference are those of this pair. -/
def Shared.OnPair {h d : ℕ} (request : Request h d) : Prop :=
  q.common = common ∧ q.final.reference.left = arc ∧
  ∀ {A : Type} [AddCommGroup A] {Y : A} {j m : ℕ}
    (x : PathCoordinates.Mark h (2 ^ (j + m)) Y) (T : A)
    (hp : PathReadings.Paired m j x T request) (s : ℕ)
    (hl : K.len ≤ j + m) (hb : K.len ≤ (s + 1) * m)
    (R : Ingress Z K h d) (ref : AddAut (Columns Z.moving.α K))
    (cycles : Marking.Basis h (2 ^ (j + m)) A),
    let F := Paths.Frames.ofBasis q M M' ref cycles hl
    let t := Paths.ofPaired q R x T request hp s hl hb F
    t.a.path.root = (2 ^ (j + m - K.len) : ℕ) • x.root ∧
    t.c.path.root = (2 ^ (j + m - K.len) : ℕ) • T ∧
    t.r.path.root = t.c.path.root ∧ t.r.torus = common ∧
    ∀ u v : NominatedFrames.Chart Z K h S Y q.final.start,
      let left := M.symm.trans u.moving
      let mid := u.raw v
      let right := v.moving.symm.trans M'
      q.indices.move right * q.indices.move mid * q.indices.move left = t.input ∧
      q.indices.bridge v.torus arc right * q.indices.bridge u.torus v.torus mid *
        q.indices.bridge common u.torus left = t.output

theorem Shared.onPair_of_ends {h d : ℕ} (request : Request h d)
    (hc : q.common = common) (ha : q.final.reference.left = arc) :
    q.OnPair M M' common arc request := by
  refine ⟨hc, ha, ?_⟩
  intro A _ Y j m x T hp s hl hb R ref cycles F t
  exact ⟨rfl, rfl, rfl, hc, Paths.ofPaired_internal q R x T request hp s hl hb F hc ha⟩

end SectionConjecture.LogBound.EndpointFlags
