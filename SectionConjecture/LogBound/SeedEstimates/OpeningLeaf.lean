import SectionConjecture.LogBound.SeedEstimates.OpeningTicket
import SectionConjecture.LogBound.SeedEstimates.OpeningCode

/-!
# Read the initial column on the very ray of the issued ticket

Trmark 194–212 and 299–318. Before any later observations, continue the
given closed marking along the ray at the original embedding. The
comparison at its tip is on the opened frame. Restore its prefix on the
right to read the column from the original hot domain.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups Matrix EtalePathAction
open RootedSweep GeneratingLine ArchSlice MarkedCharts HallFrames CuspLine RoomCap
open HodgeBounds HodgeBounds.FourierGates VolumeComparison
open Transport.PeriodCalibration Puiseux LocalSplitting TraceCharts DiagramBounds MovingGates
open HodgeBounds.PuiseuxBounds (Room)
open scoped Grid Alphabet

local instance openingLeafDigit : Digit := ⟨2, Nat.prime_two⟩

variable [Current] {I : Type} [Fintype I] [DecidableEq I] {N bound : ℕ}
    {F : FrameCover I N bound}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : ArchSlice.Wire ⟨FI.of I, K⟩ ℓ σ} {a : TablePoint F.G w}
    {H : Hall} {d : SectionPorts H F.O} {p : H.Mark} {σ₀ : qbar →+* ℂ}
    {r : Room w.S.c w.M.F w.M.e} {δ : r.E →+* qbar} {hδ : r.Over w.M.q δ}
    {raw issued : ArchSlice.Wire.Ticket (LetterTable.write w a.rows)}
    {B G : GL I ℤ_[2]}

local notation "edge₀" => rooted F.C F.G.cusp ℓ.d
local notation "proj₀" => projection F.C F.G.cusp ℓ.d
local notation "rail₀" => rail F.C F.G.cusp ℓ.d a.table.base.toRingHom
local notation "x₀" => σ₀.comp a.β

set_option maxHeartbeats 400000 in
/-- The actual initial ray and continued marking. The first reading
exists, and every reading of that same marking in the table frame
recovers the opening after restoring this ray's own prefix. -/
theorem OpeningOn.initial_column
    (o : d.OpeningOn (F := F) a p σ₀ r δ hδ raw issued B G) :
    ∃ (_conn : ConnectedSpace (PrimeSpectrum r.D)) (ray : Ray (edge₀).A) (u : (edge F.C F.G.cusp).Deck ℓ.d →+* ℂ)
      (m : F.C.W.Mark) (s : Origin (withArcs F.O (d.arcs p)))
      (h : (edge₀).Runs ray (x₀) u) (_ : u.comp (proj₀) = (F.C.W.loc m).toRingHom)
      (j : r.D →+* (edge₀).A),
      s.mark = projected F.O F.f m ∧
      (∀ arms : ∀ k, Arm (edge₀) (F.O.B k) ℓ.d,
        (∀ k, (proj₀).comp (F.f k).ψ = (arms k).sq.openMap) →
        AtOrigin (O := F.O) (fun k => (arms k).sq) (x₀) ray (α := d.arcs p) s) ∧
      j.comp (algebraMap (Polynomial w.S.A) r.D) = rail₀ ∧
      ∃ at₀ : ((x₀).comp (edge₀).base).comp j = (σ₀.comp δ).comp (algebraMap r.D r.E),
      let l := (_root_.Path.refl (((x₀).comp (edge₀).base).comp j)).cast at₀.symm rfl
      let t := sol (sail (l.trans (h.path.map (compC j).continuous)))
        (issuedFace (A := r.D) σ₀ δ)
      let v := (chosen F.G.full).frame a.n m
      let A := F.A.tr s.prefix
      ∃ ht : t.toRingHom r.peg ≠ 0,
        let sees := fun g : GL I (ZMod (2 ^ a.n)) =>
          ((F.G.levels a.n).push g v.toRingHom).comp a.table.read.toRingHom =
            RoomMarks.mark r t.toRingHom ht
        sees (ArithmeticSystem.toDigitRing a.n (B * A⁻¹)) ∧
        ∀ g, sees g → reduceP K B = LevelTorsors.reduce a.size g * reduceP K A := by
  obtain ⟨conn, _, _, _, view, _, _⟩ := o
  obtain ⟨ray, u, m, s, h, i, j, mark, arms, railEq, carry⟩ := view
  have base : (x₀).comp a.table.base.toRingHom = σ₀.comp w.M.q := by
    rw [RingHom.comp_assoc, a.origin]
  have face := rail_face F.C F.G.cusp ℓ.d a.table.base.toRingHom (x₀)
  have at₀ := at_closed_point (E := edge₀) a.table r (rail₀) (rail_X ..) j railEq
    (x₀) σ₀ δ face hδ base
  have zero := along_face (E := edge₀) a.table r (rail₀) (rail_X ..) j railEq (x₀) face
  obtain ⟨ht, actual⟩ := carry.initial at₀ zero
  refine ⟨conn, ray, u, m, s, h, i, j, mark, arms, railEq, at₀, ht, actual, ?_⟩
  intro g leaf
  exact opening_code ((chosen F.G.full).frame a.n m) actual g leaf a.size

/-- Apply both changes at their actual levels. The seed action is the
one carrying the original zero marking to the issued ticket. The lift
on the hot end can be fixed once for all occurrences. -/
theorem OpeningOn.translated_column
    (o : d.OpeningOn (F := F) a p σ₀ r δ hδ raw issued B G)
    {g : w.M.G} (act : w.M.F.push g
      (RoomEndpoint.liftThrough w.M w.U r δ hδ).marking = issued.central.1)
    {n : ℕ} (size : K.len ≤ n) (T : GL I ℤ_[2]) (hot : GL I (ZMod (2 ^ n)))
    (lift : ArithmeticSystem.toDigitRing n T = hot)
    (L : GL I (ZMod (2 ^ a.n))) (A : GL I ℤ_[2])
    (opened : reduceP K B = LevelTorsors.reduce a.size L * reduceP K A) :
    reduceP K (G * B * T⁻¹) =
      LevelTorsors.reduce a.size (a.table.deck.symm g) *
        (LevelTorsors.reduce a.size L * reduceP K A) * LevelTorsors.reduce size hot⁻¹ := by
  have seed : LevelTorsors.reduce a.size (a.table.deck.symm g) = reduceP K G := by
    rw [← o.deck_eq act, MulEquiv.symm_apply_apply]
    exact ArithmeticSystem.toSpool_low a.size G
  have domain : LevelTorsors.reduce size hot = reduceP K T := by
    rw [← lift]
    exact ArithmeticSystem.toSpool_low size T
  rw [map_mul, map_mul, map_inv, seed, opened, map_inv, domain]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts
