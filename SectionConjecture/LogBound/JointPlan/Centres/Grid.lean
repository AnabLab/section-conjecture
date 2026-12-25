import SectionConjecture.LogBound.JointPlan.Centres.Frame

/-!
# Reading central flags on the grids of a profile

Lemma 17.1 (`lem:table`). Read the ordinary flags, markers and
uncharged lengths of the selected lift on its own grid. The
paired register then uses the sublist of this very same grid.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice FlagInterpolation PadCalculus Availability
open scoped Alphabet
open Filter Topology
open ScalarCopy ScalarCopy.Labels Active Active.Stage Realization Construction

variable {S : MarkedWires.Shape} {w u v : ℕ → ℕ} {h d R t c : ℕ}
  {width ε : ℝ} {b : Scales.Band} {U : Ultrafilter (Active.Stage u v c)}

section
variable {A B : ℕ → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
  {f : ∀ i, B i →+ A i} {p : Labels f S.extra S.shared}
  [M : World] [Arith M] [BandRules M] {i : ★ ℕ}
  [Finite (columns S.extra).E] [Finite (columns S.shared).E]

/-- At the actual internal index, take both flags and the marker
vector on the original columns. The scale of each marker is
already specified by the grid's `Markers` condition. -/
structure OnGrid (a : ℕ → Display S) (g : p.Full u i c) (x : RankProfiles.Data) : Prop where
  active : g.Y.F = asFlt ℂ _ ✧((a i).active)
  dormant : g.Y.G = asFlt ℂ _ ✧((a i).dormant)
  marker : ∀ j, g.v j = st (asVec ℝ _ ✧((a i).marker) j)
  room : (p.band i).Holds (sLog (Active.value u i)) (OrientationData.margin g.P)
  activeCost : Poly (swell (Active.value u i) g.β) (sample (fun n => (a n).activeBound) i)
  dormantCost : Poly (Active.value u i) (sample (fun n => (a n).dormantBound) i)
  /-- The uncharged lengths at the right end of the band and at `x .eta`. Both numbers are chosen
  after the world, so they enter as internal numbers, through `realEmbed`: a constant sequence
  `fun _ => r` need not have the value `r` at `i` when `r` is chosen after the world. -/
  lengths : ∀ j, x j = st ✧((a i).lengths
    ⬡(realEmbed (st ((p.band i).right (sLog (Active.value u i))))) ⬡(realEmbed (x .eta)) j)
end

open Flags MeasuredFlags
variable {r : ℕ → Registers}
  [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B]
  {p : Labels (fun i => (r (w i)).f) S.extra S.shared}
  {Γ : ℕ → Type} {n : ℕ}
  {X : Points r w u v c} {y : Active.Stage u v c → RankProfiles.Data}

/-- Take the ordinary flags at the label in the very same slot of
the weighted sample, including the zero-weight slots. The profile's
`same` field already identifies its bundle with the paired points. -/
def OnProfile (a : ∀ i, Γ i → Display S) (z : ∀ i, WeightedSample (Γ i) n)
    (g : Profile b U y p (paired r z X)) : Prop :=
  ∀ᶠ q in U.toFilter, ∀ hq : g.keep q,
    let : World := q.world
    let s := g.s q hq
    let _ := s.fi
    let _ := s.fj
    ∃ hn : s.n = n, ∀ j : Fin s.n,
      OnGrid (fun i => a i ((z i).index (Fin.cast hn j))) (s.grids j.val) ((g.f q hq).data j)

end
end SectionConjecture.LogBound.JointPlan.Centres
