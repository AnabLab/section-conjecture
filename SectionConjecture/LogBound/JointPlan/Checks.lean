import SectionConjecture.LogBound.JointPlan.Quotients
import SectionConjecture.LogBound.JointPlan.Markers
import SectionConjecture.LogBound.Construction.Profile

/-!
# The five upper estimates before building retractions

Lemma 17.1 (`lem:table`). The active and dormant
quotients can use different ordinary minors. The marker
condition involves the same matrix of integer coefficients.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology
open RankProfiles RankTests PadCalculus Availability Active Construction

section

variable [M : World] [Arith M] [BandRules M]
  {D E : Type} [DecidableEq D] [Fintype D] [DecidableEq E] [Fintype E]
  {h d R P : ℕ} {k β : ★ ℝ} {Y : Case E} {v : E → ℝ} {f : Matrix E D (★ ℤ)}
  {H : Ranks.Hodge h d R} {a : Row} {x : Data} {J : Band}

/-- On an upper row we know the uncut length and can test
the ordinary quotients and each jet separately. -/
def Input {k : ★ ℝ} (H : Ranks.Hodge h d R) (a : Row) (x : Data)
    (P : ℕ) (β : ★ ℝ) (J : Band)
    (v : E → ℝ) (Y : Case E) (f : Matrix E D (★ ℤ)) : Prop :=
  Wide k (OrientationData.margin P) J ∧
  ∃ s : RankTests.Test k P R v f,
    Side.upper.bounds (s.uncut (st (J.right (sLog k))) (x .eta)) (raw H a x) ∧
    Ordinary (Poly (swell k β)) s.X.F Y.F ((f.map zReal).map cxMap) ∧
    Ordinary (Poly k) s.X.G Y.G ((f.map zReal).map cxMap) ∧
    Reflects s.w v (f.map zReal) ∧
    ∀ i, Detected (effect s i) (charge a (H.costs.jets i))

/-- Supply all three retractions of this row from the tests
on its two flags and the marker cutoffs. -/
theorem Input.check (hk : Huge k) (e : Input (k := k) H a x P β J v Y f) :
    Check (k := k) .upper H a x P β J v Y f := by
  obtain ⟨hw, s, hlen, hf, hg, hr, hj⟩ := e
  exact ⟨hw, s, hlen, ⟨hf.graded, hg.graded, marker_retraction hk s.small s.lowers hr⟩, hj⟩

end

open Groups ScalarCopy Register Ranks Active.Stage MeasuredFlags Flags ScalarCopy.Labels

variable {u v w : ℕ → ℕ} {c R h d : ℕ} {U : Ultrafilter (Active.Stage u v c)}
  {I J : FI} {r : ℕ → Registers}
  [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B]
  {p : Labels (fun j => (r (w j)).f) I J} {P : States r w u v c}
  {H : Ranks.Hodge h d R} {a : RankProfiles.Row}
  {b : Scales.Band} {y : Active.Stage u v c → Data}
  (g : Profile b U y p P)

/-- Upper tests in the full register before taking any left inverse. -/
def Full (a : RankProfiles.Row) (H : Ranks.Hodge h d R)
    (X : Restrictions (fun k => (r k).A)) : Prop :=
  ∃ (D : FI) (e : RankTests.Chart p.left D (along w X)), ∀ᶠ q in U.toFilter,
    ∀ hq : g.keep q,
    let : World := q.world
    let s := g.s q hq
    let _ := s.fi
    let _ := s.fj
    ∃ _ : Finite (columns D).E, ∀ j : Fin s.n,
      let l := s.grids j.val
      Input (k := Active.value u q.i) H a ((g.f q hq).data j) l.P l.β (p.band q.i)
        l.v l.Y (e.fullMap q.i)

/-- Upper tests on the scalar columns only. -/
def Scalars (a : RankProfiles.Row) (H : Ranks.Hodge h d R)
    (X : Restrictions (fun k => (r k).B)) : Prop :=
  ∃ (D : FI) (e : RankTests.Chart p.right D (along w X)), ∀ᶠ q in U.toFilter,
    ∀ hq : g.keep q,
    let : World := q.world
    let s := g.s q hq
    let _ := s.fi
    let _ := s.fj
    ∃ _ : Finite (columns D).E, ∀ j : Fin s.n,
      let l := s.grids j.val
      Input (k := Active.value u q.i) H a ((g.f q hq).data j) l.P l.β (p.band q.i)
        (l.v ∘ Sum.inr) l.X (e.scalarMap q.i)

variable {g}

/-- Take the full-register left inverses at the given stages. -/
theorem Full.checked {X : Restrictions (fun k => (r k).A)}
    (h : Full g a H X) : g.Full .upper a H X := by
  obtain ⟨D, e, he⟩ := h
  refine ⟨D, e, ?_⟩
  filter_upwards [he] with q hq hs
  let : World := q.world
  let s := g.s q hs
  let _ := s.fi
  let _ := s.fj
  obtain ⟨hd, ht⟩ := hq hs
  exact ⟨hd, fun j => Input.check q.scale (ht j)⟩

/-- Take the scalar left inverses with the very same scale. -/
theorem Scalars.checked {X : Restrictions (fun k => (r k).B)}
    (h : Scalars g a H X) : g.Scalars .upper a H X := by
  obtain ⟨D, e, he⟩ := h
  refine ⟨D, e, ?_⟩
  filter_upwards [he] with q hq hs
  let : World := q.world
  let s := g.s q hs
  let _ := s.fi
  let _ := s.fj
  obtain ⟨hd, ht⟩ := hq hs
  exact ⟨hd, fun j => Input.check q.scale (ht j)⟩

end
end SectionConjecture.LogBound.JointPlan
