import SectionConjecture.LogBound.Construction.Columns
import SectionConjecture.LogBound.RankProfiles.Local

/-!
# One batch for the two lists of a register

Lemma 17.1 (`lem:table`). The integral charts of the individual
rows can differ. The probability weights, labels, profile entries
and active lengths are fixed before examining any row.
-/

namespace SectionConjecture.LogBound.Construction

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

open Groups ScalarCopy Register Ranks RankTests
open Active Stage MeasuredFlags Flags ScalarCopy.Labels
open RankProfiles (Data)

variable {u v w : ℕ → ℕ} {c R h d : ℕ} {U : Ultrafilter (Stage u v c)}
variable {I J : FI} {r : ℕ → Registers}
variable [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B]
variable {p : Labels (fun j => (r (w j)).f) I J} {P : States r w u v c}
variable {H : Ranks.Hodge h d R} {side : Side} {a : RankProfiles.Row}
variable {b : Scales.Band} {y : Stage u v c → Data}

/-- One choice of grids, weighted samples and uncharged lengths
for a register. Every row on both lists uses this same choice. -/
structure Profile (b : Scales.Band) (U : Ultrafilter (Stage u v c)) (y : Stage u v c → Data)
    (p : Labels (fun j => (r (w j)).f) I J) (P : States r w u v c) where
  keep : Stage u v c → Prop
  selected : ∀ᶠ q in U.toFilter, keep q
  s : ∀ q, keep q → p.Batch (M := q.world) u q.i c
  f : ∀ q hq, RankProfiles.Batch (M := q.world) b (s q hq) (y q)
  same : ∀ (q : Stage u v c) hq, let : World := q.world; piece P q = (s q hq).bundle

namespace Profile

variable (g : Profile b U y p P)

/-- The full-register tests before the net length calculation. -/
def Full (side : Side) (a : RankProfiles.Row) (H : Ranks.Hodge h d R)
    (X : Restrictions (fun k => (r k).A)) : Prop :=
  ∃ (D : FI) (e : RankTests.Chart p.left D (along w X)), ∀ᶠ q in U.toFilter,
    ∀ hq : g.keep q,
    let : World := q.world
    let s := g.s q hq
    let _ := s.fi
    let _ := s.fj
    ∃ _ : Finite (columns D).E, ∀ j : Fin s.n,
      let l := s.grids j.val
      Check (k := Active.value u q.i) side H a ((g.f q hq).data j) l.P l.β (p.band q.i)
        l.v l.Y (e.fullMap q.i)

/-- Charge the full-register row at the actual active lengths. -/
theorem Full.result {g : Profile b U y p P} {X : Restrictions (fun k => (r k).A)}
    (hc : g.Full side a H X) : RankProfiles.First side a b H U y p P X := by
  obtain ⟨D, e, he⟩ := hc
  refine ⟨D, e, ?_⟩
  filter_upwards [g.selected, he] with q hq h
  let : World := q.world
  let s := g.s q hq
  let _ := s.fi
  let _ := s.fj
  let f := g.f q hq
  obtain ⟨hd, ht⟩ := h hq
  refine ⟨hd, s, f, g.same q hq, fun j => ?_⟩
  apply (ht j).checked (f.active j)
  rw [f.active]
  exact (floor_pos b).le.trans (length_mem _ (f.retained j) (s.grids j.val).generic).1

/-- The scalar tests before the net length calculation. -/
def Scalars (side : Side) (a : RankProfiles.Row) (H : Ranks.Hodge h d R)
    (X : Restrictions (fun k => (r k).B)) : Prop :=
  ∃ (D : FI) (e : RankTests.Chart p.right D (along w X)), ∀ᶠ q in U.toFilter,
    ∀ hq : g.keep q,
    let : World := q.world
    let s := g.s q hq
    let _ := s.fi
    let _ := s.fj
    ∃ _ : Finite (columns D).E, ∀ j : Fin s.n,
      let l := s.grids j.val
      Check (k := Active.value u q.i) side H a ((g.f q hq).data j) l.P l.β (p.band q.i)
        (l.v ∘ Sum.inr) l.X (e.scalarMap q.i)

/-- Charge the scalar row at the actual active lengths. -/
theorem Scalars.result {g : Profile b U y p P} {X : Restrictions (fun k => (r k).B)}
    (hc : g.Scalars side a H X) : RankProfiles.Second side a b H U y p P X := by
  obtain ⟨D, e, he⟩ := hc
  refine ⟨D, e, ?_⟩
  filter_upwards [g.selected, he] with q hq h
  let : World := q.world
  let s := g.s q hq
  let _ := s.fi
  let _ := s.fj
  let f := g.f q hq
  obtain ⟨hd, ht⟩ := h hq
  refine ⟨hd, s, f, g.same q hq, fun j => ?_⟩
  apply (ht j).checked (f.active j)
  rw [f.active]
  exact (floor_pos b).le.trans (length_mem _ (f.retained j) (s.grids j.val).generic).1

end Profile


end
end SectionConjecture.LogBound.Construction
