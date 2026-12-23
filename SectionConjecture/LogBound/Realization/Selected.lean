import SectionConjecture.LogBound.Realization.Registers
import SectionConjecture.LogBound.Realization.Lifts

/-!
# Simultaneous rank and comparison tests on a single list of lifts

Lemma 17.1 (`lem:table`), Theorem 19.1 (`thm:pair5`) and
§23.8. Select the finite list on a prescribed filter. The two
labelled registers and the measurements of their individual
slots must refer to the same points that give the ten rank tests.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.Realization

noncomputable section

open Flags DigitBlocks ScalarCopy MeasuredFlags Active Active.Stage
attribute [local instance] Wires.mainA Wires.mainB Wires.arcA Wires.arcB Lifts.finite

variable {F : Bands} {ε δ : ℝ} {w u v : ℕ → ℕ} {p c h d R t : ℕ}
variable {s : Survey} {r : s.Schedule} {U : Ultrafilter (Stage u v c)}

/-- The local calculations on an assigned list of good slots.
The common and arc points and the six averages are shared
across all the rows. -/
structure OnSlots (K : Wires F ε h d w) (D : Lifts h d)
    (band : Scales.Band) (U : Ultrafilter (Stage u v c)) (R t : ℕ) (z : D.Sample) where
  X : Points (F.diagram ε K.P).r w u v c
  Y : Points K.a w u v c
  H : Ranks.Hodge h d R
  y : Stage u v c → RankProfiles.Data
  rows : RankProfiles.Entries band H U y (F.diagram ε K.P) K.b K.e
    (paired (F.diagram ε K.P).r z X) (paired K.a z Y)
  probes : Probes (F.diagram ε K.P) z X Y U t (slots z D.x)

variable [Fact p.Prime] {g : Calibration r}

/-- Supply both sets of tests at the given time and accuracy.
Order and translation bounds are consequences of the widths.
The comparison is on the original means before selection, for
each positive error tolerance separately. -/
theorem Wires.measurements (K : Wires F ε h d r.scale) (D : Lifts h d)
    (hU : Tendsto Stage.world U.toFilter World.good) (hz : PreservesZero U g.l)
    (sync : indices hU = g.l) (A : g.Amplitudes)
    (hε : 0 < ε) (fit : K.Fits u g.l) (sq : ∀ j, u j = r.scale j ^ 2)
    (reg : D.Regular g.l)
    (geo : Orders (F.diagram ε K.P).A (F.diagram ε K.P).B r.scale g.l F.exponent →
      Orders (fun k => (K.a k).A) (fun k => (K.a k).B) r.scale g.l F.exponent →
      ∀ z : D.Sample, D.Good z g.l → Nonempty (OnSlots K D s.band U R t z))
    (compare : K.Short u g.l → ∀ η : ℝ, 0 < η → ∀ᶠ i in g.l,
      UnitGrid.Later p A δ i (D.target i) η) :
    Nonempty (Measurements p r u v c h d R t (F.common.levels ε) F.exponent δ) := by
  obtain ⟨hb, he, hb', he', hshort⟩ :=
    K.bounds hε fit sq (r.strictMono.tendsto_atTop.mono_left g.large)
  obtain ⟨z, hgood, hread⟩ := reg.choose (p := F.diagram ε K.P) (a := K.a)
    (w := r.scale) (t := t) hU sync hz
  obtain ⟨W⟩ := geo hb' he' z hgood
  obtain ⟨Z, hZ⟩ := hread W.X W.Y W.probes
  exact ⟨{
    U := U
    good := hU
    g := g
    sync := sync
    A := A
    I := F.common.extra
    J := F.common.shared
    L := F.arc.extra
    M := F.arc.shared
    D := F.diagram ε K.P
    a := K.a
    b := K.b
    e := K.e
    P := paired (F.diagram ε K.P).r z W.X
    Q := paired K.a z W.Y
    H := W.H
    y := W.y
    rows := W.rows
    hs := le_rfl
    i := F.common.power
    j := F.arc.power
    hb := sync.symm ▸ hb
    he := sync.symm ▸ he
    hN := le_rfl
    z := Z
    comparison := hZ _ (compare hshort)
  }⟩

end
end SectionConjecture.LogBound.Realization
