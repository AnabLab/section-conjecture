import SectionConjecture.LogBound.JointPlan.Checks
import SectionConjecture.LogBound.Construction.Slots

/-!
# Both registers before selecting quotient rows

Lemma 17.1 (`lem:table`). At each stage retain the
original jets and the common profile of six uncharged means
through the construction of all retractions.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

open Flags DigitBlocks ScalarCopy MeasuredFlags Active Active.Stage Realization Construction
attribute [local instance] Wires.mainA Wires.mainB Wires.arcA Wires.arcB Lifts.finite

variable {F : Bands} {ε : ℝ} {w u v : ℕ → ℕ} {c h d R t : ℕ}
  {U : Ultrafilter (Active.Stage u v c)} {b : Scales.Band} {l : Filter ℕ}

/-- The prescribed points, probes, and ten tests on the very
same sample. Only the common upper tests require ordinary
quotient observations. -/
structure TestsAt (K : Wires F ε h d w) (D : Lifts h d)
    (b : Scales.Band) (U : Ultrafilter (Active.Stage u v c)) (R t : ℕ) (z : D.Sample) where
  X : Points (F.diagram ε K.P).r w u v c
  Y : Points K.a w u v c
  H : Ranks.Hodge h d R
  y : Active.Stage u v c → RankProfiles.Data
  bounded : ∃ B : ℝ, ∀ᶠ q in U.toFilter, ∀ i, y q i ∈ Set.Icc (-B) B
  main : Profile b U y K.b (paired (F.diagram ε K.P).r z X)
  arc : Profile b U y K.e (paired K.a z Y)
  PI : main.Full .lower .PI H (fun k => ((F.diagram ε K.P).r k).U 0)
  equations : Full main .equations H
    (fun k => ((F.diagram ε K.P).r k).U ((F.diagram ε K.P).s + 1))
  pc : Full main .pc H (fun k =>
    let p := F.diagram ε K.P
    (p.r k).present (p.layout k).pc ⊥)
  pcC : main.Full .lower .pcC H (fun k =>
    let p := F.diagram ε K.P
    (p.r k).present (p.layout k).pc (p.r k).c)
  top : Full main .top H (fun k => ((F.diagram ε K.P).r k).full)
  G : arc.Full .lower .G H (fun k => (K.a k).G)
  CX : Scalars main .CX H (fun k => ((F.diagram ε K.P).r k).cx)
  C : Scalars main .C H (fun k => ((F.diagram ε K.P).r k).c)
  CXO : main.Scalars .lower .CXO H (fun k => ((F.diagram ε K.P).r k).cxo)
  CN : arc.Scalars .lower .CN H (fun k => (K.a k).cn)
  probes : Probes (F.diagram ε K.P) z X Y U t (slots z D.x)

variable {K : Wires F ε h d w} {D : Lifts h d}

/-- Assemble the upper tests. All lower tests and the probes
keep their input data. -/
def TestsAt.ranks {z : D.Sample} (a : TestsAt K D b U R t z) :
    RanksAt K D b U R t z :=
  ⟨a.X, a.Y, a.H, a.y, a.bounded, a.main, a.arc, a.PI,
    a.equations.checked, a.pc.checked, a.pcC, a.top.checked, a.G,
    a.CX.checked, a.C.checked, a.CXO, a.CN, a.probes⟩

/-- The same weighted samples are available after passing
to any of the admissible stage ultrafilters. -/
def Tables (K : Wires F ε h d w) (D : Lifts h d)
    (b : Scales.Band) (u v : ℕ → ℕ) (R t : ℕ) (l : Filter ℕ) : Prop :=
  Orders (F.diagram ε K.P).A (F.diagram ε K.P).B w l F.exponent →
  Orders (fun k => (K.a k).A) (fun k => (K.a k).B) w l F.exponent →
  ∀ c : ℕ, 1 ≤ c → ∀ (U : Ultrafilter (Active.Stage u v c))
    (hU : Tendsto Active.Stage.world U.toFilter World.good), indices hU = l → PreservesZero U l →
    ∀ z : D.Sample, D.Good z l → Nonempty (TestsAt K D b U R t z)

/-- The rank calculations of the two registers on one family. -/
theorem Tables.columns (hc : Tables K D b u v R t l) :
    Columns K D b u v R t l := by
  intro hm ha c h U hU he hz z hgood
  exact (hc hm ha c h U hU he hz z hgood).map TestsAt.ranks

end
end SectionConjecture.LogBound.JointPlan
