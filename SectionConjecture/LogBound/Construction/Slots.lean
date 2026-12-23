import SectionConjecture.LogBound.Construction.Profile
import SectionConjecture.LogBound.Realization.Schedule

/-!
# The measured points used in the ten tests

Lemma 17.1 (`lem:table`). Each ambient register and its scalar
subregister are tested on a single weighted batch. The two batches
have identical stage means. All reference probes use the same
representatives as these tests.
-/

namespace SectionConjecture.LogBound.Construction

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

open Flags DigitBlocks ScalarCopy MeasuredFlags Active Active.Stage Realization
attribute [local instance] Wires.mainA Wires.mainB Wires.arcA Wires.arcB Lifts.finite

variable {F : Bands} {ε : ℝ} {w u v : ℕ → ℕ} {c h d R t : ℕ}
  {U : Ultrafilter (Stage u v c)} {b : Scales.Band} {l : Filter ℕ}

/-- Both batches and all their individual minor and jet tests.
The arc receives the two lower rows G and CN. -/
structure RanksAt (K : Wires F ε h d w) (D : Lifts h d)
    (b : Scales.Band) (U : Ultrafilter (Stage u v c)) (R t : ℕ) (z : D.Sample) where
  X : Points (F.diagram ε K.P).r w u v c
  Y : Points K.a w u v c
  H : Ranks.Hodge h d R
  y : Stage u v c → RankProfiles.Data
  bounded : ∃ B : ℝ, ∀ᶠ q in U.toFilter, ∀ i, y q i ∈ Set.Icc (-B) B
  main : Profile b U y K.b (paired (F.diagram ε K.P).r z X)
  arc : Profile b U y K.e (paired K.a z Y)
  PI : main.Full .lower .PI H (fun k => ((F.diagram ε K.P).r k).U 0)
  equations : main.Full .upper .equations H
    (fun k => ((F.diagram ε K.P).r k).U ((F.diagram ε K.P).s + 1))
  pc : main.Full .upper .pc H (fun k =>
    let p := F.diagram ε K.P
    (p.r k).present (p.layout k).pc ⊥)
  pcC : main.Full .lower .pcC H (fun k =>
    let p := F.diagram ε K.P
    (p.r k).present (p.layout k).pc (p.r k).c)
  top : main.Full .upper .top H (fun k => ((F.diagram ε K.P).r k).full)
  G : arc.Full .lower .G H (fun k => (K.a k).G)
  CX : main.Scalars .upper .CX H (fun k => ((F.diagram ε K.P).r k).cx)
  C : main.Scalars .upper .C H (fun k => ((F.diagram ε K.P).r k).c)
  CXO : main.Scalars .lower .CXO H (fun k => ((F.diagram ε K.P).r k).cxo)
  CN : arc.Scalars .lower .CN H (fun k => (K.a k).cn)
  probes : Probes (F.diagram ε K.P) z X Y U t (slots z D.x)

variable {K : Wires F ε h d w} {D : Lifts h d}

/-- Charge the chosen columns and preserve all slot readings. -/
theorem RanksAt.onSlots {z : D.Sample} (a : RanksAt K D b U R t z) :
    Nonempty (OnSlots K D b U R t z) :=
  ⟨a.X, a.Y, a.H, a.y, ⟨a.bounded, a.PI.result, a.equations.result, a.pc.result,
    a.pcC.result, a.top.result, a.G.result, a.CX.result, a.C.result, a.CXO.result,
    a.CN.result⟩, a.probes⟩

/-- The pointwise inputs to §17 for every sample on the retained
filter. The selected sample may depend on the outer ultrafilter. -/
def Columns (K : Wires F ε h d w) (D : Lifts h d)
    (b : Scales.Band) (u v : ℕ → ℕ) (R t : ℕ) (l : Filter ℕ) : Prop :=
  Orders (F.diagram ε K.P).A (F.diagram ε K.P).B w l F.exponent →
  Orders (fun k => (K.a k).A) (fun k => (K.a k).B) w l F.exponent →
  ∀ c : ℕ, 1 ≤ c → ∀ (U : Ultrafilter (Stage u v c))
    (hU : Tendsto Stage.world U.toFilter World.good), indices hU = l → PreservesZero U l →
    ∀ z : D.Sample, D.Good z l → Nonempty (RanksAt K D b U R t z)

/-- Apply the rank calculation without changing the selected list. -/
theorem Columns.geometry (hc : Columns K D b u v R t l) :
    GeometricTests K D b u v R t l := by
  intro hm ha c h U hU he hz z hgood
  obtain ⟨w⟩ := hc hm ha c h U hU he hz z hgood
  exact w.onSlots


end
end SectionConjecture.LogBound.Construction
