import SectionConjecture.LogBound.TraceCharts.MarkArrows
import SectionConjecture.LogBound.TraceCharts.HotOpening
import SectionConjecture.LogBound.TraceCharts.DockMatrix
import SectionConjecture.LogBound.SeedEstimates.OpeningCode
import SectionConjecture.LogBound.TraceCharts.MarkedInstruction
import SectionConjecture.LogBound.SeedEstimates.TicketFrames

/-! # The opening read at the registered H ticket -/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry
open OAI.NumberTheory.Transcendence.OverPoint

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} {a : SeedLines C}
  {F : ∀ t, SeedFrames (a.line t).cage.W}
  [Fintype S] {levels : S → ℕ}
  {e₀ : ℕ+} {he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val}
  [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [Nontrivial (C.P.Cover B.ring)]

/-- Compare an issued reading with that at the common marked ticket. -/
theorem RegisteredFrames.HasReading.to_marked
    {p : a.RegisteredFrames F levels e₀ he₀}
    (σ₀ : qbar →+* ℂ) (hσ : σ₀.comp p.embedding = σ)
    {α : a.ReadIncidence F levels e₀ he₀} {x : α.Value} (h : p.HasReading α x)
    (u : AtOrder.joint a F levels e₀ he₀ →+* qbar) :
    α.act (p.instruction.rule.shift.raw u) (α.read u) =
      α.read (p.markedInstruction σ₀ hσ).ref.toRingHom :=
  (h.change u).trans (h.at_marked σ₀ hσ).symm

open Matrix OAI.AlgebraicGeometry.ZilberPink Transport Transport.PeriodCalibration
open OAI.NumberTheory.Transcendence.Groups MarkedSystems
open SeedEstimates.RootedSweep SeedEstimates.CircleSeed.GeometricTree
open HodgeBounds.DiagramBounds
open scoped Grid Alphabet

attribute [local instance] SeedEstimates.CircleSeed.GeometricTree.Ordinary.SectionPorts.hotDigit

variable [Tangent.Current] {v₁ v₂ : Σ t, J t} {K₁ : Region}
  {d : a.DisplayedHot F levels e₀ he₀ v₁ v₂ K₁.len}

set_option maxHeartbeats 400000 in
/-- Restore the prefix on the original marked sheet, at the precision
of the issued page. The prefix multiplies on the right. -/
theorem HotOpening.restore (o : HotOpening d) :
    let A := d.Fc.A.tr o.so.prefix
    reduceP K₁ o.B₀ = LevelTorsors.reduce d.hK
      (ArithmeticSystem.toDigitRing d.tp.n (o.B₀ * A⁻¹)) * reduceP K₁ A := by
  obtain ⟨_, eq⟩ := o.initial
  exact RoomCap.opening_code (K := K₁) _ eq _ eq d.hK

variable (p : a.RegisteredFrames F levels e₀ he₀)
  (σ₀ : qbar →+* ℂ) (hσ : σ₀.comp p.embedding = σ)
  (T : GL (F v₁.1).I ℤ_[2])

set_option maxHeartbeats 400000 in
/-- One listed hot edge. Its two endpoints, the raw opening, and the
projection to the original sheet all belong to this one joint reference.
The hot dock acts before the opening and the seed rows are reindexed. -/
def RegisteredFrames.OpensAt {i : FI} (arrow : OpeningFrames K₁ i) (o : HotOpening d) : Prop :=
  d.ticket = (p.markedInstruction σ₀ hσ).ref.toRingHom ∧
  d.σ₀ = σ₀ ∧
  RoomFramed a F levels e₀ he₀ v₁ d.hc (p.vertex v₁).toRingHom d.s₁
    (GeneralLinearGroup.map (PadicInt.toZModPow _) T) ∧
  p.HasReading o.slot.val.inc (openingMatrix o.B₀ (Equiv.cast o.ix) K₁.len *
    (LevelTorsors.reduce d.le₁ (GeneralLinearGroup.map (PadicInt.toZModPow _) T)).val) ∧
  HEq arrow.arrow (reduceP K₁ (o.B₀ * T))

variable {p σ₀ hσ T}

set_option maxHeartbeats 400000 in
/-- The registered arrow in the coordinates used by the issued pattern. -/
theorem RegisteredFrames.OpensAt.arrow_eq {i : FI} {arrow : OpeningFrames K₁ i}
    {o : HotOpening d} (h : p.OpensAt σ₀ hσ T arrow o) :
    let A := d.Fc.A.tr o.so.prefix
    HEq arrow.arrow (LevelTorsors.reduce d.hK
      (ArithmeticSystem.toDigitRing d.tp.n (o.B₀ * A⁻¹)) * reduceP K₁ A * reduceP K₁ T) :=
  h.2.2.2.2.trans (heq_of_eq ((map_mul (reduceP K₁) o.B₀ T).trans
    (congrArg (· * reduceP K₁ T) o.restore)))

set_option maxHeartbeats 400000 in
/-- Compare at the actual joint point. The change acts on the two ends
of one registered incidence, even if a transport path was needed. -/
theorem RegisteredFrames.OpensAt.changed {i : FI} {arrow : OpeningFrames K₁ i}
    {o : HotOpening d} (h : p.OpensAt σ₀ hσ T arrow o)
    (u : AtOrder.joint a F levels e₀ he₀ →+* qbar) :
    o.slot.val.inc.act (p.instruction.rule.shift.raw u) (o.slot.val.inc.read u) =
      openingMatrix o.B₀ (Equiv.cast o.ix) K₁.len *
        (LevelTorsors.reduce d.le₁ (GeneralLinearGroup.map (PadicInt.toZModPow _) T)).val :=
  h.2.2.2.1.change u

end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
