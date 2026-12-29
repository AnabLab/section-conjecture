import SectionConjecture.LogBound.TraceCharts.ExactReference
import SectionConjecture.LogBound.TraceCharts.FixedCoordinate

/-!
# Issue the H instruction on the prescribed room points

Trmark 197–211 and 309–315. Use the embedding of the geometric mark
to fix the joint ticket before selecting the hot slots. Once the slots
have been registered, this ticket restores every vertex frame. The rule
acting on the ordered lists stays the one of the registered diagram.
-/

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

local notation "spread" => AtSpread.jointSpread a F levels e₀ he₀
local notation "tower" => AtOrder.joint a F levels e₀ he₀

section

variable (origin : Sol C.P.zeroPoint (C.P.Cover B.ring))
    (embedding : k →+* qbar) (σ₀ : qbar →+* ℂ) (hσ : σ₀.comp embedding = σ)
    (t : Sol (markAtFibre a F levels origin) (AtSpread.T a F levels e₀ he₀))

variable (a F levels e₀ he₀) in
/-- The reference at the specified embedding, independent of the diagram. -/
def markedReference : Sol (embedding.comp origin.toRingHom) (tower) :=
  (lift_at_mark (a := a) (F := F) (levels := levels) (e₀ := e₀) (he₀ := he₀)
    origin embedding σ₀ hσ t).choose

/-- Evaluation gives the original tuple, before restricting to a room. -/
theorem markedReference_point :
    (σ₀.comp (markedReference a F levels e₀ he₀ origin embedding σ₀ hσ t).toRingHom).comp
      (spread).φ = t.toRingHom :=
  (lift_at_mark (a := a) (F := F) (levels := levels) (e₀ := e₀) (he₀ := he₀)
    origin embedding σ₀ hσ t).choose_spec.1

/-- This reading applies also to an incidence built from this ticket. -/
theorem markedReference_read (α : SpreadIncidence (spread)) :
    α.inc.read (markedReference a F levels e₀ he₀ origin embedding σ₀ hσ t).toRingHom =
      RoomPoints.coordAt α.inc.base α.inc.coord (t.toRingHom.comp α.θ) :=
  (lift_at_mark (a := a) (F := F) (levels := levels) (e₀ := e₀) (he₀ := he₀)
    origin embedding σ₀ hσ t).choose_spec.2 α

end

namespace RegisteredFrames

variable (p : a.RegisteredFrames F levels e₀ he₀)
    (σ₀ : qbar →+* ℂ) (hσ : σ₀.comp p.embedding = σ)

/-- All three classes of readings use the same lifted tuple. -/
theorem read_marked (i : p.code.Index) :
    (p.code.inc i).inc.read (markedReference a F levels e₀ he₀
      p.origin p.embedding σ₀ hσ p.geometric).toRingHom =
      p.code.targets p.matrix p.hot p.single i :=
  (markedReference_read p.origin p.embedding σ₀ hσ p.geometric (p.code.inc i)).trans (p.read i)

/-- Issue the same rule with the ticket fixed before selecting the slots. -/
def markedInstruction : p.code.Instruction p.fibre p.geometric.toRingHom p.matrix where
  ref := markedReference a F levels e₀ he₀ p.origin p.embedding σ₀ hσ p.geometric
  read i := markedReference_read p.origin p.embedding σ₀ hσ p.geometric (p.code.inc i)
  registered f := p.read_marked σ₀ hσ (.inl f)
  rule := p.instruction.rule
  normalized u i := (p.normalized u i).trans (p.read_marked σ₀ hσ i).symm
  prepared := p.instruction.prepared

theorem markedInstruction_rule : (p.markedInstruction σ₀ hσ).rule = p.instruction.rule := rfl

theorem markedInstruction_ref :
    (p.markedInstruction σ₀ hσ).ref =
      markedReference a F levels e₀ he₀ p.origin p.embedding σ₀ hσ p.geometric := rfl

/-- At each vertex, the instruction recovers the originally chosen sheet. -/
theorem markedInstruction_frame (v : Σ i, J i) :
    (σ₀.comp (p.markedInstruction σ₀ hσ).ref.toRingHom).comp
      (a.roomMap F levels e₀ he₀ v) = (p.vertex v).toRingHom :=
  (frame_at_mark (markedReference_point p.origin p.embedding σ₀ hσ p.geometric) v).trans
    (p.frame v)

variable {p} in
/-- The registered value is unchanged when we fix the individual room points. -/
theorem HasReading.at_marked {α : a.ReadIncidence F levels e₀ he₀} {x : α.Value}
    (h : p.HasReading α x) :
    α.read (p.markedInstruction σ₀ hσ).ref.toRingHom = x := by
  obtain ⟨i, rfl, eq⟩ := h
  exact (p.read_marked σ₀ hσ i).trans (eq_of_heq eq)

end RegisteredFrames
end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
