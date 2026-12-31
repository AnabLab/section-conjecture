import SectionConjecture.LogBound.TraceCharts.RegisteredReference

/-!
# Select the ticket before making the hot slots

A hot slot uses the original sheet of its ticket. Transport the joint
tuple once for every possible incidence, then specialize the result to
the slots which were built from the chosen ticket. The actual instruction
on the ordered lists is unchanged.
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

variable (a F levels e₀ he₀) in
/-- The ticket depends only on the algebraic base and the geometric
tuple. In particular the diagram may be defined using this projection. -/
def fixedReference (x : C.P.Cover B.ring →+* qbar) (t : (spread).T →+* ℂ) :
    Sol x (tower) :=
  (lift_reference (a := a) (F := F) (levels := levels) (e₀ := e₀) (he₀ := he₀) x t).choose

/-- This comparison also applies to an incidence constructed from the
ticket itself. The two ends use the same projection to the desk. -/
theorem fixedReference_read (x : C.P.Cover B.ring →+* qbar) (t : (spread).T →+* ℂ)
    (α : SpreadIncidence (spread)) :
    α.inc.read (fixedReference a F levels e₀ he₀ x t).toRingHom =
      RoomPoints.coordAt α.inc.base α.inc.coord (t.comp α.θ) :=
  (lift_reference (a := a) (F := F) (levels := levels) (e₀ := e₀) (he₀ := he₀) x t).choose_spec α

namespace RegisteredFrames

variable (p : a.RegisteredFrames F levels e₀ he₀)

/-- All three kinds of readings use the ticket of the original tuple. -/
theorem read_fixed (i : p.code.Index) :
    (p.code.inc i).inc.read (fixedReference a F levels e₀ he₀
      p.fibre p.geometric.toRingHom).toRingHom =
      p.code.targets p.matrix p.hot p.single i :=
  (fixedReference_read p.fibre p.geometric.toRingHom (p.code.inc i)).trans (p.read i)

/-- Keep the instruction used to issue the rows and use the specified
reference everywhere, including the hot and single-frame clauses. -/
def fixedInstruction : p.code.Instruction p.fibre p.geometric.toRingHom p.matrix where
  ref := fixedReference a F levels e₀ he₀ p.fibre p.geometric.toRingHom
  read i := fixedReference_read p.fibre p.geometric.toRingHom (p.code.inc i)
  registered f := p.read_fixed (.inl f)
  rule := p.instruction.rule
  normalized u i := (p.normalized u i).trans (p.read_fixed i).symm
  prepared := p.instruction.prepared

theorem fixedInstruction_rule : p.fixedInstruction.rule = p.instruction.rule := rfl

theorem fixedInstruction_ref :
    p.fixedInstruction.ref =
      fixedReference a F levels e₀ he₀ p.fibre p.geometric.toRingHom := rfl

end RegisteredFrames
end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
