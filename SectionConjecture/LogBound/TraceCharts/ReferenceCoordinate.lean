import SectionConjecture.LogBound.TraceCharts.RegisteredReference

/-! Transfer an incidence of the displayed plan through the registered diagram. -/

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

namespace RegisteredFrames

variable (p : a.RegisteredFrames F levels e₀ he₀)
    (α : a.ReadIncidence F levels e₀ he₀) (x : α.Value)

/-- A coordinate of the actual diagram with its prescribed value. Both
equalities use one index, including when a vertex occurs several times. -/
def HasReading : Prop :=
  ∃ i : p.code.Index, (p.code.inc i).inc = α ∧
    HEq (p.code.targets p.matrix p.hot p.single i) x

variable {p α x}

/-- The original ticket, before applying the instruction, reads this
coordinate in the registered frames. -/
theorem HasReading.raw (h : p.HasReading α x) :
    α.read p.instruction.ref.toRingHom = x := by
  obtain ⟨i, rfl, eq⟩ := h
  exact (p.at_reference i).trans (eq_of_heq eq)

/-- The very same coordinate on the changed ticket. -/
theorem HasReading.change (h : p.HasReading α x)
    (u : AtOrder.joint a F levels e₀ he₀ →+* qbar) :
    α.act (p.instruction.rule.shift.raw u) (α.read u) = x := by
  obtain ⟨i, rfl, eq⟩ := h
  exact (p.normalized u i).trans (eq_of_heq eq)

end RegisteredFrames
end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
