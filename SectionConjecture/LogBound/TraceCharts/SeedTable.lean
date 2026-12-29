import SectionConjecture.LogBound.TraceCharts.SeedRooms
import SectionConjecture.LogBound.MarkedCharts.TableLevel

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace SeedLine

variable {c₀ : T} (R : SeedLine C p q P Q c₀)
variable [IsAlgClosed k] [IsDomain T] (F : SeedFrames R.cage.W)
variable {F} {b : ℕ} {e : ℕ+} (he : Nat.card (GL F.I (ZMod (2 ^ b))) ∣ e.val)
variable {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b)

/-- Use the actual seed marking at the common root order, with unchanged
base, punctured line, frame algebra and full deck coordinates. -/
theorem seed_table (u : R.M.D.R →+* qbar) :
    ∃ a : TableLevel (R.seedMarked he h₀ hb u) R.M.line (R.seedLevel F b),
      (∀ r, a.base r = r) ∧ (∀ r, a.line r = r) ∧
      (∀ r, a.read r = r) ∧ (∀ g, a.deck g = g) := by
  refine ⟨{
    base := RingEquiv.refl _
    line := RingHom.id _
    line_base _ := rfl
    coord := rfl
    read := RingEquiv.refl _
    on_line := rfl
    deck := MulEquiv.refl _
    push _ _ := rfl }, ?_, ?_, ?_, ?_⟩ <;> intro _ <;> rfl

end SeedLine
end SectionConjecture.LogBound.TraceCharts
