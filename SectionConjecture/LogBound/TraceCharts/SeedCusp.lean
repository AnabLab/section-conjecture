import SectionConjecture.LogBound.TraceCharts.SeedLists
import SectionConjecture.LogBound.SeedEstimates.CuspVertex

/-!
# The sampled cusp at the common order

Trmark 189–219, 397–425. Use the previously fixed order, even when
the selected levels would allow a smaller one. The change of indices
on the whole fibre precedes all selections of sheets.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock
open VolumeComparison Puiseux MovingGates
open scoped Classical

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

variable [IsAlgClosed k] [IsDomain T]
  {c₀ : T} (R : SeedLine C p q P Q c₀)
  {F : SeedFrames R.cage.W} {b : ℕ} {e : ℕ+} (he : Nat.card (GL F.I (ZMod (2 ^ b))) ∣ e.val)
  (j : J) {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b) (χ : C.P.Cover B.ring →+* qbar)

local notation "r" => R.seedRoom he j
local notation "sepV" => R.seedClear F b j

local notation "S₀" => R.M.D.bottom R.M.line R.M.cusp (F.level b₀)
local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (F.level b₀)

open MarkedCharts.MarkedChart.RoomLift SheetAlgebras
local notation "M₀" => R.seedMarked he h₀ hb (χ.comp R.coverBase)

/-- The entire sampled fibre at a cusp, before selecting a sheet, in
the notation of the wire. Its order is the fixed common order. -/
theorem sampled_cusp (hj : R.M.centre j = R.M.cusp) :
    ∃ (r₀ : Room (C := R.M.line) R.M.cusp (R.seedLevel F b) e)
      (sep : ClearOver R.M.line R.M.cusp R.coverBase)
      (change : Sol χ (R.seedSheet he j) ≃ Sol χ (Sheet (base := R.coverBase) r₀ sep))
      (f : r₀.E ≃+* (r).E),
      FullRoom r₀ ∧ ∀ δ : Sol χ (R.seedSheet he j),
        let L := fromSheet U₀ M₀ r₀ sep (change δ) (χ := χ) rfl
        (∀ q₀ i, L.marking = (R.seedSampledList he j h₀ hb χ q₀).γ δ i) ∧
        ∀ x : r₀.E, MvPowerSeries.constantCoeff (L.δ x) = δ (R.seedRes he j (f x)) := by
  have heq : R.seedOrder e j = (M₀).e := by
    simp only [seedOrder, hj, ite_true]
    rfl
  obtain ⟨r₀, sep, change, f, full, read⟩ :=
    on_cusp U₀ M₀ (clear_comp sepV χ) (R.seedPitch he j)
      r sepV (χ := χ) rfl hj heq R.cusp_mem (R.seedRoom_full he j)
  exact ⟨r₀, sep, change, f, full, fun δ => ⟨fun _ _ => (read δ).1, (read δ).2⟩⟩

end SeedLine
end SectionConjecture.LogBound.TraceCharts
