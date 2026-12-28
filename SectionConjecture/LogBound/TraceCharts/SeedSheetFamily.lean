import SectionConjecture.LogBound.TraceCharts.SheetFamily
import SectionConjecture.LogBound.TraceCharts.SeedTransport

/-!
# The full marking graph as a family of sheets

Trmark 188–219. The index retains every seed and every vertex on its own line.
The order is prescribed before choosing the levels.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}


open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport


namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

local notation "N₁" => C.P.Cover B.ring

/-- All sheets on the original translated cover, with the condition that a
change of constants must fix the base of each seed. -/
def sheets : SheetFamily N₁ where
  Index := Σ i, J i
  sheet := AtOrder.sheet a F levels e₀ he₀
  degree t := let room := AtOrder.room a F levels e₀ he₀ t
              Module.finrank room.D room.E
  card t χ := AtOrder.sheet_card a F levels e₀ he₀ t χ
  fixed j := ∀ i, j.toRingHom.comp (a.coverBase i) = a.coverBase i
  same := a.SameReadings F levels e₀ he₀

theorem sheets_lifts : (a.sheets F levels e₀ he₀).Lifts :=
  a.transport_levels F levels e₀ he₀

theorem sheets_count (w : ℕ) :
    (a.sheets F levels e₀ he₀).count (C := C) w = AtOrder.sheetCount a F levels e₀ he₀ w := rfl

open Trace TraceRows

theorem sheets_graph [FiniteDimensional K L] {g : ℕ} {Λ : Trace.Basis g} {Z : Set (Space g)}
    (ev : Evaluation C Λ Z) {x : Space g} (hx : x ∈ Z) (w : ℕ) :
    (a.sheets F levels e₀ he₀).graph ev hx w = AtOrder.graph a F levels e₀ he₀ ev hx w := rfl

end SeedLines
end SectionConjecture.LogBound.TraceCharts
