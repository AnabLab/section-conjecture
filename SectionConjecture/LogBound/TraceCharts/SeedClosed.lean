import SectionConjecture.LogBound.TraceCharts.SeedCusp
import SectionConjecture.LogBound.TraceCharts.SeedChoice

/-!
# The closed reading of the selected seed ticket

Trmark 197–212. Fix the room comparison on the whole central fibre
and restrict each initial marking to its own sheet. The restriction
retains the coordinates used by the issued chart.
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


/-- In cusp coordinates the initial marking of the actual route is
the lift of the chosen point with the original values on every room
function. The ring equivalence is fixed before choosing the sheet. -/
theorem sampled_closed (hj : R.M.centre j = R.M.cusp) :
    ∃ (r₀ : Room (C := R.M.line) R.M.cusp (R.seedLevel F b) e)
      (f : r₀.E ≃+* (r).E), FullRoom r₀ ∧
      ∀ δ : Sol χ (R.seedSheet he j), ∃ (v : r₀.E →+* qbar) (hv : r₀.Over (M₀).q v),
        (R.seedRoomChoice he j h₀ hb χ δ).sample.1 =
          (RoomEndpoint.liftThrough M₀ U₀ r₀ v hv).marking ∧
        ∀ x, v x = δ (R.seedRes he j (f x)) := by
  obtain ⟨r₀, sep, change, f, full, read⟩ := R.sampled_cusp he j h₀ hb χ hj
  refine ⟨r₀, f, full, fun δ => ?_⟩
  let v := (change δ).toRingHom.comp (res r₀ sep)
  have hv : r₀.Over (M₀).q v := over_res r₀ sep (change δ)
  refine ⟨v, hv, ((read δ).1 (χ.comp R.coverBase) 0).symm, fun x => ?_⟩
  exact (RoomEndpoint.constantCoeff_liftThrough M₀ U₀ r₀ v hv x).symm.trans ((read δ).2 x)

end SeedLine
end SectionConjecture.LogBound.TraceCharts
