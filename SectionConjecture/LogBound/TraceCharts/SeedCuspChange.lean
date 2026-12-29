import SectionConjecture.LogBound.TraceCharts.CuspChange
import SectionConjecture.LogBound.TraceCharts.SeedChoice

/-!
# Both rings and the same original sheet at the zero vertex

Trmark 189–211. Apply the cusp comparison to the seed and level
of the ledger. The common change carries the full frame action.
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

local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (F.level b₀)

open MarkedCharts.MarkedChart.RoomLift SheetAlgebras
local notation "M₀" => R.seedMarked he h₀ hb (χ.comp R.coverBase)

set_option maxHeartbeats 400000 in
/-- The base identification is over the entire polynomial ring.
Every sheet uses the same isomorphisms and the same deck coordinates. -/
theorem change_at_cusp (hj : R.M.centre j = R.M.cusp) :
    ∃ (r₀ : Room (C := R.M.line) R.M.cusp (R.seedLevel F b) e)
      (full : FullRoom r₀) (φ : r₀.E ≃+* (r).E) (φD : r₀.D ≃+* (r).D),
      φ.toRingHom.comp (algebraMap r₀.D r₀.E) =
        (algebraMap (r).D (r).E).comp φD.toRingHom ∧
      φD.toRingHom.comp (algebraMap (Polynomial R.M.D.R) r₀.D) =
        algebraMap (Polynomial R.M.D.R) (r).D ∧
      (∀ Q, φ.toRingHom.comp ((full.deck Q).choose : r₀.E →ₐ[r₀.D] r₀.E).toRingHom =
        (((R.seedRoom_full he j).deck Q).choose : (r).E →ₐ[(r).D] (r).E).toRingHom.comp φ.toRingHom) ∧
      ∀ δ : Sol χ (R.seedSheet he j),
        let v := (δ.toRingHom.comp (R.seedRes he j)).comp φ.toRingHom
        ∃ h : r₀.Over (M₀).q v,
          (RoomEndpoint.liftThrough M₀ U₀ r₀ v h).marking =
            (R.seedRoomChoice he j h₀ hb χ δ).sample.1 := by
  have heq : R.seedOrder e j = (M₀).e := by
    simp only [seedOrder, hj, ite_true]
    rfl
  obtain ⟨r₀, full, φ, φD, hφ, hD, hτ, read⟩ :=
    cusp_change U₀ M₀ (clear_comp (R.seedClear F b j) χ) (R.seedPitch he j)
      r (R.seedRoom_full he j) hj heq R.cusp_mem
  exact ⟨r₀, full, φ, φD, hφ, hD, hτ, fun δ =>
    read (δ.toRingHom.comp (R.seedRes he j)) (R.seedSheet_over he j h₀ hb χ δ)⟩

end SeedLine
end SectionConjecture.LogBound.TraceCharts
