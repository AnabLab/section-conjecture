import SectionConjecture.LogBound.TraceCharts.SeedCuspChange
import SectionConjecture.LogBound.SeedEstimates.ClosedRail

/-!
# Read the original cusp room on the displayed table

Trmark 189–211. The base, room and deck comparisons come from a
single identification of marked charts. The closed equation is
valid for any extension of the prescribed rail.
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
open SheetAlgebras SeedEstimates.RootedSweep SeedEstimates.CuspLine

local notation "S₀" => R.M.D.bottom R.M.line R.M.cusp (F.level b₀)
local notation "M₀" => R.seedMarked he h₀ hb (χ.comp R.coverBase)

variable {W : Bottom} (M : MarkedChart W) {J' : Hall}
    (β : W.A ≃+* J'.A) (u : Sol χ (R.seedSheet he j))

set_option genInjectivity false in
set_option genSizeOf false in
/-- The marked room and its comparison with the right projection. -/
structure CuspPort where
  opened : Room W.c M.F M.e
  full : FullRoom opened
  φ : opened.E ≃+* (r).E
  φD : opened.D ≃+* (r).D
  hφ : φ.toRingHom.comp (algebraMap opened.D opened.E) =
    (algebraMap (r).D (r).E).comp φD.toRingHom
  hδ : opened.Over M.q ((u.toRingHom.comp (R.seedRes he j)).comp φ.toRingHom)
  back : J'.A ≃+* R.M.D.R
  back_eq : ∀ y, HEq (back y) (β.symm y)
  point : (χ.comp R.coverBase).comp back.toRingHom = M.q.comp β.symm.toRingHom
  τ : M.G → GL F.I (ZMod (2 ^ b))
  index : ∀ g, HEq g (τ g)
  deck : ∀ g, φ.toRingHom.comp ((full.deck g).choose : opened.E →ₐ[opened.D] opened.E).toRingHom =
    (((R.seedRoom_full he j).deck (τ g)).choose : (r).E →ₐ[(r).D] (r).E).toRingHom.comp
      φ.toRingHom
  closed : ∀ {A : Type} [CommRing A] (κ : R.M.D.R →+* A)
    (cl : ClearOver R.M.line (R.M.centre j) κ) {c : Cage J'} (hc : c.cusp) (d : ℕ+)
    (ι : opened.D →+* (rooted c hc d).A),
    ι.comp (algebraMap (Polynomial W.A) opened.D) = rail c hc d β.toRingHom →
    (κ.comp back.toRingHom).comp ((rooted c hc d).base.comp ι) =
      (SheetAlgebras.central (r) cl).comp φD.toRingHom

set_option maxHeartbeats 400000 in
/-- Reindex the single room from the full cusp comparison, retaining
the given sheet on the whole coordinate ring. -/
theorem cusp_port (hj : R.M.centre j = R.M.cusp) (hw : W = S₀) (hm : HEq M M₀) :
    Nonempty (R.CuspPort he j χ M β u) := by
  subst W
  obtain rfl := eq_of_heq hm
  obtain ⟨r₀, full, φ, φD, hφ, overX, hτ, read⟩ := R.change_at_cusp he j h₀ hb χ hj
  obtain ⟨hu, _⟩ := read u
  refine ⟨⟨r₀, full, φ, φD, hφ, hu, β.symm, fun _ => HEq.rfl, rfl, id,
    fun _ => HEq.rfl, hτ, ?_⟩⟩
  intro A _ κ cl c hc d ι hj'
  refine closed_rail hc d r₀ (r) φD overX β.toRingHom ι hj' _ ?_ cl
  exact RingHom.ext fun y => congrArg κ (β.symm_apply_apply y)

end SeedLine
end SectionConjecture.LogBound.TraceCharts
