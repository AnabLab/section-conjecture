import SectionConjecture.LogBound.TraceCharts.RebasePoints
import SectionConjecture.LogBound.TraceCharts.RoomJoint

/-!
# Identifying the full marked fibre after changing the constants

Trmark 189–209, trmean 205–226. At the zero section all the maps
to the rooms factor through the same rational chart. A comparison
on that chart therefore identifies every room, at any level, with
the very same values on its functions in the common target field.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock
open Filter Topology Trace TraceRows
open scoped TensorProduct


namespace SheetAlgebras

variable {A G E Ω : Type} [CommRing A] [Group G] [CommRing E] [CommRing Ω]
  {C : PuncturedLineData A} {c : A} {base : A →+* E}
  {F : Torsor C.B G} {e : ℕ+} (r : Room c F e) (h : ClearOver C c base)

/-- The comparison on constants extends to the central map, including
the root variable at the cusp. -/
theorem central_comp {x y : E →+* Ω} (g : Ω ≃+* Ω)
    (hxy : g.toRingHom.comp (x.comp base) = y.comp base) :
    g.toRingHom.comp (x.comp (central r h)) = y.comp (central r h) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (shade C c e))
  refine RingHom.ext fun p => ?_
  simp only [RingHom.comp_apply, central_algebraMap, hom_eval₂, map_zero, hxy]

end SheetAlgebras

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ) (vertices : Λ₀ → J)

local notation "N₁" => C.P.Cover B.ring
local notation "rAt" i => R.room (frames i) (levels i) (vertices i)
local notation "cmAt" i => R.centreMap (frames i) (levels i) (vertices i)
local notation "sheetAt" i => R.sheet (frames i) (levels i) (vertices i)
local notation "resAt" i => R.res (frames i) (levels i) (vertices i)
local notation "Joint" => (⨂[N₁] i, sheetAt i)


variable [Fintype Λ₀] {Ω : Type} [CommRing Ω]

private def overRooms (x : N₁ →+* Ω) :
    Sol x Joint ≃ ∀ i, Sol (x.comp (cmAt i)) (rAt i).E :=
  (MarkingAlgebra.solEquiv x).trans (Equiv.piCongrRight fun i =>
    SheetAlgebras.solEquiv (rAt i) (R.clear_vertex (frames i) (levels i) (vertices i)) x)

variable {x y : C.P.Cover B.ring →+* Ω} (g : Ω ≃+* Ω)
  (hxy : g.toRingHom.comp (x.comp R.coverBase) = y.comp R.coverBase)

/-- Transport all markings of the joint tensor product at a point of
the translated spread. No frame level enters the comparison hypothesis. -/
def changeRooms : Sol x Joint ≃ Sol y Joint :=
  (R.overRooms paths frames levels vertices x).trans
    ((Equiv.piCongrRight fun i => RebasePoints.mapEquiv g
      (SheetAlgebras.central_comp (rAt i)
        (R.clear_vertex (frames i) (levels i) (vertices i)) g hxy)).trans
      (R.overRooms paths frames levels vertices y).symm)

/-- A named room function at the transported lift is the original
value with the specified change of scalar embedding. -/
theorem changeRooms_apply (δ : Sol x Joint) (i : Λ₀) (a : (rAt i).E) :
    R.changeRooms paths frames levels vertices g hxy δ
      (R.roomToJoint paths frames levels vertices i a) =
        g (δ (R.roomToJoint paths frames levels vertices i a)) := by
  let e := R.overRooms paths frames levels vertices y
  let f := Equiv.piCongrRight fun j => RebasePoints.mapEquiv (E := (rAt j).E) g
    (SheetAlgebras.central_comp (rAt j)
      (R.clear_vertex (frames j) (levels j) (vertices j)) g hxy)
  let u := f (R.overRooms paths frames levels vertices x δ)
  exact DFunLike.congr_fun (congrFun (e.apply_symm_apply u) i) a

end BlockModel
end SectionConjecture.LogBound.TraceCharts
