import SectionConjecture.LogBound.TraceCharts.SeedGraph
import SectionConjecture.LogBound.TraceCharts.SeedVertices

/-!
# Formal walks on the joint graph

Compare the two points on the restricted base of each seed and on
its named rooms. This retains the formal marking on each visit,
including repeated visits, before applying any complex embedding.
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
include h₀ hb in
theorem seedVertex_eq {x y : C.P.Cover B.ring →+* qbar}
    (δ : Sol x (R.seedSheet he j)) (δ' : Sol y (R.seedSheet he j))
    (hx : x.comp R.coverBase = y.comp R.coverBase)
    (hδ : δ.toRingHom.comp (R.seedRes he j) = δ'.toRingHom.comp (R.seedRes he j)) :
    (R.seedSampledVertex he j h₀ hb x δ).1 = (R.seedSampledVertex he j h₀ hb y δ').1 := by
  let v (p : R.M.D.R →+* qbar) (q : (r).E →+* qbar)
      (h : Clear R.M.line (R.M.centre j) p) (h' : (r).Over p q) :
      (R.seedLevel F b).A →+* Puiseux (U₀).Var qbar :=
    let M := (R.seedMarked he h₀ hb p).atVertex (R.M.centre j) h (R.seedOrder e j) (R.seedPitch he j)
    let U := (U₀).withVertex (R.M.centre j)
    EndpointBase.vertexMarking (M := M) (U := U) (RoomEndpoint.liftThrough M U r q h')
  change v (x.comp R.coverBase) (δ.toRingHom.comp (R.seedRes he j))
    (SheetAlgebras.clear_comp (R.seedClear F b j) x) (R.seedSheet_over he j h₀ hb x δ) =
    v (y.comp R.coverBase) (δ'.toRingHom.comp (R.seedRes he j))
    (SheetAlgebras.clear_comp (R.seedClear F b j) y) (R.seedSheet_over he j h₀ hb y δ')
  congr 1

/-- The chart coordinates at the bottom level, without a choice of lift. -/
abbrev seedCoords (F₀ : SeedFrames R.cage.W) (m : ℕ) :=
  R.M.D.coords R.M.line R.M.cusp (F₀.level m)

end SeedLine

open scoped TensorProduct
open Arith LocalSplitting FullRows Specialize EndpointBase

namespace SeedLines

variable [IsAlgClosed k]

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

local notation "Towers" => AtOrder.joint a F levels e₀ he₀
local notation "N₁" => C.P.Cover B.ring

local notation "xb" => AtOrder.base a F levels e₀ he₀
local notation "levelAt" i => SeedLine.seedLevel (a.line i) (F i) (levels i)

/-- Keep only the base and room restrictions of the given marking. -/
def SameReadings (x y : Towers →+* qbar) : Prop :=
  (∀ i, (xb x).comp (a.coverBase i) = (xb y).comp (a.coverBase i)) ∧
  ∀ i j, (AtOrder.point a F levels e₀ he₀ x ⟨i, j⟩).toRingHom.comp ((a.line i).seedRes (he₀ i) j) =
    (AtOrder.point a F levels e₀ he₀ y ⟨i, j⟩).toRingHom.comp ((a.line i).seedRes (he₀ i) j)

variable {l b₀ : ℕ} {Y₀ : Type}

/-- Translate the marking at each visited vertex on the selected line. -/
def sampledRoute (u : Towers →+* qbar) (i : S) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i)
    (pr : Fin (l + 1) → J i) (g : J i → GL (F i).I (ZMod (2 ^ levels i)))
    (shear : Fin (l + 1) → Equiv.Perm Y₀) :
    (((a.line i).spread ((F i).level b₀)).route pr shear).Markings
      ((a.line i).seedMarked (he₀ i) h₀ hi ((xb u).comp (a.coverBase i)))
      ((a.line i).seedCoords (F i) b₀) :=
  fun j =>
    let m := (a.line i).seedSampledVertex (he₀ i) (pr j) h₀ hi (xb u) (AtOrder.point a F levels e₀ he₀ u ⟨i, pr j⟩)
    ⟨(levelAt i).push (g (pr j)) m.1, m.2.push (g (pr j))⟩

/-- Changing the lift while keeping its restrictions leaves each marking fixed. -/
theorem sampledRoute_eq {x y : Towers →+* qbar} (h : a.SameReadings F levels e₀ he₀ x y)
    (i : S) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i)
    (pr : Fin (l + 1) → J i) (g : J i → GL (F i).I (ZMod (2 ^ levels i)))
    (shear : Fin (l + 1) → Equiv.Perm Y₀) (j : Fin (l + 1)) :
    (a.sampledRoute F levels e₀ he₀ x i h₀ hi pr g shear j).1 =
      (a.sampledRoute F levels e₀ he₀ y i h₀ hi pr g shear j).1 := by
  exact congrArg ((levelAt i).push (g (pr j)))
    ((a.line i).seedVertex_eq (he₀ i) (pr j) h₀ hi
      (AtOrder.point a F levels e₀ he₀ x ⟨i, pr j⟩) (AtOrder.point a F levels e₀ he₀ y ⟨i, pr j⟩) (h.1 i) (h.2 i (pr j)))

end SeedLines
end SectionConjecture.LogBound.TraceCharts
