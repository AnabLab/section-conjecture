import SectionConjecture.LogBound.TraceCharts.IssuedList
import SectionConjecture.LogBound.TraceCharts.SampledGate

/-!
# Reading the paired lists as the original moving walks

Trmean 190–255 and Proof-InternalSpecialization §1. Read one sheet
at each visited vertex. The same deck element acts on either side
of the comparison.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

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
  (levels : Λ₀ → ℕ)

local notation "N₁" => C.P.Cover B.ring
local notation "Γ" b => GL (Ix × Ix) (ZMod (2 ^ b))
local notation "levelAt" i => R.lineLevel (frames i) (levels i)

open Arith LocalSplitting

omit [DecidableEq Λ₀] in
/-- Equality of readings also determines the underlying cover point. -/
theorem sampledVertex_eq_of_read {b₀ : ℕ} (i : Λ₀) (j : J) (h₀ : 1 ≤ b₀)
    (hi : b₀ ≤ levels i) {x y : N₁ →+* qbar}
    (α : Sol x (R.sheet (frames i) (levels i) j))
    (β : Sol y (R.sheet (frames i) (levels i) j)) (h : α.toRingHom = β.toRingHom) :
    (R.sampledVertex (frames i) (levels i) j h₀ hi x α).1 =
      (R.sampledVertex (frames i) (levels i) j h₀ hi y β).1 := by
  have H : x = y := by
    refine RingHom.ext fun a => ?_
    rw [← α.commutes a, ← β.commutes a]
    exact RingHom.congr_fun h _
  subst y
  have e : α = β := Sol.ext (RingHom.congr_fun h)
  rw [e]

variable [DecidableEq J] {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀] {l b₀ : ℕ}

local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

omit [Fintype Y₀] [DecidableEq Y₀] in
/-- The input equality is supplied by `issueSheet` and `reindexIssued_read`.
This applies to either full list, for any walk and any deck convention. -/
theorem sampledRoute_issued (u : Towers →+* qbar) (i : Λ₀) (h₀ : 1 ≤ b₀)
    (hi : b₀ ≤ levels i) (pr : Fin (l + 1) → J) (g : J → Γ (levels i))
    (shear : Fin (l + 1) → Equiv.Perm Y₀) (x : N₁ →+* k) (χ : k →+* qbar)
    (q₀ : R.M.D.R →+* qbar) (δ : ∀ j, Sol x (R.sheet (frames i) (levels i) j))
    (h : ∀ j, (R.sampledSheet paths frames levels u i j).toRingHom = χ.comp (δ j).toRingHom) :
    (fun a => (R.sampledRoute paths frames levels u i h₀ hi pr g shear a).1) =
      fun a => (levelAt i).push (g (pr a))
        ((R.issuedList (frames i) (levels i) (pr a) h₀ hi x χ q₀).γ (δ (pr a)) 0) := by
  funext a
  rw [R.issuedList_γ]
  exact congrArg ((levelAt i).push (g (pr a)))
    (R.sampledVertex_eq_of_read paths frames levels i (pr a) h₀ hi
      (R.sampledSheet paths frames levels u i (pr a)) ((δ (pr a)).map χ) (h (pr a)))

end BlockModel
end SectionConjecture.LogBound.TraceCharts
