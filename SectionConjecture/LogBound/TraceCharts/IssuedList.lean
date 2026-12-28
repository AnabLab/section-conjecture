import SectionConjecture.LogBound.TraceCharts.SheetFull

/-!
# The marked factors in the original frame enumeration

Trlist 46–63 and Proof-InternalSpecialization §1. Read the sheet
points over the original field through the chosen scalar embedding.
This retains the index of every individual vertex in the joint frame,
also for factors unused in a particular walk.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open MarkedCharts MovingGates

/-- Reindex the full list without changing any marking. -/
def FullList.reindex {S : Bottom} {M : MarkedChart S} {U : Coords S} {q : ℕ}
    {q₀ : S.A →+* qbar} {c : Fin (q + 1) → S.A} {cusp : Fin (q + 1) → Polynomial qbar}
    {e : ℕ} {A B : Type} (F : FullList M U q₀ c cusp e B) (r : A ≃ B) :
    FullList M U q₀ c cusp e A where
  γ x := F.γ (r x)
  inj := F.inj.comp r.injective
  base x := F.base (r x)
  line x := F.line (r x)
  closed x g := by
    obtain ⟨y, hy⟩ := F.closed (r x) g
    exact ⟨r.symm y, (congrArg F.γ (r.apply_symm_apply y)).trans hy⟩

end SectionConjecture.LogBound.LocalSplitting

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock
open VolumeComparison Puiseux MovingGates LocalSplitting
open scoped Classical

/-- Scalar extension at an algebraically closed lift gives every
algebraic sheet once, including the sheets of a disconnected cover. -/
def scalarSheets {R A k : Type} [CommRing R] [CommRing A] [Algebra R A]
    [Field k] [CharZero k] [IsAlgClosed k] (x : R →+* k) (χ : k →+* qbar) :
    Sol x A ≃ Sol (χ.comp x) A :=
  let : Algebra k qbar := χ.toAlgebra
  have : IsScalarTower ℚ k qbar := .of_algebraMap_eq' (RingHom.ext_rat _ _)
  have := Algebra.IsAlgebraic.tower_top (K := ℚ) (A := qbar) k
  let g := RingEquiv.ofBijective χ
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := qbar))
  { toFun := fun δ => δ.map χ
    invFun := fun δ => (δ.map g.symm.toRingHom).ofEq (RingHom.ext fun _ => g.symm_apply_apply _)
    left_inv := fun _ => Sol.ext fun _ => g.symm_apply_apply _
    right_inv := fun _ => Sol.ext fun _ => g.apply_symm_apply _ }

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
  {c : E} {a : LegendreBlock.Pair c} {f : Pass R.cage.W (chart c).U}
  (F : BlockFrames R.cage a f)
  (b : ℕ) (j : J) {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b) (x : C.P.Cover B.ring →+* k)
  (χ : k →+* qbar) (q₀ : R.M.D.R →+* qbar)

local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (F.level b₀)
local notation "seed₀" => R.marked F h₀ hb q₀

/-- The vertex list for `LevelsAt.witness`, on the same type of
solutions as the corresponding factor of the issued frame. -/
def issuedList :
    FullList seed₀ U₀ ((χ.comp x).comp R.coverBase) (fun _ : Fin 1 => R.M.centre j)
      (fun _ => if R.M.centre j ∈ R.M.line.holes then Polynomial.X else 0)
      (seed₀).e (Sol x (R.sheet F b j)) :=
  (R.sampledList F b j h₀ hb (χ.comp x) q₀).reindex (scalarSheets x χ)

theorem issuedList_γ (δ : Sol x (R.sheet F b j)) (i : Fin 1) :
    (R.issuedList F b j h₀ hb x χ q₀).γ δ i =
      (R.sampledVertex F b j h₀ hb (χ.comp x) (δ.map χ)).1 := rfl

end BlockModel
end SectionConjecture.LogBound.TraceCharts
