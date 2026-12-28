import SectionConjecture.LogBound.TraceCharts.RebaseLevels

/-!
# The sheets used for both ordered comparisons

Trmean 190–268. The analytic comparison uses the joint algebra, the
degree of each factor and the effect of a change of constants. The
index can be a product of blocks and vertices or a dependent sum of
the vertex sets of the different seed lines.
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

open Trace TraceRows

/-- A finite family of sheets on a translated cover. The predicate on
automorphisms specifies which base maps must be fixed. The relation on
points records equality of the original room evaluations. -/
structure SheetFamily (A : Type) [CommRing A] where
  Index : Type
  [finite : Fintype Index]
  [dec : DecidableEq Index]
  sheet : Index → Type
  [ring : ∀ j, CommRing (sheet j)]
  [alg : ∀ j, Algebra A (sheet j)]
  [fin : ∀ j, Module.Finite A (sheet j)]
  [et : ∀ j, Algebra.Etale A (sheet j)]
  degree : Index → ℕ
  card : ∀ j (u : A →+* ℂ), Nat.card (Sol u (sheet j)) = degree j
  fixed : (A ≃+* A) → Prop
  same : ((⨂[A] j, sheet j) →+* qbar) → ((⨂[A] j, sheet j) →+* qbar) → Prop

attribute [local instance] SheetFamily.finite SheetFamily.dec SheetFamily.ring
  SheetFamily.alg SheetFamily.fin SheetFamily.et

namespace SheetFamily

variable {A : Type} [CommRing A] (f : SheetFamily A)

/-- One algebra for the full fibre at every lift. -/
abbrev joint := ⨂[A] j, f.sheet j

/-- Restriction of a joint point to the translated cover. -/
abbrev base {Ω : Type} [CommRing Ω] (u : f.joint →+* Ω) :=
  u.comp (algebraMap A f.joint)

/-- One lift for each base change, valid at all points. -/
def Lifts : Prop :=
  ∀ j : A ≃+* A, f.fixed j → ∃ e : f.joint ≃+* f.joint,
    (∀ b, e (algebraMap A f.joint b) = algebraMap A f.joint (j b)) ∧
    ∀ u : f.joint →+* qbar,
      (f.base u).comp j.toRingHom = f.base (u.comp e.toRingHom) ∧
      f.same u (u.comp e.toRingHom)

end SheetFamily

namespace SheetFamily

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  (f : SheetFamily (C.P.Cover B.ring)) [FiniteDimensional K L]

/-- All the windows of every marking over every lift. -/
abbrev count (w : ℕ) := Module.finrank K L * (∏ j, f.degree j) * w

/-- The analytic graph of this family at the selected reference point. -/
abbrev graph {g : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)}
    (ev : Evaluation C Λ S) {x₀ : Space g} (hx : x₀ ∈ S) (w : ℕ) :
    GraphData g Λ S (f.count (C := C) w) :=
  graphData f.sheet ev hx f.degree f.card w

theorem graph_adjoin {g : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)}
    (ev : Evaluation C Λ S) {x₀ : Space g} (hx : x₀ ∈ S) (w : ℕ) :
    Algebra.adjoin (f.graph ev hx w).R (Set.range (f.graph ev hx w).coord) = ⊤ :=
  graphData_adjoin f.sheet f.degree f.card ev hx w

end SheetFamily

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
variable [DecidableEq J]

variable [Fintype Λ₀] [Fintype J]

/-- The original family indexed by a block and a vertex. -/
def sheets : SheetFamily N₁ where
  Index := Λ₀ × J
  sheet t := R.sheet (frames t.1) (levels t.1) t.2
  degree t := let room := R.room (frames t.1) (levels t.1) t.2
              Module.finrank room.D room.E
  card t := R.sheet_card (frames t.1) (levels t.1) t.2
  fixed j := j.toRingHom.comp R.coverBase = R.coverBase
  same := R.SameReadings paths frames levels

theorem sheets_lifts : (R.sheets paths frames levels).Lifts :=
  R.transport_levels paths frames levels

end BlockModel
end SectionConjecture.LogBound.TraceCharts
