import SectionConjecture.LogBound.TraceCharts.IssueReading
import SectionConjecture.LogBound.CatalogueLevels.PacketOrder

/-!
# Vertex readings at the issued marking

Trmark 189–209 and trchoice 348–425. Recover the actual room
functions before repeating a marking over its windows.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)
open PriceRows RowLaws FullRows SignedSamples
open Schanuel.ThermalPrice Groups FourierGates Arith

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

/-- The flat marking number is independent of which presentation
of the prescribed multiplicity was used to construct it. -/
theorem mark_entry {Γ X : Type} {M : X → Type} [Fintype Γ] [Nonempty Γ]
    (o : MarkingOrder Γ M) {B₁ : ℕ} {c₁ : ℕ+}
    (marks : B₁ = Fintype.card Γ * c₁) (labels : B₁ = (o.marks : ℕ))
    (copies : c₁ = o.c) (x : Fin (Fintype.card Γ * c₁)) :
    o.index (finCongr labels (finCongr marks.symm x)) =
      ((Plant.index Γ c₁ x).1, finCongr (congrArg Subtype.val copies) (Plant.index Γ c₁ x).2) := by
  subst c₁
  subst B₁
  rfl

namespace SpreadSheets.Family

open JointPlan.Centres OperandLetters SheetAlgebras TorusCharts.LevelMarkings

variable {B E S K : Type} [CommRing B] [CommRing E] {φ : B →+* E}
  {h d : ℕ} {A : Type} (b : Family φ h d A)
  (ξ : E →+* ℂ) [Field K] (ν : Request h d) (y : A)
  [DecidableEq (b.Λ ν y)] [DecidableEq (b.J ν y)]

variable (exts : ∀ l j, (b.factor ν y l j).Extends K)
  [IsDomain B] [Nontrivial E] [CommRing S] [Algebra S E]
  [Algebra.Etale S E] [Module.Free S E] [Module.Finite S E] [Fintype A] [IsAlgClosed K]
  {k : ℝ} (P : LiftPairing (S := S) E K) (delay : ℕ → ℕ) (hk : 1 < k) (i : ℕ)
  {p : S →+* K} (base : P.Γ i ≃ Sol p E)

attribute [local instance] baseAlgebra domain fibreFintype LiftPairing.fibreNonempty

local notation "r" => b.tensorOrder ξ ν y exts P delay hk i base

attribute [local instance] SpreadFrames.ring SpreadFrames.algebra

local notation "F₀" => b.spread ξ

/-- Evaluate the tensor point at a prescribed slot, over the
original lift seen through an arbitrary scalar extension. -/
theorem tensor_entry {L : Type} [Field L] (v : K →+* L)
    (t : Fin (r).marks) (x : P.Γ i) (c : Fin (r).c) (h : (r).index t = (x, c))
    (l : b.Λ ν y) (j : b.J ν y) (g : (b.factor ν y l j).room.E) :
    let f := b.factor ν y l j
    v (b.factors ν y ((r).marked t).1.toRingHom ((r).marked t).2 l j (res f.room f.sep g)) =
      pullback ((F₀).F ν y) (v.comp (base x).toRingHom)
        ((F₀).send P delay hk i ν y (base x).toRingHom v c) (l, j)
        (res f.room (clear f.sep) g) := by
  intro f
  have e := b.tensor_frame ξ ν y exts P delay hk i base ((r).index t).1 ((r).index t).2
  refine (congrArg (fun q => v (q l j (res f.room f.sep g))) e).trans ?_
  rw [h]
  exact b.frame_at ξ ν y exts P delay hk i (fun a => (base a).toRingHom) v x c l j g

end SpreadSheets.Family

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

open JointPlan.Centres OperandLetters SpreadSheets

variable {h d : ℕ} {Alt : Type} [Fintype J]
  {Λ₀ : Request h d → Alt → Type} [∀ ν y, Fintype (Λ₀ ν y)]
  (paths : ∀ ν y, Λ₀ ν y → Pass R.cage.W (chart c).U)
  (frames : ∀ ν y i, BlockFrames R.cage a (paths ν y i))
  (levels : ∀ ν y, Λ₀ ν y → ℕ) (five : Request h d → Alt → Five)

variable (ξ : C.P.Cover B.ring →+* ℂ) [Fintype Alt] (ν : Request h d) (y : Alt)
  [d₁ : DecidableEq (Λ₀ ν y)] [d₂ : DecidableEq J]
  (exts : ∀ l j, (R.issuedFactor (paths ν y) (frames ν y) (levels ν y) l j).Extends k)
  [IsDomain B.ring] [Nontrivial (C.P.Cover B.ring)]
  [Module.Free (Localization.Away C.P.d) (C.P.Cover B.ring)]
  [Module.Finite (Localization.Away C.P.d) (C.P.Cover B.ring)]
  [Algebra.Etale (Localization.Away C.P.d) (C.P.Cover B.ring)]
  (Z : LiftPairing (S := Localization.Away C.P.d) (C.P.Cover B.ring) k)
  (delay : ℕ → ℕ) {κ : ℝ} (hk : 1 < κ) (i : ℕ)

attribute [local instance] fibreFintype LiftPairing.fibreNonempty domain

local notation "tbl" => R.issueFamily paths frames levels five

variable {z' : Localization.Away C.P.d →+* k} (base : Z.Γ i ≃ Sol z' (C.P.Cover B.ring))

open SheetAlgebras TorusCharts.LevelMarkings
attribute [local instance] SpreadSheets.Family.baseAlgebra
  SpreadFrames.ring SpreadFrames.algebra

local notation "ord₁" => R.issueOrder paths frames levels five ξ ν y exts Z delay hk i base
local notation "frames₁" => SpreadSheets.Family.spread tbl ξ
local notation "Towers₁" => (⨂[C.P.Cover B.ring] t : Λ₀ ν y × J,
  R.sheet (frames ν y (Prod.fst t)) (levels ν y (Prod.fst t)) (Prod.snd t))

set_option maxHeartbeats 400000 in
/-- Compare an ordered ticket at a raw marking with the
frame at the selected entry before any repetition over windows. -/
theorem issue_at_entry
    {B₁ : ℕ} (mult : Request h d → Test → ℕ+) (τ : Test)
    (marks : B₁ = Plant.Readings.count (Z.Γ i) mult (ν, τ))
    (labels : B₁ = ((ord₁).marks : ℕ))
    (copies : mult ν τ = (frames₁).count Z delay hk i ν y)
    (x : Fin (Plant.Readings.count (Z.Γ i) mult (ν, τ)))
    (χ : k →+* qbar) (arch : qbar →+* ℂ) :
  let t := finCongr labels (finCongr marks.symm x)
  let z := Plant.Readings.entry (Z.Γ i) mult (ν, τ) x
  let c₁ := finCongr (congrArg Subtype.val copies) z.2
  let u := (base z.1).toRingHom
  let v := arch.comp χ
  let ticket := orderedSheet (D := Towers₁) (N := C.P.Cover B.ring) z' χ ord₁ t
  (ord₁).index t = (z.1, c₁) ∧
    ∀ (l : Λ₀ ν y) (j : J) (g : (R.room (frames ν y l) (levels ν y l) j).E),
      let r := R.issuedFactor (paths ν y) (frames ν y) (levels ν y) l j
      arch ((R.sampledSheet (paths ν y) (frames ν y) (levels ν y)
        ticket l j) (SheetAlgebras.res r.room r.sep g)) =
        pullback ((frames₁).F ν y) (v.comp u)
          ((frames₁).send Z delay hk i ν y u v c₁) (l, j) (SheetAlgebras.res r.room (clear r.sep) g) := by
  intro t z c₁ u v ticket
  have h : (ord₁).index t = (z.1, c₁) :=
    mark_entry (ord₁) (c₁ := mult ν τ) marks labels copies x
  refine ⟨h, ?_⟩
  intro l j g r
  have e := R.issueFactor_map paths frames levels five ν y _ ((ord₁).marked t).2 χ l j
  have e₁ := DFunLike.congr_fun e (SheetAlgebras.res r.room r.sep g)
  refine (congrArg arch e₁).trans ?_
  exact (tbl).tensor_entry ξ ν y exts Z delay hk i base v t z.1 c₁ h l j g

end BlockModel
end SectionConjecture.LogBound.TraceCharts
end
