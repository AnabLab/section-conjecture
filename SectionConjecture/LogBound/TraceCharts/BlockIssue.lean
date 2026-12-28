import SectionConjecture.LogBound.TraceCharts.SpreadSheets
import SectionConjecture.LogBound.TraceCharts.SheetCover
import SectionConjecture.LogBound.TorusCharts.PairedCentres

/-!
# Issuing the factors of the actual joint sheet graph

Trmark 189–209. Use the same room as the sampled vertices,
with the multiplicity of every level and the original window count.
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

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type}
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

local notation "N₁" => C.P.Cover B.ring

open SpreadSheets

local notation "φ" => C.P.fromSpread B.ring

/-- The very room of this level and vertex. -/
def issuedFactor (l : Λ₀) (j : J) : SpreadSheet φ where
  A := R.M.D.R
  C := R.M.line
  c := R.M.centre j
  G := GL (Ix × Ix) (ZMod (2 ^ levels l))
  F := R.lineLevel (frames l) (levels l)
  e := R.order (levels l) j
  room := R.room (frames l) (levels l) j
  b := R.M.D.toSpread
  sep := R.clear_vertex (frames l) (levels l) j

/-- The lift through this sheet is the lift of the issued point, on
all functions of the very same room, at every coefficient embedding. -/
theorem issued_lift_constant {Ω : Type} [Field Ω] (l : Λ₀) (j : J)
    {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ levels l) (χ : N₁ →+* Ω)
    (ex : (R.issuedFactor paths frames levels l j).Extends Ω)
    (x : Sol (χ.comp (toCover φ)) (R.issuedFactor paths frames levels l j).issued)
    (v : Ω →+* qbar) (z : (R.room (frames l) (levels l) j).E) :
    let r := R.issuedFactor paths frames levels l j
    let δ := ((ex χ).choose x).map v
    MvPowerSeries.constantCoeff
      ((R.roomLift (frames l) (levels l) j h₀ hb (v.comp χ) δ).δ z) =
        v (x (SheetAlgebras.res r.room (clear r.sep) z)) := by
  intro r δ
  refine (R.roomLift_constant (frames l) (levels l) j h₀ hb (v.comp χ) δ z).trans ?_
  exact congrArg v ((ex χ).choose_spec x z)


/-- Use exactly the room rank appearing in the trace cover. -/
theorem factor_rank (χ : N₁ →+* ℂ) (l : Λ₀) (j : J) :
    let r := R.room (frames l) (levels l) j
    Module.finrank (Base φ) (R.issuedFactor paths frames levels l j).issued =
      Module.finrank r.D r.E := by
  let := B.M.domain
  let := (B.cover_properties C.P).2.2.2
  let := domain φ
  let := R.M.D.isDomain
  let s := R.issuedFactor paths frames levels l j
  let x := χ.comp (toCover φ)
  let := x.toAlgebra
  refine (ReturnBounds.etale_card (Base φ) s.issued ℂ).symm.trans ?_
  exact (Nat.card_congr (Sol.equivAlgHom (R := Base φ) (L := ℂ) (A := s.issued))).symm.trans
    (SheetAlgebras.sheet_card (R.room (frames l) (levels l) j)
      (clear (R.clear_vertex (frames l) (levels l) j)) x)

open JointPlan.Centres
attribute [local instance] fibreFintype

omit [CharZero k] in
/-- The number of lift representatives of the translated algebra is the
original degree. This does not require it to be integral. -/
theorem translated_rank (C : D.OnCover s z σ) :
    Module.finrank (Localization.Away C.P.d) (C.P.Cover B.ring) = Module.finrank K L := by
  obtain ⟨h₁, h₂, h₃, _⟩ := B.cover_properties C.P
  have h := C.card_at C.P.zeroPoint
  rwa [Nat.card_eq_fintype_card, Sol.card] at h

variable [Fintype Λ₀] [Fintype J]

/-- Identical multiplicities for the trace domain and the issued product,
with the prescribed windows and before padding across alternatives. -/
theorem issued_length (χ : N₁ →+* ℂ) (w : ℕ) :
    Module.finrank (Localization.Away C.P.d) N₁ * (∏ t : Λ₀ × J,
      Module.finrank (Base φ) (R.issuedFactor paths frames levels t.1 t.2).issued) * w =
      R.sheetCount paths frames levels w := by
  rw [translated_rank C]
  unfold sheetCount
  exact congrArg (fun n => Module.finrank K L * n * w)
    (Finset.prod_congr rfl fun t _ => R.factor_rank paths frames levels χ t.1 t.2)

end BlockModel
end SectionConjecture.LogBound.TraceCharts
