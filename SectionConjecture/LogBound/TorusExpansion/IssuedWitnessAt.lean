import SectionConjecture.LogBound.TorusExpansion.IssuedWitness
import SectionConjecture.LogBound.TorusExpansion.WitnessFields
import SectionConjecture.LogBound.LocalSplitting.LiftTransport
import SectionConjecture.LogBound.LocalSplitting.PairRestriction

/-!
# Issued full fibres at the receiver embedding

Trperiod 982–1013 and Proof-InternalSpecialization §1. Conjugate
the substitutions and both lists before using the matching theorem.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion.Interpolation

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry TorusCharts Counterexample.Original.Charts TorusSamples InverseChart
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux
open MovingGates MarkedCharts Specialize LocalSplitting
open LocalSplitting.Receiver LocalSplitting.Receiver.Pullback
open Real (exp log)
open scoped Classical
attribute [local instance] Counterexample.Coordinates.completedAlgebra FixedField.number

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original}
  {σ ρ τ : Type} [Finite σ] [Finite ρ] [Finite τ]
  {I : Finset (PadicAlgCl p)} {K₀ : IntermediateField ℚ k} {R : ℕ}

variable {c : x.Coordinates} {b : c.Prepared o.I.u} {f : b.Fixed}
variable {l : o.Charts f.π.toProjector}
  {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {V : TorusCharts.Values l.T τ} {A₀ : Patch T (PadicAlgCl p)} {B₀ : Disk l.T ℂ_[p]}
  {hv : V.Fits B₀} {hw : Nested A₀ B₀}
  {ν : Parameters l.T.origin u} {m₀ : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ f.π.a) τ) K₀ I R}
  {A : OnTower Q.ground hv hw z ν m₀}
  {s : l.Multiple} {d : LocalData A₀ z I s} {c₀ : ℕ}

attribute [local instance] PairPatch.ring PairPatch.alg

open TraceCharts LevelTorsors LegendreBlock
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

variable [IsAlgClosed k]
  {nᵣ N : ℕ} {Vᵣ : Universal (target f.π.toProjector) nᵣ} {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ N Kᵣ Lᵣ}
  {Jᵣ Iᵣ Hᵣ : Type} {D : Bᵣ.Paths Jᵣ Iᵣ Hᵣ}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ι : Type} {zᵣ : ι → l.T.R}
  {C : D.OnCover sᵣ zᵣ σᵣ}
  [Module.Finite (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
  {Tᵣ : Type} [CommRing Tᵣ] [IsDomain Tᵣ]
  {pᵣ : Polynomial Bᵣ.ring →+* Tᵣ} {qᵣ : Tᵣ →+* Bᵣ.ring}
  {Pᵣ : PuncturedLineData Bᵣ.ring} {Qᵣ : PuncturedLineData Tᵣ}
  {Aᵣ : Type} {Yᵣ : Aᵣ → Tᵣ} (Rᵣ : BlockModel C pᵣ qᵣ Pᵣ Qᵣ Yᵣ)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {cᵣ : E}
  {aᵣ : LegendreBlock.Pair cᵣ} {fᵣ : Pass Rᵣ.cage.W (chart cᵣ).U}
  (F : BlockFrames Rᵣ.cage aᵣ fᵣ) {b₀ bᵣ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ bᵣ)
  [Fintype Jᵣ] [DecidableEq Jᵣ]

variable {B : PairPatch l.T C.P.d (u ∘ ν.index) ν.coord} {right : ν.J → B.A}
  {Y : Interpolation A c₀ d} {n : ℕ} {v : l.T.R →ₐ[k] k} {χ : k →+* qbar}
  {ξ : qbar →+* PadicAlgCl p} {h : ℝ}
  {J L : Type} [Fintype J] [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
  {hE : ∀ x, Q.ground.φ x ∈ E₀} {eJ : J → ℕ+} {eL : L → ℕ+} {t : J} {err : ν.J ↪ J}
  {Δ : ν.J → L} {hd : ∀ i, Δ i ∈ b'.free} {E₁ : IntermediateField ℚ qbar}
  {z' : J → ℂ_[p]} {aux : L → ℂ_[p]} {hdv : IsUnit (v C.P.d)}

local notation "cover" => C.P.Cover Bᵣ.ring
local notation "p₀" => Fractions.lift C.P.d l.T.origin (isUnit_iff_ne_zero.mpr C.P.regular)
local notation "hp₀" => OverSpread.pair_zero (C := C) B
local notation "U₀" => Rᵣ.M.D.coords Rᵣ.M.line Rᵣ.M.cusp (F.level b₀)
local notation "X₀" => Rᵣ.spread (F.level b₀)


local notation "ringC" => Pullback.Cover B.plus.toRingHom cover
local notation "inc" => algebraMap B.A ringC
local notation "vars" => ν.J ⊕ ν.J
local notation "args" => Sum.elim (B.left ∘ u ∘ ν.index) right

set_option maxHeartbeats 400000 in
set_option linter.unusedSectionVars false in
omit [Module.Finite (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)] in
/-- The arc substitution of the issued witness is the one plugged through the
chosen Taylor lift of `LevelsAt`. -/
theorem LevelsAt.issuedWitness_s (q₀ : Rᵣ.M.D.R →+* qbar)
    {pair : Sol C.P.zeroPoint cover ≃ Sol (Fractions.lift C.P.d v hdv).toRingHom cover}
    {a : Sol C.P.zeroPoint cover} {w : Ink (U₀).Var}
    (hL : LevelsAt B cover p₀ hp₀ right Y n v χ ξ h U₀ Rᵣ.coverBase hE eJ eL t err Δ hd E₁ z'
      w aux hdv pair a)
    (hlit : ∀ {e : ℕ} {Z : Type} (i : Fin (e + 1) → Jᵣ) (sh : Fin (e + 1) → Equiv.Perm Z)
      (γ : ((X₀).route i sh).Markings
        ((X₀).levelAt χ a Rᵣ.cusp_mem (F.level bᵣ) (F.reduces h₀ hb)) U₀),
      Lit w ((X₀).route i sh) γ)
    (haux : ∀ y, aux y ≠ 0) (θ : ℂ_[p]) (actual trunc : J → ℂ_[p])
    (pow_time : z' t ^ (eJ t : ℕ) = θ)
    (pow_error : ∀ y, y ≠ t → z' y ^ (eJ y : ℕ) = actual y - trunc y) :
    letI := coverAlgebra B cover right
    (LevelsAt.issuedWitness Rᵣ F h₀ hb q₀ hL hlit haux θ actual trunc pow_time
        pow_error).s =
      (arcInputs Y n h hE eJ eL t err Δ hd).plug
        ((Classical.choose (Classical.choose_spec hL)).increments U₀
          (bottomMap B cover Rᵣ.coverBase)) := by
  exact LevelsAt.witness_s hL
      (hla := fun prop hprop j δ i g => Rᵣ.sampledList_of_lit F bᵣ j h₀ hb (χ.comp a.toRingHom)
        q₀ hlit prop hprop (δ.map χ) i g)
      (hrb := fun s' hkeep j δ i g => Rᵣ.issuedList_rooted F bᵣ j h₀ hb (pair a).toRingHom χ q₀
        s' hkeep δ i g)

set_option maxHeartbeats 400000 in
set_option linter.unusedSectionVars false in
omit [Module.Finite (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)] in
/-- The common substitution of the issued witness is the one plugged through the
chosen Taylor lift of `LevelsAt` at the common point. -/
theorem LevelsAt.issuedWitness_s' (q₀ : Rᵣ.M.D.R →+* qbar)
    {pair : Sol C.P.zeroPoint cover ≃ Sol (Fractions.lift C.P.d v hdv).toRingHom cover}
    {a : Sol C.P.zeroPoint cover} {w : Ink (U₀).Var}
    (hL : LevelsAt B cover p₀ hp₀ right Y n v χ ξ h U₀ Rᵣ.coverBase hE eJ eL t err Δ hd E₁ z'
      w aux hdv pair a)
    (hlit : ∀ {e : ℕ} {Z : Type} (i : Fin (e + 1) → Jᵣ) (sh : Fin (e + 1) → Equiv.Perm Z)
      (γ : ((X₀).route i sh).Markings
        ((X₀).levelAt χ a Rᵣ.cusp_mem (F.level bᵣ) (F.reduces h₀ hb)) U₀),
      Lit w ((X₀).route i sh) γ)
    (haux : ∀ y, aux y ≠ 0) (θ : ℂ_[p]) (actual trunc : J → ℂ_[p])
    (pow_time : z' t ^ (eJ t : ℕ) = θ)
    (pow_error : ∀ y, y ≠ t → z' y ^ (eJ y : ℕ) = actual y - trunc y) :
    letI := coverAlgebra B cover right
    (LevelsAt.issuedWitness Rᵣ F h₀ hb q₀ hL hlit haux θ actual trunc pow_time
        pow_error).s' =
      (Axes.common E₁ eL Δ hd).plug
        ((Classical.choose (Classical.choose_spec (Classical.choose_spec hL))).increments U₀
          (bottomMap B cover Rᵣ.coverBase)) := by
  exact LevelsAt.witness_s' hL
      (hla := fun prop hprop j δ i g => Rᵣ.sampledList_of_lit F bᵣ j h₀ hb (χ.comp a.toRingHom)
        q₀ hlit prop hprop (δ.map χ) i g)
      (hrb := fun s' hkeep j δ i g => Rᵣ.issuedList_rooted F bᵣ j h₀ hb (pair a).toRingHom χ q₀
        s' hkeep δ i g)

set_option maxHeartbeats 400000 in
set_option linter.unusedSectionVars false in
/-- The arc substitution of the issued witness, conjugated by `g`, is the
substitution read through any Taylor lift at the conjugate arc centre. -/
theorem LevelsAt.issuedWitness_arcChange (q₀ : Rᵣ.M.D.R →+* qbar)
    {pair : Sol C.P.zeroPoint cover ≃ Sol (Fractions.lift C.P.d v hdv).toRingHom cover}
    {a : Sol C.P.zeroPoint cover} {w : Ink (U₀).Var}
    (hL : LevelsAt B cover p₀ hp₀ right Y n v χ ξ h U₀ Rᵣ.coverBase hE eJ eL t err Δ hd E₁ z'
      w aux hdv pair a)
    (hlit : ∀ {e : ℕ} {Z : Type} (i : Fin (e + 1) → Jᵣ) (sh : Fin (e + 1) → Equiv.Perm Z)
      (γ : ((X₀).route i sh).Markings
        ((X₀).levelAt χ a Rᵣ.cusp_mem (F.level bᵣ) (F.reduces h₀ hb)) U₀),
      Lit w ((X₀).route i sh) γ)
    (haux : ∀ y, aux y ≠ 0) (θ : ℂ_[p]) (actual trunc : J → ℂ_[p])
    (pow_time : z' t ^ (eJ t : ℕ) = θ)
    (pow_error : ∀ y, y ≠ t → z' y ^ (eJ y : ℕ) = actual y - trunc y)
    (g : qbar →+* qbar) (φ : k →+* qbar) (hφ : φ = g.comp χ)
    (het : (MvPolynomial.aeval (R := k) args).toRingHom.Etale)
    (ℓ₀ : letI := coverAlgebra B cover right;
          Lift k (arcCentre B cover p₀ hp₀ φ a) (some : vars → Option vars)) :
    letI := coverAlgebra B cover right
    CoeffChange g
      (LevelsAt.issuedWitness Rᵣ F h₀ hb q₀ hL hlit haux θ actual trunc pow_time
        pow_error).s
      (((arcInputs Y n h hE eJ eL t err Δ hd).transport g).plug
        (ℓ₀.increments U₀ (bottomMap B cover Rᵣ.coverBase))) := by
  let := coverAlgebra B cover right
  have := C.P.etale Bᵣ.ring
  have := Pullback.cover_etale B.plus.toRingHom cover args het
  have he₀ : arcCentre B cover p₀ hp₀ φ a = g.comp (arcCentre B cover p₀ hp₀ χ a) := by
    rw [hφ]
    rfl
  rw [LevelsAt.issuedWitness_s Rᵣ F h₀ hb q₀ hL hlit haux θ actual trunc pow_time pow_error]
  exact Lift.plugChange g _ ℓ₀ he₀ U₀ _ _ _ (fun _ => rfl)

set_option maxHeartbeats 400000 in
set_option linter.unusedSectionVars false in
/-- The common point of a level is the point chosen by `LevelsAt`: both restrict
to `χ ∘ v` and `χ ∘ origin` and agree on the cover (`eq_of_restrictions`). -/
theorem LevelsAt.common_eq
    {pair : Sol C.P.zeroPoint cover ≃ Sol (Fractions.lift C.P.d v hdv).toRingHom cover}
    {a : Sol C.P.zeroPoint cover} {w : Ink (U₀).Var}
    (hL : LevelsAt B cover p₀ hp₀ right Y n v χ ξ h U₀ Rᵣ.coverBase hE eJ eL t err Δ hd E₁ z'
      w aux hdv pair a)
    (hopen : AlgebraicGeometry.IsOpenImmersion (pairMap l.T B.left B.right))
    (common : ringC →+* qbar)
    (hl : common.comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom)
    (hr : common.comp ((inc).comp B.right.toRingHom) = χ.comp l.T.origin.toRingHom)
    (hi : common.comp (fromCover B.plus.toRingHom cover) = χ.comp (pair a).toRingHom) :
    common = Classical.choose hL :=
  letI := coverAlgebra B cover right
  have hh := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hL))
  B.eq_of_restrictions cover χ hopen v hl hh.1 hr hh.2.1 (hi.trans hh.2.2.1.symm)

set_option maxHeartbeats 400000 in
set_option linter.unusedSectionVars false in
/-- The common substitution of the issued witness, conjugated by `g`, is the
substitution read through any Taylor lift at the conjugate common point. The
common point is unique by the two restrictions and the cover map. -/
theorem LevelsAt.issuedWitness_commonChange (q₀ : Rᵣ.M.D.R →+* qbar)
    {pair : Sol C.P.zeroPoint cover ≃ Sol (Fractions.lift C.P.d v hdv).toRingHom cover}
    {a : Sol C.P.zeroPoint cover} {w : Ink (U₀).Var}
    (hL : LevelsAt B cover p₀ hp₀ right Y n v χ ξ h U₀ Rᵣ.coverBase hE eJ eL t err Δ hd E₁ z'
      w aux hdv pair a)
    (hlit : ∀ {e : ℕ} {Z : Type} (i : Fin (e + 1) → Jᵣ) (sh : Fin (e + 1) → Equiv.Perm Z)
      (γ : ((X₀).route i sh).Markings
        ((X₀).levelAt χ a Rᵣ.cusp_mem (F.level bᵣ) (F.reduces h₀ hb)) U₀),
      Lit w ((X₀).route i sh) γ)
    (haux : ∀ y, aux y ≠ 0) (θ : ℂ_[p]) (actual trunc : J → ℂ_[p])
    (pow_time : z' t ^ (eJ t : ℕ) = θ)
    (pow_error : ∀ y, y ≠ t → z' y ^ (eJ y : ℕ) = actual y - trunc y)
    (g : qbar →+* qbar)
    (het : (MvPolynomial.aeval (R := k) args).toRingHom.Etale)
    (hopen : AlgebraicGeometry.IsOpenImmersion (pairMap l.T B.left B.right))
    (common : ringC →+* qbar)
    (hl : common.comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom)
    (hr : common.comp ((inc).comp B.right.toRingHom) = χ.comp l.T.origin.toRingHom)
    (hi : common.comp (fromCover B.plus.toRingHom cover) = χ.comp (pair a).toRingHom)
    (ℓ₁ : letI := coverAlgebra B cover right;
          Lift k (g.comp common) (freeze : vars → Option ν.J)) :
    letI := coverAlgebra B cover right
    CoeffChange g
      (LevelsAt.issuedWitness Rᵣ F h₀ hb q₀ hL hlit haux θ actual trunc pow_time
        pow_error).s'
      ((Axes.common E₁ eL Δ hd).plug (ℓ₁.increments U₀ (bottomMap B cover Rᵣ.coverBase))) := by
  let := coverAlgebra B cover right
  have := C.P.etale Bᵣ.ring
  have := Pullback.cover_etale B.plus.toRingHom cover args het
  have he₁ := LevelsAt.common_eq Rᵣ F hL hopen common hl hr hi
  rw [LevelsAt.issuedWitness_s' Rᵣ F h₀ hb q₀ hL hlit haux θ actual trunc pow_time pow_error]
  exact Lift.commonChange g _ ℓ₁ (congrArg g.comp he₁) U₀ _ E₁ E₁ eL Δ hd

set_option maxHeartbeats 400000 in
/-- The two packet lifts need not be the Taylor lifts used to prove the
comparison. The common point may be taken from any level of the same
comparison using the same paired index. -/
def LevelsAt.issuedWitnessAt (q₀ : Rᵣ.M.D.R →+* qbar)
    {pair : Sol C.P.zeroPoint cover ≃ Sol (Fractions.lift C.P.d v hdv).toRingHom cover}
    {a : Sol C.P.zeroPoint cover} {w : Ink (U₀).Var}
    (hL : LevelsAt B cover p₀ hp₀ right Y n v χ ξ h U₀ Rᵣ.coverBase hE eJ eL t err Δ hd E₁ z'
      w aux hdv pair a)
    (hlit : ∀ {e : ℕ} {Z : Type} (i : Fin (e + 1) → Jᵣ) (sh : Fin (e + 1) → Equiv.Perm Z)
      (γ : ((X₀).route i sh).Markings
        ((X₀).levelAt χ a Rᵣ.cusp_mem (F.level bᵣ) (F.reduces h₀ hb)) U₀),
      Lit w ((X₀).route i sh) γ)
    (haux : ∀ y, aux y ≠ 0) (θ : ℂ_[p]) (actual trunc : J → ℂ_[p])
    (pow_time : z' t ^ (eJ t : ℕ) = θ)
    (pow_error : ∀ y, y ≠ t → z' y ^ (eJ y : ℕ) = actual y - trunc y)
    (g : qbar →+* qbar) (φ : k →+* qbar) (hφ : φ = g.comp χ)
    (ω : qbar →+* ℂ_[p]) (hω : place ξ = ω.comp g)
    (het : (MvPolynomial.aeval (R := k) args).toRingHom.Etale)
    (hopen : AlgebraicGeometry.IsOpenImmersion (pairMap l.T B.left B.right))
    (common : ringC →+* qbar)
    (hl : common.comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom)
    (hr : common.comp ((inc).comp B.right.toRingHom) = χ.comp l.T.origin.toRingHom)
    (hi : common.comp (fromCover B.plus.toRingHom cover) = χ.comp (pair a).toRingHom)
    (ℓ₀ : letI := coverAlgebra B cover right;
          Lift k (arcCentre B cover p₀ hp₀ φ a) (some : vars → Option vars))
    (ℓ₁ : letI := coverAlgebra B cover right;
          Lift k (g.comp common) (freeze : vars → Option ν.J)) :
    LevelWitness ((rootData (L := L) ξ z' t eJ θ actual trunc pow_time pow_error).atPlace ω) :=
  letI := coverAlgebra B cover right
  let old := LevelsAt.issuedWitness Rᵣ F h₀ hb q₀ hL hlit haux θ actual trunc pow_time pow_error
  let qa := (φ.comp a.toRingHom).comp Rᵣ.coverBase
  let qb := (φ.comp (pair a).toRingHom).comp Rᵣ.coverBase
  have hqa : qa = g.comp old.qa := by unfold qa; rw [hφ]; rfl
  have hqb : qb = g.comp old.qb := by unfold qb; rw [hφ]; rfl
  old.atPlace ω g hω qa qb hqa hqb _ _
    (LevelsAt.issuedWitness_arcChange Rᵣ F h₀ hb q₀ hL hlit haux θ actual trunc pow_time
      pow_error g φ hφ het ℓ₀)
    (LevelsAt.issuedWitness_commonChange Rᵣ F h₀ hb q₀ hL hlit haux θ actual trunc pow_time
      pow_error g het hopen common hl hr hi ℓ₁)
    (fun j => by
      let P : Polynomial qbar := if Rᵣ.M.centre j ∈ Rᵣ.M.line.holes then Polynomial.X else 0
      change P.map g = P
      unfold P
      split <;> simp)
    (fun j => Rᵣ.issuedList F bᵣ j h₀ hb a.toRingHom φ q₀)
    (fun j => Rᵣ.issuedList F bᵣ j h₀ hb (pair a).toRingHom φ q₀)

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
