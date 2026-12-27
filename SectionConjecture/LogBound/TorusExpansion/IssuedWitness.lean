import SectionConjecture.LogBound.TraceCharts.IssuedRooted
import SectionConjecture.LogBound.TorusExpansion.LevelWitnesses
import SectionConjecture.LogBound.TraceCharts.PairScale

/-!
# Receiver matching on the actual issued factors

Proof-MarkedFibres, “Equality of germs and weights”, and
Proof-InternalSpecialization §1. Use the prescribed ink at the arc
lift and the one-vertex rootedness test at the paired common lift.
Each side keeps all original indices of the issued frame.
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

set_option maxHeartbeats 400000 in
/-- Specialize the witness at the two lifts of one fixed pairing. Both full
lists are indexed by solutions over the original field. The auxiliary tuple
can depend on the level and is shared by every lift at that level. -/
def LevelsAt.issuedWitness (q₀ : Rᵣ.M.D.R →+* qbar)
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
    LevelWitness (rootData (L := L) ξ z' t eJ θ actual trunc pow_time pow_error) :=
  letI _fa : ∀ j, Fintype (Sol a.toRingHom (Rᵣ.sheet F bᵣ j)) := fun j =>
    @Fintype.ofFinite _ (Rᵣ.issued_finite F bᵣ j a.toRingHom)
  letI _fb : ∀ j, Fintype (Sol (pair a).toRingHom (Rᵣ.sheet F bᵣ j)) := fun j =>
    @Fintype.ofFinite _ (Rᵣ.issued_finite F bᵣ j (pair a).toRingHom)
  haveI _ha : ∀ j, Nonempty (Sol a.toRingHom (Rᵣ.sheet F bᵣ j)) := fun j =>
    Rᵣ.issued_nonempty F bᵣ j a.toRingHom χ
  haveI _hc : ∀ j, Nonempty (Sol (pair a).toRingHom (Rᵣ.sheet F bᵣ j)) := fun j =>
    Rᵣ.issued_nonempty F bᵣ j (pair a).toRingHom χ
  hL.witness haux t eJ θ actual trunc pow_time pow_error (Rᵣ.marked F h₀ hb q₀)
    Jᵣ Rᵣ.M.centre (fun j => if Rᵣ.M.centre j ∈ Rᵣ.M.line.holes then Polynomial.X else 0)
    (fun j => Sol a.toRingHom (Rᵣ.sheet F bᵣ j))
    (fun j => Sol (pair a).toRingHom (Rᵣ.sheet F bᵣ j))
    (fun j => Rᵣ.issuedList F bᵣ j h₀ hb a.toRingHom χ q₀)
    (fun j => Rᵣ.issuedList F bᵣ j h₀ hb (pair a).toRingHom χ q₀)
    (fun prop hprop j δ i g =>
      Rᵣ.sampledList_of_lit F bᵣ j h₀ hb (χ.comp a.toRingHom) q₀ hlit prop hprop (δ.map χ) i g)
    (fun s' hkeep j δ i g =>
      Rᵣ.issuedList_rooted F bᵣ j h₀ hb (pair a).toRingHom χ q₀ s' hkeep δ i g)

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
