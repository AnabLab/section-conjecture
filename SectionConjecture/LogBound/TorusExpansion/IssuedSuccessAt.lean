import SectionConjecture.LogBound.TorusExpansion.IssuedWitnessAt
import SectionConjecture.LogBound.TraceCharts.IssuedOrder

/-!
# One receiver pairing for every issued copy

Proof-InternalSpecialization §1. The same pair of lifts is used at
all levels, including repeats. The two orders supplied by `atIssue`
use the original geometric enumeration. Neither order is selected by
the receiver. The reference pairing used for the common list may differ
from the pairing selected at the successful draw.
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
  {aᵣ : LegendreBlock.Pair cᵣ}
  {b₀ : ℕ} (h₀ : 1 ≤ b₀)
  [Fintype Jᵣ] [DecidableEq Jᵣ]

variable {B : PairPatch l.T C.P.d (u ∘ ν.index) ν.coord} {right : ν.J → B.A}
  {Y : Interpolation A c₀ d} {n : ℕ} {v : l.T.R →ₐ[k] k} {χ : k →+* qbar}
  {ξ : qbar →+* PadicAlgCl p} {h : ℝ}
  {J L : Type} [Fintype J] [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
  {hE : ∀ x, Q.ground.φ x ∈ E₀} {eJ : J → ℕ+} {eL : L → ℕ+} {t : J} {err : ν.J ↪ J}
  {Δ : ν.J → L} {hd : ∀ i, Δ i ∈ b'.free} {E₁ : IntermediateField ℚ qbar}
  {z' : J → ℂ_[p]} {hdv : IsUnit (v C.P.d)}

local notation "cover" => C.P.Cover Bᵣ.ring
local notation "p₀" => Fractions.lift C.P.d l.T.origin (isUnit_iff_ne_zero.mpr C.P.regular)
local notation "hp₀" => OverSpread.pair_zero (C := C) B
local notation "arcSol" => Sol C.P.zeroPoint cover
local notation "commonSol" => Sol (AlgHom.toRingHom (Fractions.lift C.P.d v hdv)) cover

variable {Λ : Type} (paths : Λ → Pass Rᵣ.cage.W (chart cᵣ).U)
    (frames : ∀ i, BlockFrames Rᵣ.cage aᵣ (paths i)) (levels : Λ → ℕ)
    (hb : ∀ i, b₀ ≤ levels i)

local notation "uAt" i => Rᵣ.M.D.coords Rᵣ.M.line Rᵣ.M.cusp (BlockFrames.level (frames i) b₀)
local notation "xAt" i => Rᵣ.spread (BlockFrames.level (frames i) b₀)
local notation "sAt" i => Rᵣ.sheet (frames i) (levels i)


local notation "ringC" => Pullback.Cover B.plus.toRingHom cover
local notation "inc" => algebraMap B.A ringC
local notation "vars" => ν.J ⊕ ν.J
local notation "args" => Sum.elim (B.left ∘ u ∘ ν.index) right

set_option maxHeartbeats 400000 in
/-- Assemble the receiver lists in the original orders. Use `Pairs.all_levels`
or `Pairs.toAt` once, then specialize at all the issued levels. The pair in
the input of `hL` is fixed outside the quantifier over copies. -/
def issuedSuccessAt (q₀ : Λ → Rᵣ.M.D.R →+* qbar) (pair : arcSol ≃ commonSol)
    {w : ∀ i : Λ, arcSol → Ink (uAt i).Var} {aux : Λ → L → ℂ_[p]}
    (hL : ∀ i a, LevelsAt B cover p₀ hp₀ right Y n v χ ξ h (uAt i) Rᵣ.coverBase
      hE eJ eL t err Δ hd E₁ z' (w i a) (aux i) hdv pair a)
    (hlit : ∀ (i : Λ) (a : arcSol) {e : ℕ} {Z : Type} (js : Fin (e + 1) → Jᵣ)
      (sh : Fin (e + 1) → Equiv.Perm Z)
      (γ : ((xAt i).route js sh).Markings
        ((xAt i).levelAt χ a Rᵣ.cusp_mem ((frames i).level (levels i))
          ((frames i).reduces h₀ (hb i))) (uAt i)),
      Lit (w i a) ((xAt i).route js sh) γ)
    (haux : ∀ i y, aux i y ≠ 0) (θ : ℂ_[p]) (actual trunc : J → ℂ_[p])
    (pow_time : z' t ^ (eJ t : ℕ) = θ)
    (pow_error : ∀ y, y ≠ t → z' y ^ (eJ y : ℕ) = actual y - trunc y)
    (g : qbar →+* qbar) (φ : k →+* qbar) (hφ : φ = g.comp χ)
    (ω : qbar →+* ℂ_[p]) (hω : place ξ = ω.comp g)
    (het : (MvPolynomial.aeval (R := k) args).toRingHom.Etale)
    (hopen : AlgebraicGeometry.IsOpenImmersion (pairMap l.T B.left B.right))
    (ref : arcSol ≃ commonSol) (pt : arcSol → ringC →+* qbar)
    (hl : ∀ a, (pt a).comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom)
    (hr : ∀ a, (pt a).comp ((inc).comp B.right.toRingHom) = χ.comp l.T.origin.toRingHom)
    (hi : ∀ a, (pt a).comp (fromCover B.plus.toRingHom cover) = χ.comp (ref a).toRingHom)
    (ℓ₀ : letI := coverAlgebra B cover right;
          ∀ a : arcSol, Lift k (arcCentre B cover p₀ hp₀ φ a) (some : vars → Option vars))
    (ℓ₁ : letI := coverAlgebra B cover right;
          ∀ o : commonSol, Lift k (g.comp (pt (ref.symm o))) (freeze : vars → Option ν.J))
    {Γ : Type} (baseA : Γ ≃ arcSol) (baseB : Γ ≃ commonSol) {count windows : ℕ}
    (common : Fin count ≃
      (Σ g : Γ, ∀ i j, Sol (baseB g).toRingHom ((sAt i) j)) × Fin windows)
    (arc : Fin count ≃
      (Σ g : Γ, ∀ i j, Sol (baseA g).toRingHom ((sAt i) j)) × Fin windows) :
    SuccessWitness p count where
  R := (rootData (L := L) ξ z' t eJ θ actual trunc pow_time pow_error).atPlace ω
  Oa := arcSol
  Ob := commonSol
  pair := pair
  Λ := Λ
  level o i := LevelsAt.issuedWitnessAt Rᵣ (frames i) h₀ (hb i) (q₀ i) (hL i (pair.symm o))
    (hlit i (pair.symm o)) (haux i) θ actual trunc pow_time pow_error
    g φ hφ ω hω het hopen (pt (ref.symm o)) (hl _) (hr _)
    ((hi _).trans (congrArg (fun x : commonSol => χ.comp x.toRingHom)
      ((ref.apply_symm_apply o).trans (pair.apply_symm_apply o).symm)))
    (ℓ₀ (pair.symm o)) (ℓ₁ o)
  windows := windows
  oa := reindexIssued (E := cover) (k := k) (fun i j => (sAt i) j) baseB (fun x => x.toRingHom)
    (fun o => pair (pair.symm o)) pair.apply_symm_apply common
  ob := reindexIssued (E := cover) (k := k) (fun i j => (sAt i) j) baseA (fun x => x.toRingHom)
    (fun o => pair.symm (pair o)) pair.symm_apply_apply arc

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
