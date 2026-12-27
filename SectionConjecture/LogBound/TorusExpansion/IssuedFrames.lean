import SectionConjecture.LogBound.TorusExpansion.PairPrice
import SectionConjecture.LogBound.TorusExpansion.IssuedLevels

/-!
# One pairing on all issued frames

Proof-InternalSpecialization §1. At the live draw use a single
successful pairing. Even unused factors in the two frame products
must be matched over the same pair of base lifts.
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
local notation "args" => Sum.elim (B.left ∘ u ∘ ν.index) right

variable {Γ₀ : Type} [Group Γ₀] [Finite Γ₀] (F₀ : Torsor Rᵣ.M.line.B Γ₀)
local notation "wc₀" => Rᵣ.M.D.coords Rᵣ.M.line Rᵣ.M.cusp F₀

omit [Fintype Jᵣ] [DecidableEq Jᵣ] in
set_option maxHeartbeats 400000 in
/-- Choose one ink before each auxiliary tuple. The tuples may depend
on the block but the same tuple serves every sheet over it. -/
theorem Pairs.atIssuedFrames {R₀ ε η : ℝ} {θ : ℂ_[p]}
    (hz : Corrected ⟨p, Fact.out⟩ c₀ ⌊h ^ 2⌋₊ R₀ h ε ((localPlace ξ).cHom.comp Q.ground.φ)
      (Y.arc n ∘ fun j => .inl (.inl (ν.index j))) t err eJ θ
      (fun i => (localPlace ξ).cHom (χ (v (u (ν.index i))))) z')
    (hP : Pairs B cover p₀ hp₀ right Y n v χ ξ R₀ h η wc₀ Rᵣ.coverBase
      hE eJ eL t err Δ hd E₁ z')
    (w₀ : arcSol → Ink (wc₀).Var)
    (price : PairPriced B cover p₀ hp₀ right χ ξ R₀ η wc₀ Rᵣ.coverBase w₀)
    {het : (MvPolynomial.aeval (R := k) args).toRingHom.Etale}
    {m₁ : ℕ} {j : Fin (m₁ + 1) → Jᵣ}
    (budgets : ∀ i : Λ, ∃ (K₂ : ℝ) (T₂ : Finset Rᵣ.M.D.R) (D₂ R₂ : ℝ),
      PairPrices (xAt i) B right het j Rᵣ.cusp_mem η K₂ T₂ D₂ R₂ R₀ c₀) :
    ∃ (pair : arcSol ≃ commonSol) (w : ∀ i : Λ, arcSol → Ink (uAt i).Var)
      (aux : Λ → L → ℂ_[p]),
      (∀ i a, LevelsAt B cover p₀ hp₀ right Y n v χ ξ h (uAt i) Rᵣ.coverBase
        hE eJ eL t err Δ hd E₁ z' (w i a) (aux i) hdv pair a) ∧
      (∀ (i : Λ) (a : arcSol) {e : ℕ} {Z : Type} (js : Fin (e + 1) → Jᵣ)
        (sh : Fin (e + 1) → Equiv.Perm Z)
        (γ : ((xAt i).route js sh).Markings
          ((xAt i).levelAt χ a Rᵣ.cusp_mem ((frames i).level (levels i))
            ((frames i).reduces h₀ (hb i))) (uAt i)),
        Lit (w i a) ((xAt i).route js sh) γ) ∧
      ∀ i y, aux i y ≠ 0 := by
  obtain ⟨_, pair, all⟩ := Pairs.issuedLevels Rᵣ F₀ hz hP w₀ price
  choose K₂ T₂ D₂ R₂ good using budgets
  choose w grade lit using fun i =>
    good i χ ((frames i).level (levels i)) ((frames i).reduces h₀ (hb i))
  choose aux nonzero same using fun i =>
    all ((frames i).level b₀) (w i) (grade i ξ)
  exact ⟨pair, w, aux, same, fun i a _ _ => (lit i a).2.1, nonzero⟩

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
