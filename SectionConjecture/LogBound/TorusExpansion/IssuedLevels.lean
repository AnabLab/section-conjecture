import SectionConjecture.LogBound.TorusExpansion.PairedLevels
import SectionConjecture.LogBound.TraceCharts.BlockRooms
import SectionConjecture.LogBound.TraceCharts.PairScale

/-!
# A single pairing before varying the bottom frames

Proof-MarkedFibres, “Equality of germs and weights”. The bottom
frame may depend on the pass through the block. The receiver pair
depends only on the base chart and its two maps. Choose the pair
before the pass and price each level separately.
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

variable
  {nᵣ N : ℕ} {Vᵣ : Universal (target f.π.toProjector) nᵣ} {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ N Kᵣ Lᵣ}
  {Jᵣ Iᵣ Hᵣ : Type} {D : Bᵣ.Paths Jᵣ Iᵣ Hᵣ}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ι : Type} {zᵣ : ι → l.T.R}
  {C : D.OnCover sᵣ zᵣ σᵣ}
  [Module.Finite (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
  {Tᵣ : Type} [CommRing Tᵣ]
  {pᵣ : Polynomial Bᵣ.ring →+* Tᵣ} {qᵣ : Tᵣ →+* Bᵣ.ring}
  {Pᵣ : PuncturedLineData Bᵣ.ring} {Qᵣ : PuncturedLineData Tᵣ}
  {Aᵣ : Type} {Yᵣ : Aᵣ → Tᵣ} (Rᵣ : BlockModel C pᵣ qᵣ Pᵣ Qᵣ Yᵣ)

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

local notation "wc" F => Rᵣ.M.D.coords Rᵣ.M.line Rᵣ.M.cusp F

variable {Γ : Type} [Group Γ] [Finite Γ] (F : Torsor Rᵣ.M.line.B Γ)

omit [Module.Finite (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)] in
set_option maxHeartbeats 400000 in
/-- The substitution and Taylor series in `PairsAt` read only the
coordinate tuple of the chart. Changing the bottom torsor preserves them. -/
theorem PairsAt.onBottom {Γ' : Type} [Group Γ'] [Finite Γ'] (F' : Torsor Rᵣ.M.line.B Γ')
    {pair : arcSol ≃ Sol (Fractions.lift C.P.d v hdv).toRingHom cover} {a : arcSol}
    (ha : PairsAt B cover p₀ hp₀ right Y n v χ ξ h (wc F) Rᵣ.coverBase
      hE eJ eL t err Δ hd E₁ z' hdv pair a) :
    PairsAt B cover p₀ hp₀ right Y n v χ ξ h (wc F') Rᵣ.coverBase
      hE eJ eL t err Δ hd E₁ z' hdv pair a :=
  ha

set_option maxHeartbeats 400000 in
/-- Fix the outer bijection once. For every bottom frame and priced ink
obtain an auxiliary tuple that works for all lifts of that level. -/
theorem Pairs.issuedLevels {R₀ ε η : ℝ} {θ : ℂ_[p]}
    (hz : Corrected ⟨p, Fact.out⟩ c₀ ⌊h ^ 2⌋₊ R₀ h ε ((localPlace ξ).cHom.comp Q.ground.φ)
      (Y.arc n ∘ fun j => .inl (.inl (ν.index j))) t err eJ θ
      (fun i => (localPlace ξ).cHom (χ (v (u (ν.index i))))) z')
    (hP : Pairs B cover p₀ hp₀ right Y n v χ ξ R₀ h η (wc F) Rᵣ.coverBase
      hE eJ eL t err Δ hd E₁ z')
    (w : arcSol → Ink (wc F).Var)
    (price : PairPriced B cover p₀ hp₀ right χ ξ R₀ η (wc F) Rᵣ.coverBase w) :
    ∃ hdv : IsUnit (v C.P.d),
    ∃ pair : arcSol ≃ Sol (Fractions.lift C.P.d v hdv).toRingHom cover,
    ∀ {Γ' : Type} [Group Γ'] [Finite Γ'] (F' : Torsor Rᵣ.M.line.B Γ')
      (w' : arcSol → Ink (wc F').Var),
      PairPriced B cover p₀ hp₀ right χ ξ R₀ η (wc F') Rᵣ.coverBase w' →
    ∃ aux : L → ℂ_[p], (∀ y, aux y ≠ 0) ∧
    ∀ a, LevelsAt B cover p₀ hp₀ right Y n v χ ξ h (wc F') Rᵣ.coverBase
      hE eJ eL t err Δ hd E₁ z' (w' a) aux hdv pair a :=
  (Pairs.toAt B cover p₀ hp₀ right Y n v χ ξ (wc F) Rᵣ.coverBase
    hE eJ eL t err Δ hd E₁ z' hP w price).elim fun hdv hx =>
    hx.elim fun pair hp => ⟨hdv, pair, by
      intro Γ' _ _ F' w' price'
      exact (PairPriced.marks B cover p₀ hp₀ right Y n v χ ξ (wc F') Rᵣ.coverBase
        hE eJ eL t err Δ hd z' hz w' price').elim fun aux hb =>
        ⟨aux, hb.1, fun a => PairsAt.levels B cover p₀ hp₀ right Y n v χ ξ (wc F')
          Rᵣ.coverBase Rᵣ.coverBase_sigma hE eJ eL t err Δ hd E₁ z' (w' a) aux hb.1 hdv pair a
          (hb.2 a) (PairsAt.onBottom Rᵣ F F' (hp a))⟩⟩

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
