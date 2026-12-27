import SectionConjecture.LogBound.TorusExpansion.ArcCutoff
import SectionConjecture.LogBound.TorusExpansion.IssuedLevels
import SectionConjecture.LogBound.TraceCharts.IssuedList

/-!
# Convergence of the issued arc at the observed roots

Proof-InternalSpecialization §1. The corrected tuple gives the input test
after the packet change of coefficients. Use the uniform origin price at
that embedding and keep the roots fixed.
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

variable [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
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

variable {R₀ ε : ℝ} {θ : ℂ_[p]} {g : qbar →+* qbar} {ω : qbar →+* ℂ_[p]}

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- Both the time and every error come from the same corrected tuple. -/
theorem at_packet_roots (hω : place ξ = ω.comp g)
    (hz : Corrected ⟨p, Fact.out⟩ c₀ ⌊h ^ 2⌋₊ R₀ h ε ((localPlace ξ).cHom.comp Q.ground.φ)
      (Y.arc n ∘ fun j => .inl (.inl (ν.index j))) t err eJ θ
      (fun i => (localPlace ξ).cHom (χ (v (u (ν.index i))))) z')
    (z₁ : L → ℂ_[p]) {r : L → ℝ}
    (hr : ∀ j, ‖z₁ j‖ = rad eL r j) (hδ : ∀ j, R₀ ≤ r (Δ j)) :
    Within (Emb.ofCompleted (some ⟨p, Fact.out⟩) ω) (Sum.elim z' z₁)
      ((arcInputs Y n h hE eJ eL t err Δ hd).transport g) R₀ := by
  let slot : ν.J → Slots σ ρ f.π.a ⊕ τ := fun j => .inl (.inl (ν.index j))
  exact Corrected.packet_within Q.rule (RationalRows.weight Complexity.lie) c₀
    A.expansion.chart (Y.targets n) hE eJ eL t err ⌊h ^ 2⌋₊ slot Δ hd A.growth_nonneg
    g hω hz hr hδ

local notation "args" => Sum.elim (B.left ∘ u ∘ ν.index) right
local notation "vars" => ν.J ⊕ ν.J

omit [Finite σ] [Algebra.IsAlgebraic ℚ k] [DecidableEq Jᵣ] [Fintype Jᵣ]
  [Module.Finite (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)] in
set_option maxHeartbeats 400000 in
/-- Specialize the actual one-vertex list at each occurrence. Its deck
translation changes the test function on the level torsor. -/
theorem issued_arc_at
    {het : (MvPolynomial.aeval (R := k) args).toRingHom.Etale}
    {m₁ : ℕ} {j : Fin (m₁ + 1) → Jᵣ} {η K₂ D₂ R₂ : ℝ}
    {T₂ : Finset Rᵣ.M.D.R} {t₂ : ℕ}
    (budget : PairPrices X₀ B right het j Rᵣ.cusp_mem η K₂ T₂ D₂ R₂ R₀ t₂)
    (φ : k →+* qbar) (ξ₀ : qbar →+* PadicAlgCl p) (a : Sol C.P.zeroPoint cover)
    (l₀ : letI := coverAlgebra B cover right;
          Lift k (arcCentre B cover p₀ hp₀ φ a) (some : vars → Option vars))
    {input : Axes.Inputs (b'.right J) E₀ vars} {z₁ : L → ℂ_[p]} {r : L → ℝ}
    (hσ : eL b'.sigma = 1)
    (hκ : eL b'.cusp = ((X₀).levelAt φ a Rᵣ.cusp_mem (F.level bᵣ) (F.reduces h₀ hb)).e)
    (hz : ∀ j, ‖z₁ j‖ = rad eL r j)
    (hs : R₀ ≤ r b'.sigma) (ht : R₀ ≤ r b'.cusp)
    (hw : Within (Emb.ofCompleted (some ⟨p, Fact.out⟩) ω) (Sum.elim z' z₁) input R₀)
    (q₀ : Rᵣ.M.D.R →+* qbar) (j₁ : Jᵣ)
    (β : Sol a.toRingHom (Rᵣ.sheet F bᵣ j₁))
    (shift : (Rᵣ.marked F h₀ hb q₀).G) (y : (Rᵣ.marked F h₀ hb q₀).F.A) :
    letI := coverAlgebra B cover right
    let π := bottomMap B cover Rᵣ.coverBase
    RunConv (input.plug (l₀.increments U₀ π)) ω (Sum.elim z' z₁)
      ((Rᵣ.marked F h₀ hb q₀).F.push shift
        ((Rᵣ.issuedList F bᵣ j₁ h₀ hb a.toRingHom φ q₀).γ β 0) y) := by
  let := coverAlgebra B cover right
  have hprice := PairPrices.arc_marks X₀ B right budget φ ξ₀ (F.level bᵣ) (F.reduces h₀ hb)
    a l₀ hσ hκ hz hs ht hw (q := 0) (Y := Unit)
  exact hprice (fun _ => j₁) (fun _ => Equiv.refl Unit)
    (fun _ => Rᵣ.sampledVertex F bᵣ j₁ h₀ hb (φ.comp a.toRingHom) (β.map φ))
    0 ((Rᵣ.marked F h₀ hb q₀).F.act shift⁻¹ y)

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
