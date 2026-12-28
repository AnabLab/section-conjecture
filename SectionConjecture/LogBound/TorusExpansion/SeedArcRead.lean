import SectionConjecture.LogBound.TorusExpansion.OrderedArcMarks
import SectionConjecture.LogBound.TorusExpansion.SeedPairs
import SectionConjecture.LogBound.TraceCharts.SeedRoute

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

/-- Transport the test before selecting an individual dependent marking. -/
private theorem read_at_chart {S : Bottom} {Y : Type} (r : Route S Y) (U : Coords S)
    (P : Puiseux U.Var qbar → Prop) {M N : MarkedChart S} (h : M = N)
    (conv : ∀ γ : r.Markings N U, ∀ j y, P ((γ j).1 y)) :
    ∀ γ : r.Markings M U, ∀ j y, P ((γ j).1 y) := by
  subst N
  exact conv

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original}
  {σ : Type} [Finite σ]
  {c : x.Coordinates} {b : c.Prepared o.I.u} {f : b.Fixed}
  {l : o.Charts f.π.toProjector} {u : σ → l.T.R} {ν : Parameters l.T.origin u}

attribute [local instance] PairPatch.ring PairPatch.alg

open TraceCharts LevelTorsors

variable [IsAlgClosed k]
  {nᵣ N : ℕ} {Vᵣ : Universal (target f.π.toProjector) nᵣ} {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ N Kᵣ Lᵣ}
  {Sd : Type} {Jᵣ Iᵣ Hᵣ : Sd → Type} {D : ∀ t, Bᵣ.Paths (Jᵣ t) (Iᵣ t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ι : Type} {zᵣ : ι → l.T.R}
  {C : (Centre.Paths.jointPaths D).OnCover sᵣ zᵣ σᵣ}
  (lines : SeedLines C) [∀ t, Fintype (Jᵣ t)] [∀ t, DecidableEq (Jᵣ t)]

variable {B : PairPatch l.T C.P.d (u ∘ ν.index) ν.coord} {right : ν.J → B.A}

local notation "cover" => C.P.Cover Bᵣ.ring
local notation "args" => Sum.elim (B.left ∘ u ∘ ν.index) right
local notation "vars" => ν.J ⊕ ν.J

variable [Fintype Sd] (F : ∀ t, SeedFrames (lines.line t).cage.W)
  (levels : Sd → ℕ) (e : ℕ+) (he : ∀ t, Nat.card (GL (F t).I (ZMod (2 ^ levels t))) ∣ e.val)
  (s : Sd) {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ levels s)

local notation "X₀" => SeedLine.spread (lines.line s) (SeedFrames.level (F s) b₀)
local notation "U₀" => SeedLine.seedCoords (lines.line s) (F s) b₀

set_option maxHeartbeats 400000 in
/-- The arc test on one raw joint ticket, with its actual substitution
and arbitrary translations of the frames at the named vertices. -/
theorem arc_read
    {het : (MvPolynomial.aeval (R := k) args).toRingHom.Etale}
    {d : ℕ} {js : Fin (d + 1) → Jᵣ s}
    {η K₀ D₀ R R₀ : ℝ} {Fs : Finset (lines.line s).M.D.R} {tt C₀ : ℕ}
    (h : OrderedPairPrices (X₀) B right het js (lines.line s).cusp_mem η K₀ Fs D₀ R R₀ tt C₀)
    (φ : k →+* qbar) (ξ₀ : qbar →+* PadicAlgCl p)
    (hd : ∃ a : ℕ, e.val ∣ C₀ * 2 ^ a)
    (a : Sol C.P.zeroPoint cover)
    (x₀ : SeedLines.AtOrder.joint lines F levels e he →+* qbar)
    (hx : (SeedLines.AtOrder.base lines F levels e he x₀).comp (lines.coverBase s) =
      (φ.comp a.toRingHom).comp (lines.coverBase s))
    {A Z : Type} [Fintype A] [Fintype Z] {E : IntermediateField ℚ qbar}
    {d₁ : Axes Z} {input : Axes.Inputs (d₁.right A) E vars}
    {ω : qbar →+* ℂ_[p]} {z₁ : Z → ℂ_[p]} {a₀ : A → ℂ_[p]} {eZ : Z → ℕ+} {r : Z → ℝ}
    (hσ : eZ d₁.sigma = 1) (hκ : eZ d₁.cusp = e)
    (hz : ∀ j, ‖z₁ j‖ = rad eZ r j)
    (hs : R₀ ≤ r d₁.sigma) (ht : R₀ ≤ r d₁.cusp)
    (hw : Within (Emb.ofCompleted (some ⟨p, Fact.out⟩) ω) (Sum.elim a₀ z₁) input R₀) :
    letI := coverAlgebra B cover right
    let act := input.plug ((arcLift (B := B) het φ a).increments (U₀)
      (bottomMap B cover (lines.coverBase s)))
    ∀ {q : ℕ} {Y : Type} (pr : Fin (q + 1) → Jᵣ s)
      (deck : Jᵣ s → GL (F s).I (ZMod (2 ^ levels s)))
      (sh : Fin (q + 1) → Equiv.Perm Y) (j : Fin (q + 1)) (f₀ : ((F s).level (levels s)).A),
      RunConv act ω (Sum.elim a₀ z₁)
        ((lines.sampledRoute F levels e he x₀ s h₀ hb pr deck sh j).1 f₀) := by
  let := coverAlgebra B cover right
  let act := input.plug ((arcLift (B := B) het φ a).increments (U₀)
    (bottomMap B cover (lines.coverBase s)))
  refine fun {q Y} pr deck sh => ?_
  have charts := (congrArg ((lines.line s).seedMarked (he s) h₀ hb) hx).trans
    ((lines.line s).seedMarked_atLift (he s) h₀ hb φ a)
  refine read_at_chart ((X₀).route pr sh) (U₀)
    (fun v => RunConv act ω (Sum.elim a₀ z₁) v) charts ?_
    (lines.sampledRoute F levels e he x₀ s h₀ hb pr deck sh)
  exact OrderedPairPrices.arc_marks (X₀) B right h φ ξ₀
    ((F s).level (levels s)) ((F s).reduces h₀ hb) e (he s) hd a
    (arcLift (B := B) het φ a) hσ hκ hz hs ht hw pr sh

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
