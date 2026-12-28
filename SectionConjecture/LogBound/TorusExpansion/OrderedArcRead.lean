import SectionConjecture.LogBound.TorusExpansion.SeedArcRead
import SectionConjecture.LogBound.LocalSplitting.ActualInputs
import SectionConjecture.LogBound.TraceCharts.OrderedSheets

/-!
# The actual corrected tuple on one ordered arc ticket

The second summand retains its given radii. Some of the errors in
the first summand may be zero. The slot order precedes evaluation.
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
  {Y : Interpolation A c₀ d} {n : ℕ} {v : l.T.R →ₐ[k] k} {χ : k →+* qbar}
  {ξ : qbar →+* PadicAlgCl p} {h : ℝ}
  {J L : Type} [Fintype J] [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
  {hE : ∀ x, Q.ground.φ x ∈ E₀} {eJ : J → ℕ+} {eL : L → ℕ+} {t : J} {err : ν.J ↪ J}
  {Δ : ν.J → L} {hd : ∀ i, Δ i ∈ b'.free}
  {z' : J → ℂ_[p]}
local notation "cover" => C.P.Cover Bᵣ.ring
variable [Fintype Sd] (F : ∀ i, SeedFrames (lines.line i).cage.W)
    (levels : Sd → ℕ) (e : ℕ+)
    (he : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e.val)
    (sd : Sd) {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ levels sd)

local notation "X₀" => SeedLine.spread (lines.line sd) (SeedFrames.level (F sd) b₀)
local notation "U₀" => SeedLine.seedCoords (lines.line sd) (F sd) b₀
local notation "joint₀" => SeedLines.AtOrder.joint lines F levels e he

set_option maxHeartbeats 400000 in
/-- Apply the arc estimate at every named vertex of this sheet,
allowing arbitrary deck changes and a repeated itinerary. -/
theorem ordered_arc_read
    (het : (MvPolynomial.aeval (R := k) (Sum.elim (B.left ∘ u ∘ ν.index) right)).toRingHom.Etale)
    {d₀ : ℕ} {js : Fin (d₀ + 1) → Jᵣ sd}
    {η K₁ D₀ R₁ R₀ : ℝ} {Fs : Finset (lines.line sd).M.D.R} {tt C₀ : ℕ}
    (prices : OrderedPairPrices (X₀) B right het js (lines.line sd).cusp_mem η K₁ Fs D₀ R₁ R₀ tt C₀)
    (dvd : ∃ a : ℕ, e.val ∣ C₀ * 2 ^ a)
    {Γ : Type} [Fintype Γ] [Nonempty Γ]
    (ord : MarkingOrder Γ (fun x : Sol C.P.zeroPoint cover => Sol x.toRingHom (joint₀)))
    (i : Fin ord.marks) (φ : k →+* qbar)
    (g : qbar →+* qbar) (ω : qbar →+* ℂ_[p]) (hω : place ξ = ω.comp g)
    {ε : ℝ} {r : L → ℝ} {z₁ : L → ℂ_[p]}
    (hσ : eL b'.sigma = 1) (hκ : eL b'.cusp = e)
    (hz : ∀ j, ‖z₁ j‖ = rad eL r j)
    (hs : R₀ ≤ r b'.sigma) (ht : R₀ ≤ r b'.cusp) (hδ : ∀ j, R₀ ≤ r (Δ j))
    (corr : Corrected ⟨p, Fact.out⟩ c₀ ⌊h ^ 2⌋₊ R₀ h ε ((place ξ).comp Q.ground.φ)
      (Y.arc n ∘ fun j => .inl (.inl (ν.index j))) t err eJ (algebraMap k ℂ_[p] Q.rule.t.val)
      (fun j => place ξ (χ (v (u (ν.index j))))) z') :
    letI := coverAlgebra B cover right
    let input := (arcInputs Y n h hE eJ eL t err Δ hd).transport g
    let sheet := orderedSheet C.P.zeroPoint φ ord i
    let act := input.plug ((arcLift (B := B) het φ (ord.base (ord.lift i))).increments
      (U₀) (bottomMap B cover (lines.coverBase sd)))
    ∀ {q : ℕ} {Z : Type} (pr : Fin (q + 1) → Jᵣ sd)
      (deck : Jᵣ sd → GL (F sd).I (ZMod (2 ^ levels sd)))
      (sh : Fin (q + 1) → Equiv.Perm Z) (j : Fin (q + 1)) (f₀ : ((F sd).level (levels sd)).A),
      RunConv act ω (Sum.elim z' z₁)
        ((lines.sampledRoute F levels e he sheet sd h₀ hb pr deck sh j).1 f₀) := by
  have hw := Receiver.Corrected.packet_within Q.rule (RationalRows.weight Complexity.lie) c₀
    A.expansion.chart (Y.targets n) hE eJ eL t err ⌊h ^ 2⌋₊
    (fun j => (.inl (.inl (ν.index j)) : Slots σ ρ f.π.a ⊕ τ)) Δ hd A.growth_nonneg g hω corr
    hz hδ
  refine fun {q Z} pr deck sh j f₀ => ?_
  exact arc_read lines F levels e he sd h₀ hb prices φ ξ dvd (ord.base (ord.lift i))
    (orderedSheet C.P.zeroPoint φ ord i)
    (congrArg (fun f => f.comp (lines.coverBase sd)) (orderedSheet_cover C.P.zeroPoint φ ord i))
    hσ hκ hz hs ht hw pr deck sh j f₀

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
