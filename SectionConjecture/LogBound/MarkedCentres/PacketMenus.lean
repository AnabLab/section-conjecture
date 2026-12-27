import SectionConjecture.LogBound.TraceCharts.OrderedMenus
import SectionConjecture.LogBound.TorusExpansion.ReferencePairs
import SectionConjecture.LogBound.MarkedCentres.GridReadings

/-!
# One pair of price menus on the actual packet

Trperiod 982–1013, trchoice 34–60 and 89–97. Use the packet's change
of coefficients on the corrected interpolation. The other list uses the
unmodified common powers. All labels and all marks in each list occur in
the support before one common cutoff for the replicas.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCentres

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {B : Disk l.T ℂ_[p]}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking AGp.Mark JointPlan PeriodBoxes Sampling

open TraceCharts
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {n N : ℕ} {V : Universal (target f.π.toProjector) n}
  {Uᵣ : ScalarOpen V.family} {Kᵣ L : Type} [Field Kᵣ] [Field L]
  [Algebra (MvPolynomial (Fin n) Uᵣ.C.R) Kᵣ] [Algebra Kᵣ L]
  {Bᵣ : TorusCharts.Centre Uᵣ N Kᵣ L} {J I Hᵣ : Type} {Dᵣ : Bᵣ.Paths J I Hᵣ}
  {σᵣ : k →+* ℂ} {sᵣ : V.family.Normalized l.T}
  {ι : Type} {zᵣ : ι → l.T.R} {Cᵣ : Dᵣ.OnCover sᵣ zᵣ σᵣ}
  {Tᵣ : Type} [CommRing Tᵣ] {pᵣ : Bᵣ.ring[X] →+* Tᵣ} {qᵣ : Tᵣ →+* Bᵣ.ring}
  {Pᵣ : PuncturedLineData Bᵣ.ring} {Q : PuncturedLineData Tᵣ}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

variable [IsDomain Tᵣ]
  {A : Type} {Y : A → Tᵣ} (R : BlockModel Cᵣ pᵣ qᵣ Pᵣ Q Y)
  {Eᵣ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ Eᵣ]
  {cᵣ : Eᵣ} {a : LegendreBlock.Pair cᵣ}

local notation "N₁" => Cᵣ.P.Cover Bᵣ.ring

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart cᵣ).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))

open LocalSplitting Receiver Receiver.Pullback InverseChart Vertical.Family
open Counterexample.Original.Charts TorusSamples TorusExpansion OperandSheets HSlots Specialize
attribute [local instance] FixedField.number
attribute [local instance] PairPatch.ring PairPatch.alg Packet.positive
attribute [local instance] PairPatch.RightData.ring PairPatch.RightData.alg

variable [DecidableEq J] [Finite J] [Nonempty J] [Finite Λ₀]
  [Finite σ] [Finite ρ] [Algebra.IsAlgebraic ℚ k]
  (ν : InverseChart.Parameters l.T.origin u)
  (patch : PairPatch l.T Cᵣ.P.d (u ∘ ν.index) ν.coord)
  (rightData : patch.RightData)
  (hz : patch.atOrigin.toRingHom.comp patch.plus.toRingHom = Cᵣ.P.zeroPoint)
  {b₀ : ℕ}

local notation "ringC" => Pullback.Cover patch.plus.toRingHom N₁
local notation "prime₀" => (Subtype.mk p Fact.out : Nat.Primes)
local notation "Towers" ls =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (ls (Prod.fst t)) (Prod.snd t))
local notation "Λ" => Division.Slots σ ρ f.π.a

variable {τ : Type} [Finite τ]
  {I₁ : Finset (PadicAlgCl p)} {K₀ : IntermediateField ℚ k} {R₁ : ℕ}
  {V₁ : TorusCharts.Values l.T τ} {A₀ : Patch T (PadicAlgCl p)}
  {hv : V₁.Fits B} {hw : Nested A₀ B} {m₀ : ℕ}
  {Q₀ : ArcInput (Reserved.points (Division.Slots σ ρ f.π.a) τ) K₀ I₁ R₁}
  {A₁ : OnTower Q₀.ground hv hw z ν m₀}

set_option maxHeartbeats 400000 in
/-- The order of choices for one H key. The two orders and the reference
pairing may vary with the packet label. The coefficient change is the one
selected for the packet. Both menus include the same stationary family. -/
def PacketMenus [Fintype σ] [Fintype ρ] (h₀ : 1 ≤ b₀) (c₂ : ℕ) : Prop :=
    ∀ {s : l.Multiple} {d₀ : LocalData A₀ z I₁ s}
      (Y₁ : TorusExpansion.Interpolation A₁ c₂ d₀) {D : s.Ring c} {W : Set (D.S → ℂ_[p])}
      {α : Rate T.forms} {K : IntermediateField ℚ k} {e₀ : ℕ} {H : D.ListOnOpen z α K e₀}
      {C₁ : ℕ} {r : Stages f C₁} {E : IntermediateField f.π.F ℂ_[p]}
      {i t q : ℕ} (P : Packet r E D B W t i q) (C : ∀ a : P.Label, Centre P a H)
      (ls : Λ₀ → ℕ)
      {Γ : P.Label → Type} [∀ a, Fintype (Γ a)] [∀ a, Nonempty (Γ a)]
      (b₂ : P.Label → Localization.Away Cᵣ.P.d →+* k)
      (ra : ∀ a, MarkingOrder (Γ a) (fun x : Sol Cᵣ.P.zeroPoint N₁ => Sol x.toRingHom (Towers ls)))
      (rb : ∀ a, MarkingOrder (Γ a) (fun x : Sol (b₂ a) N₁ => Sol x.toRingHom (Towers ls)))
      (g : qbar ≃ₐ[ℚ] qbar)
      (pair : ∀ a, Sol Cᵣ.P.zeroPoint N₁ ≃ Sol (b₂ a) N₁)
      (qb : P.Label → Sol Cᵣ.P.zeroPoint N₁ → ringC →+* qbar)
      {Z : Type} [Fintype Z] {d : Axes Z}
      (E₂ : IntermediateField ℚ qbar) (hE : ∀ a, Q₀.ground.φ a ∈ E₂)
      (eA : Option Λ → ℕ+) (e : Z → ℕ+) (δ : ν.J → Z) (hd : ∀ j, δ j ∈ d.free)
      (_ : e d.sigma = 1) {ι' : Type} [Finite ι'] (seed : ι' → SeedBase)
      (c₀ l₀ : ℕ) (C₀ : ℝ), 0 ≤ C₀ →
    let χ := fun a => (C a).ext.toQ
    let common := fun a j => g.toRingEquiv.toRingHom.comp (qb a ((pair a).symm ((rb a).base j)))
    let κ := r.round.k i
    let n₂ := ⌊(κ : ℝ) ^ 2⌋₊
    let uA := (Y₁.arcInputs (r.level i) κ hE eA e none
      (TorusExpansion.Interpolation.designated (ρ := ρ) (f := f) ν) δ hd).transport g.toRingEquiv.toRingHom
    let uB := Axes.common E₂ e δ hd
    R.OrderedMenus paths frames patch.plus.toRingHom rightData.args rightData.etale
      patch.atOrigin hz h₀ ls χ b₂ ra rb common uA uB eA e none prime₀ c₂ n₂
      (Radial.slope prime₀ c₂ (Q₀.rule.rate_nonneg ν.J A₁.growth_nonneg) n₂) seed c₀ l₀ κ C₀

omit [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- Specialize both substitutions to the chosen interpolation at the packet's level. -/
theorem packet_menus_at [Fintype σ] [Fintype ρ] (h₀ : 1 ≤ b₀) {c₂ : ℕ}
    (cut : R.OriginInks paths frames patch.plus.toRingHom rightData.args rightData.etale
      patch.atOrigin hz prime₀ b₀ c₂) :
    PacketMenus R paths frames ν patch rightData hz (Q₀ := Q₀) (A₁ := A₁) h₀ c₂ := by
  intro s d₀ Y₁ D W α K e₀ H C₁ r E i t q P C ls Γ _ _ b₂ ra rb g pair qb Z _ d E₂ hE eA e δ hd hσ
    ι' _ seed c₀ l₀ C₀ hC χ common κ n₂ uA uB
  have hk : 2 ≤ (r.round.k i : ℝ) := by
    have hn : 1 < r.round.k i := by exact_mod_cast P.size
    exact_mod_cast (show 2 ≤ r.round.k i from hn)
  exact R.ordered_menus paths frames patch.plus.toRingHom rightData.args rightData.etale
    patch.atOrigin hz h₀ cut ls χ b₂ ra rb common Q₀.rule
    (RationalRows.weight Complexity.lie) A₁.expansion.chart (Y₁.targets (r.level i))
    E₂ hE eA e none (TorusExpansion.Interpolation.designated (ρ := ρ) (f := f) ν) n₂
    (fun j => (.inl (.inl (ν.index j)) : Λ ⊕ τ)) δ hd g.toRingEquiv.toRingHom
    A₁.growth_nonneg (fun _ => Option.some_ne_none _) hσ seed c₀ l₀ hk hC

set_option maxHeartbeats 400000 in
/-- One threshold before the multiple, the interpolation and the packet. -/
theorem packet_menus [Fintype σ] [Fintype ρ] (h₀ : 1 ≤ b₀) (hp : p ≠ 2) :
    ∃ c₃ : ℕ, ∀ c₂ ≥ c₃,
      PacketMenus R paths frames ν patch rightData hz (Q₀ := Q₀) (A₁ := A₁) h₀ c₂ := by
  refine (R.origin_inks paths frames patch.plus.toRingHom rightData.args rightData.etale
    patch.atOrigin hz b₀ (p₁ := prime₀) hp).elim fun c₃ cut => ⟨c₃, fun c₂ hc => ?_⟩
  exact packet_menus_at R paths frames ν patch rightData hz (Q₀ := Q₀) (A₁ := A₁) h₀ (cut c₂ hc)

end SectionConjecture.LogBound.MarkedCentres
end
