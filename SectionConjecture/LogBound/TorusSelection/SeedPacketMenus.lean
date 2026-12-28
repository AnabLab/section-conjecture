import SectionConjecture.LogBound.TorusSelection.ModelSite
import SectionConjecture.LogBound.TraceCharts.SeedOrdered

/-!
# The packet menus of all seeds, as the menus of the local site

Trperiod 982–1013, trchoice 34–60 and 89–97. The seed form of
`MarkedCentres.PacketMenus`: the two ordered menus of all seeds of a joint
cover at the data of one H key, through the joint root order of the seeds'
frames at any levels. The receiver data are those of the mixed patch of the
local site: `m = patch.plus`, its right data and the pair origin.

One threshold `c₃` (from `SeedLines.origin_inks`, for the odd bound `C₀` and the
odd prime `p`) serves all seeds, all levels, every joint root order whose odd
part divides `C₀`, every packet and every interpolation. It is chosen after the
mixed patch and before `Q` and `A`, so `seedMenus` is a valid `Menus` input of
`local_seeds` (`local_seeds_menus`) and of `local_task_seeds`
(`local_task_seed_menus`). `opens_seeds` holds for any menus. So Local and Opens
keep no named input of their own besides the seed realization (`r`, `Ls`, `F`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts
open AV.Local Vertical.Coefficients RowAssembly
open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

namespace Coverage

open TorusLevels OAI.NumberTheory.Transcendence.Groups
open TorusExpansion TorusSamples
open OAI.NumberTheory.Transcendence.Arith
open Marking AGp.Mark JointPlan PeriodBoxes Sampling MarkedDraws
open TraceCharts
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Polynomial MarkedCentres
open TorusCharts MarkedCharts LevelTorsors LegendreBlock
open LocalSplitting Receiver Receiver.Pullback InverseChart
open MovingGates OperandSheets HSlots
open scoped Classical

attribute [local instance] Packet.ground Packet.tower Packet.positive FixedField.number
attribute [local instance] PairPatch.ring PairPatch.alg
attribute [local instance] PairPatch.RightData.ring PairPatch.RightData.alg

variable {e : Setup l}

variable {nᵣ Nᵣ : ℕ} {Vᵣ : Universal (Projection.Geometry.target f.π.toProjector) nᵣ}
  {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ Nᵣ Kᵣ Lᵣ}
  {ϑ : Type} {Jᵣ Iᵣ Hᵣ : ϑ → Type} {Dᵣ : ∀ t, Bᵣ.Paths (Jᵣ t) (Iᵣ t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ιᵣ : Type} {zᵣ : ιᵣ → l.T.R}
  {r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ} (Ls : SeedLines r)
  {Λ : Type} (F : Ls.Frames Λ)
  [Fintype ϑ] [DecidableEq ϑ] [∀ t, Fintype (Jᵣ t)] [∀ t, DecidableEq (Jᵣ t)]

local notation "N₁" => r.P.Cover Bᵣ.ring
local notation "prime₀" => (Subtype.mk p Fact.out : Nat.Primes)
local notation "Slots₀" => Division.Slots e.Y e.Y f.π.a

section Patch

variable (ν : InverseChart.Parameters l.T.origin (fun g : e.Y => g.val))
  (patch : PairPatch l.T r.P.d ((fun g : e.Y => g.val) ∘ ν.index) ν.coord)
  (right : patch.RightData)

local notation "ringC" => Pullback.Cover patch.plus.toRingHom N₁

set_option maxHeartbeats 400000 in
/-- **The packet menus of all seeds at one order.** For every disk, arc input, tower,
interpolation and packet of one H key, every choice of levels of the seeds' frames and
every joint root order `e₀` whose odd part divides `C₀`: both ordered menus of the seeds
at the packet's coefficient change, at bottom level `b₀ = 1` and the prime `p`. -/
def SeedPacketMenus (C₀ : ℕ) (c₂ : ℕ) : Prop :=
  ∀ {T : Division.Tower l.sectionAtZero (fun g : e.Y => g.val)} {B : Disk l.T ℂ_[p]}
    {τ : Type} [Finite τ] {I₁ : Finset (PadicAlgCl p)} {K₀ : IntermediateField ℚ k} {R₁ : ℕ}
    {V₁ : TorusCharts.Values l.T τ} {A₀ : Patch T (PadicAlgCl p)}
    {hv : V₁.Fits B} {hw : Nested A₀ B} {m₀ : ℕ}
    {Q₀ : ArcInput (Reserved.points Slots₀ τ) K₀ I₁ R₁}
    {A₁ : OnTower Q₀.ground hv hw (fun g : e.Y => g.val) ν m₀}
    {s : l.Multiple} {d₀ : LocalData A₀ (fun g : e.Y => g.val) I₁ s}
    (Y₁ : TorusExpansion.Interpolation A₁ c₂ d₀) {D : s.Ring c} {W : Set (D.S → ℂ_[p])}
    {α : Complexity.Rate T.forms} {K : IntermediateField ℚ k} {e₁ : ℕ}
    {H : D.ListOnOpen (fun g : e.Y => g.val) α K e₁}
    {C₁ : ℕ} {rs : Stages f C₁} {E : IntermediateField f.π.F ℂ_[p]}
    {i t q : ℕ} (P : Packet rs E D B W t i q) (C : ∀ a : P.Label, MarkedCentres.Centre P a H)
    (levels : ϑ → ℕ) (e₀ : ℕ+)
    (he₀ : ∀ t, Nat.card (GL (F.frames t).I (ZMod (2 ^ levels t))) ∣ e₀.val),
    (∃ n : ℕ, e₀.val ∣ C₀ * 2 ^ n) →
    ∀ {Γ : P.Label → Type} [∀ a, Fintype (Γ a)] [∀ a, Nonempty (Γ a)]
      (b₂ : P.Label → Localization.Away r.P.d →+* k)
      (ra : ∀ a, MarkingOrder (Γ a) (fun x : Sol r.P.zeroPoint N₁ =>
        Sol x.toRingHom (SeedLines.AtOrder.joint Ls F.frames levels e₀ he₀)))
      (rb : ∀ a, MarkingOrder (Γ a) (fun x : Sol (b₂ a) N₁ =>
        Sol x.toRingHom (SeedLines.AtOrder.joint Ls F.frames levels e₀ he₀)))
      (g : qbar ≃ₐ[ℚ] qbar)
      (pair : ∀ a, Sol r.P.zeroPoint N₁ ≃ Sol (b₂ a) N₁)
      (qb : P.Label → Sol r.P.zeroPoint N₁ → ringC →+* qbar)
      {Z : Type} [Fintype Z] {d : Axes Z}
      (E₂ : IntermediateField ℚ qbar) (hE : ∀ a, Q₀.ground.φ a ∈ E₂)
      (eA : Option Slots₀ → ℕ+) (eZ : Z → ℕ+) (δ : ν.J → Z) (hd : ∀ j, δ j ∈ d.free)
      (_ : eZ d.sigma = 1) {ι' : Type} [Finite ι'] (seed : ι' → SeedBase)
      (c₀ l₀ : ℕ) (C₂ : ℝ), 0 ≤ C₂ →
    let χ := fun a => (C a).ext.toQ
    let common := fun a j => g.toRingEquiv.toRingHom.comp (qb a ((pair a).symm ((rb a).base j)))
    let κ := rs.round.k i
    let n₂ := ⌊(κ : ℝ) ^ 2⌋₊
    let uA := (Y₁.arcInputs (rs.level i) κ hE eA eZ none
      (TorusExpansion.Interpolation.designated (ρ := e.Y) (f := f) ν) δ hd).transport
        g.toRingEquiv.toRingHom
    let uB := Axes.common E₂ eZ δ hd
    Ls.OrderedMenus F.frames patch.plus.toRingHom right.args right.etale patch.atOrigin
      (OverSpread.pair_zero patch) levels e₀ he₀ le_rfl χ b₂ ra rb common uA uB eA eZ none
      prime₀ c₂ n₂ (Radial.slope prime₀ c₂ (Q₀.rule.rate_nonneg ν.J A₁.growth_nonneg) n₂)
      seed c₀ l₀ κ C₂

set_option maxHeartbeats 400000 in
/-- Specialize both substitutions to the chosen interpolation at the packet's level. -/
theorem seed_packet_menus_at {C₀ c₂ : ℕ}
    (cut : Ls.OriginInks F.frames patch.plus.toRingHom right.args right.etale
      patch.atOrigin (OverSpread.pair_zero patch) C₀ prime₀ 1 c₂) :
    SeedPacketMenus Ls F ν patch right C₀ c₂ := by
  intro T B τ _ I₁ K₀ R₁ V₁ A₀ hv hw m₀ Q₀ A₁ s d₀ Y₁ D W α K e₁ H C₁ rs E i t q P C
    levels e₀ he₀ hd₀ Γ _ _ b₂ ra rb g pair qb Z _ d E₂ hE eA eZ δ hd hσ ι' _ seed c₀ l₀ C₂ hC
    χ common κ n₂ uA uB
  have hk : 2 ≤ (rs.round.k i : ℝ) := by
    have hn : 1 < rs.round.k i := by exact_mod_cast P.size
    exact_mod_cast (show 2 ≤ rs.round.k i from hn)
  exact Ls.ordered_menus F.frames patch.plus.toRingHom right.args right.etale
    patch.atOrigin (OverSpread.pair_zero patch) levels e₀ he₀ le_rfl cut hd₀ χ b₂ ra rb common
    Q₀.rule (RationalRows.weight Complexity.lie) A₁.expansion.chart (Y₁.targets (rs.level i))
    E₂ hE eA eZ none (TorusExpansion.Interpolation.designated (ρ := e.Y) (f := f) ν) n₂
    (fun j => (.inl (.inl (ν.index j)) : Slots₀ ⊕ τ)) δ hd g.toRingEquiv.toRingHom
    A₁.growth_nonneg (fun _ => Option.some_ne_none _) hσ seed c₀ l₀ hk hC

set_option maxHeartbeats 400000 in
/-- **One threshold for all seeds.** After the mixed patch, before the arc input, the
tower, the multiple, the interpolation and the packet. -/
theorem seed_packet_menus [Algebra.IsAlgebraic ℚ k] (C₀ : ℕ) (hC : 0 < C₀) :
    ∃ c₃ : ℕ, ∀ c₂ ≥ c₃, SeedPacketMenus Ls F ν patch right C₀ c₂ := by
  have hp : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr x.odd) even_two
  obtain ⟨c₃, cut⟩ := Ls.origin_inks F.frames patch.plus.toRingHom right.args right.etale
    patch.atOrigin (OverSpread.pair_zero patch) 1 (p₁ := prime₀) hp C₀ hC
  exact ⟨c₃, fun c₂ hc => seed_packet_menus_at Ls F ν patch right (cut c₂ hc)⟩

end Patch

/-- The packet menus of all seeds as the named menus input of the local site. They do not
depend on the seed: the menus are joint over all seeds. -/
def seedMenus (C₀ : ℕ) : SeedMenus (e := e) r :=
  fun _ ν patch right c => SeedPacketMenus Ls F ν patch right C₀ c

theorem seedMenus_eventually [Algebra.IsAlgebraic ℚ k] (C₀ : ℕ) (hC : 0 < C₀) :
    ∀ t ν patch right, ∃ c₃ : ℕ, ∀ c ≥ c₃, seedMenus (e := e) Ls F C₀ t ν patch right c :=
  fun _ ν patch right => seed_packet_menus Ls F ν patch right C₀ hC

set_option maxHeartbeats 400000 in
/-- **Local with the seed menus.** `local_seeds` with the packet menus of all seeds for
the odd bound `C₀` of the common root order. -/
theorem local_seeds_menus [Algebra.IsAlgebraic ℚ k] [∀ t, Nonempty (Jᵣ t)]
    {a : StageAt e} (u : RegisterAt a) (C : ArcChart l (fun g : e.Y => g.val))
    (C₀ : ℕ) (hC₀ : 0 < C₀) :
    Local u (fun z => Nonempty (SeedSite r C Ls F (seedMenus Ls F C₀) C₀ z)) :=
  local_seeds u r C Ls F (seedMenus Ls F C₀) (seedMenus_eventually Ls F C₀ hC₀) C₀ hC₀

/-- **The Local task with the seed menus.** `local_task_seeds` for the packet menus of all
seeds: if every seed site is a local site of `K`, then `K.localTask` holds. -/
theorem local_task_seed_menus [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] [Algebra f.π.F ℂ]
    [∀ t, Nonempty (Jᵣ t)] (K : Certificates e) {C : ArcChart l (fun g : e.Y => g.val)}
    {C₀ : ℕ} (hC₀ : 0 < C₀)
    (hsite : ∀ {a : StageAt e} {u : RegisterAt a} (z : LocalAt u),
      Nonempty (SeedSite r C Ls F (seedMenus Ls F C₀) C₀ z) → K.site z) :
    K.localTask :=
  local_task_seeds K (seedMenus_eventually Ls F C₀ hC₀) hC₀ hsite

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
