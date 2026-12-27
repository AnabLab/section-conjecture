import SectionConjecture.LogBound.TraceCharts.PhysicalCloud
import SectionConjecture.LogBound.TraceCharts.ShotFamily

/-!
# Individual shots of the ordered physical germ

Trmark 437–483 and trmean 217–250. Compare the original entry of an
issued row to the reference cloud. The arithmetic wire remains at the
original marking. On the analytic side we use the rebased projection
on the same neighbourhood as the graph. Each evaluation uses the given
window and inner Fourier index.

Use `compiled_shot_tags` on the common reference label twice, once
with the arc row and once with the common row of the observed label.
The slots here are the two moving coordinates `ax`. In the role layout
these are `some true` and `some false` in the private component.
Their equality follows by restriction along `shared`, and avoidance
of ordinary slots by `Slots.common_active`.

In `Perturbation.ReadsBoth` take the common embedding `RoleSlots.wire`,
with the two depths and the remaining perturbation depths restricted
along that embedding. Give the arc the observation angles restricted
along `RoleSlots.arcWire`. Use its origin clause for the arc. For the
common path, `Centre.ordered_start` gives the common restriction of
all readings to the pair chart, the value at zero on the right and
the left point over any representative of the prescribed projection.
These supply the internal clause at the chosen lift. Use the resulting
Taylor identities in `physical_germ`, retaining its original projection
in `issued` and passing its rebased projection as `π₁`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)
open PriceRows RowLaws FullRows SignedSamples
open Schanuel.ThermalPrice Groups FourierGates Arith

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

local notation "N₁" => C.P.Cover B.ring
variable {H₀ L₀ : ℝ}

variable [DecidableEq J]

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver

open AlgebraicGeometry CategoryTheory PeriodBoxes Trace TraceRows
open Tensor Schanuel Schanuel.Presentation Schanuel.Window Schanuel.Pairing Schanuel.Circuit Pivot

open HodgeBounds.DiagramBounds BoundaryCosts LeafTemplates LeafPlacement LeafGates
open HodgeBounds.FourierGates (PrescribedBranch)
open Seating Arena SeedCompilation Adapter ShiftedLattice Construction
open CostedLists OperandSheets OperandLetters PriceChange SeedEstimates.ArchSlice
open OAI.Analysis.Harmonic
open scoped Grid Alphabet OAI.Analysis.Harmonic
local instance germShotSky : InterpolationSystem := recovery.sky

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd

variable {R paths frames levels}
    {B₀ : Type} [Fintype B₀] {ι₂ : B₀ → Type} [∀ z, Finite (ι₂ z)]
    {κ J₀ α₀ : ℝ} {v : Moving ι₂ κ J₀ α₀} {b₀ : ℕ}
    (h₀ : 1 ≤ b₀)
    (f : ∀ j, R.BeltSource paths frames levels b₀ (SeedEstimates.band ι₂ v.p j))

section Wire

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
    [Fintype I₁] {p₁ : A₁ →+* qbar} {η₁ : X₁ → Option I₁}
    {U₁ : Type} [Fintype U₁] [DecidableEq U₁] {E₁ : IntermediateField ℚ qbar}
    {d₁ : Axes U₁} {u₁ : Axes.Inputs d₁ E₁ I₁}
    {L₁ : Receiver.Lift k₁ p₁ η₁} {π : C.P.Cover B.ring →+* A₁}
    {u : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
      R.sheet (frames t.1) (levels t.1) t.2) →+* qbar} {ℓ : PrescribedBranch ℂ}
    {Λ : Type} [Fintype Λ] (e : Λ → ℕ+) (W : Λ → ℝ) (θ : Λ → Circle)
    (ψ : U₁ ↪ Λ) (ax : Bool ↪ Λ)
    (hψ : ∀ b : Bool, ψ (cond b d₁.sigma d₁.cusp) = ax b)
    (σ₁ : qbar →+* ℂ)
    (hs : W (ψ d₁.sigma) = ℓ.S true) (hc : W (ψ d₁.cusp) = ℓ.S false)

/-- The part of a germ which depends on the pair of a read and its chart. -/
private def shotTest (η : ℝ) (n₁ r : ℕ) (axis : Bool ↪ Λ) (x : Λ → ℂ)
    (τ : qbar →+* ℂ) (j : B₀ × Fin v.N) {N₀ : ℕ} (l : Fin N₀)
    (tag : Tags (counter κ (melodies κ η) n₁) r (v.p.inputsOf ι₂) ℂ)
    (z : ℂ) (entry : Σ p : HRead v, p.moving.Chart Λ) : Prop :=
  let y := ordinaryRay (beltAxes (entry.1.moving.r j).axis)
    (FourierPump.read (axis true) (axis false) 1 x l (0 : Fin 1) ∘ entry.2.wire j) z
  let g := (entry.1.moving.r j).full (TensorBand.span n₁) r (TensorBand.tone κ η n₁ r)
  ∃ h : AbsoluteGate τ y g, tag j = evalUnit τ y g h

omit [Fintype Λ] in
set_option maxHeartbeats 400000 in
/-- A local price certificate for the same substitution gives the same
formal gate. Only the estimates in the two certificates may differ. -/
private theorem shotTest_price (issued analytic : ∀ j, R.ShotPrice paths frames levels u
      (f j).i h₀ (f j).hi L₁ π u₁ (e ∘ ψ) ℓ)
    (η : ℝ) (n₁ r : ℕ) (x : Λ → ℂ) (τ : qbar →+* ℂ)
    (j : B₀ × Fin v.N) {N₀ : ℕ} (l : Fin N₀)
    (tag : Tags (counter κ (melodies κ η) n₁) r (v.p.inputsOf ι₂) ℂ) (z : ℂ) :
    shotTest (v := v) η n₁ r ax x τ j l tag z
      (⟨beltRead v f issued σ₁ (W ∘ ψ) hs hc (θ ∘ ψ),
        beltChart v f σ₁ e W θ ψ ax hψ issued hs hc⟩ : Σ p : HRead v, p.moving.Chart Λ) =
      shotTest (v := v) η n₁ r ax x τ j l tag z
        (⟨beltRead v f analytic σ₁ (W ∘ ψ) hs hc (θ ∘ ψ),
          beltChart v f σ₁ e W θ ψ ax hψ analytic hs hc⟩ : Σ p : HRead v, p.moving.Chart Λ) := rfl

end Wire

variable [Fintype Λ₀] [Fintype J] [FiniteDimensional K L]
    {g w₀ : ℕ} [NeZero w₀] {b₁ j₁ : ℕ} {hk : 2 ≤ κ}
    {c₁ : RowLaws.Parameters} {ι₁ : Type} {cap ε : ℝ} {env : Envelope}
    {Λ' : Trace.Basis g} {S : Set (Space g)} {ev : Evaluation C Λ' S}
    {x₀ : Space g} {hx : x₀ ∈ S}
    (b : (C.P.Cover B.ring →+* ℂ) → ℂ → R.M.D.R →+* ℂ)

variable {η η' : ℝ}
    {s₀ : SeedEstimates.Program κ η' J₀ α₀} {M : Reg ℕ} {d : ℕ → ℕ}
    [∀ i, NeZero (d i)]
    {R₀ : Type} {m₁ m₂ : Menu} {hm : v.prep.meal.menu = m₁} {hm' : s₀.prep.meal.menu = m₂}
    {t₁ C₂ ζ : ℝ} {r₀ : R₀ → List ℝ} {fit : Fits (Sum.elim (pairSites κ m₁ m₂) r₀) t₁}
    {F₁ : SignalTerms.Tree R₀} {q₁ : ℕ} {hc₂ : 0 < C₂} {K₂ : ℝ} {hz : 0 < ζ}
    {D₀ : DigitLayout (v.page η (j₁ + 3)) M (scalarPage s₀ (j₁ + 3))
      (pairSites κ m₁ m₂) r₀}
    {hw : ((v.page η (j₁ + 3)).prod (M.prod (scalarPage s₀ (j₁ + 3)))).Dyadic}
    (row : BeltRows v η s₀ (j₁ + 3) M w₀ d hm hm' fit F₁ q₁ hc₂ K₂ hz
      D₀ hw b₁ c₁ (R.sheetCount paths frames levels w₀) hk j₁ cap ε env)
    (cloud : BeltCloud v η (j₁ + 3) d b₁ (R.sheetGraph (fun t : Λ₀ × J => paths t.1)
      (fun t : Λ₀ × J => frames t.1) (fun t : Λ₀ × J => levels t.1) Prod.snd ev hx w₀))

variable {slots : TraceRows.Slots c₁ g} (x : slots.Outer b₁) (a₀ a₁ : ι₁)
    (t' : UnitAddTorus (Fin g))

local notation "obs₀" => slots.recover b₁ (x, a₀, (0 : UnitAddTorus (Fin g)))
local notation "obs₁" => slots.recover b₁ (x, a₁, t')
local notation "tag₀" ρ:max => beltTags v η (j₁ + 3) b₁ f h₀ (b ∘ xb) (Prod.fst (Prod.fst x))
  row.depth row.S (row.ax true) (row.ax false) ρ (row.angles obs₁)

section Reference

variable (p₀ : ℕ) [Fact p₀.Prime] (hε : 0 < ε) (dir : Bool) (norm weight : ℝ)
    {strike : ℝ} (hq : |strike| ≤ cap)
    (m : MarkedRows hk b₁ j₁ (R.sheetCount paths frames levels w₀) ((units hk b₁ j₁).R * strike)
      (c₁.ordinary + c₁.privateDim))
    (ax : Bool ↪ m.L)

set_option maxHeartbeats 400000 in
/-- At the actual compiled row, the two shared moving slots transfer the
reference tags. The comparison is simultaneous in the window, lift and
rotation. The other variables keep the original angles of this row. -/
theorem compiled_shot_tags {ρ : ℝ}
    (hZ : ∀ u w l, cloud.tags u w l = beltTags v η (j₁ + 3) b₁ f h₀ (b ∘ xb) (Prod.fst (Prod.fst x))
      m.e m.S (ax true) (ax false) ρ (InternalSheets.palette m obs₀).2 u l)
    (share : ∀ y, SharedSlot slots m ((row.compiled p₀ hε dir).marked norm weight hq) (ax y) (row.ax y))
    (hρ : 1 < ρ)
    (hr : ∀ z ∈ ball (0 : m.L → ℂ) ρ, ∀ t, H₀ * (1 + L₀) < m.S t →
      ‖scale m.e m.S t z‖ ^ (m.e t).val < exp (-H₀ * (1 + L₀)))
    (hσ : m.e (ax true) = 1)
    (hs : ∀ y, H₀ * (1 + L₀) < m.S (ax y))
    (hκ : ∀ t, (m.e (ax false)).val = Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels (f t).i)))) :
    (∀ y, H₀ * (1 + L₀) < row.S (row.ax y)) ∧
    ∃ ρ' > (1 : ℝ),
      (∀ z ∈ ball (0 : row.Y → ℂ) ρ', ∀ t, H₀ * (1 + L₀) < row.S t →
        ‖scale row.depth row.S t z‖ ^ (row.depth t).val < exp (-H₀ * (1 + L₀))) ∧
      ∀ u : Towers →+* ℂ,
        R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ (b ∘ xb) u →
        ∀ w l, cloud.tags u w l = (tag₀ ρ') u l := by
  obtain ⟨ρ', hρ', hr'⟩ := SampleDisc.radius row.depth row.S H₀ L₀
  refine ⟨fun y => (hs y).trans_eq (share y).2.2.2.2.2, ρ', hρ', hr', ?_⟩
  intro u hu w l
  exact physical_tag_shared (ev := ev) (hx := hx) (slots := slots) (params := c₁)
    (strike := strike) (d := d) (η := η) h₀ b v f m ((row.compiled p₀ hε dir).marked norm weight hq)
    ax row.ax x a₀ a₁ t' cloud hZ share hρ hr hσ (hs true) (hs false) hκ hρ' hr' u hu w l

end Reference

section Occurrence

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
    [Fintype I₁] {p₁ : A₁ →+* qbar} {η₁ : X₁ → Option I₁}
    {Z : Type} [Fintype Z] [DecidableEq Z] {E₁ : IntermediateField ℚ qbar}
    {d₁ : Axes Z} {u₁ : Axes.Inputs d₁ E₁ I₁}
    {L₁ : Receiver.Lift k₁ p₁ η₁} {π : C.P.Cover B.ring →+* A₁}
    {u : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
      R.sheet (frames t.1) (levels t.1) t.2) →+* qbar} {ℓ : PrescribedBranch ℂ}
    (ψ : Z ↪ row.Y)
    (hψ : ∀ b : Bool, ψ (cond b d₁.sigma d₁.cusp) = row.ax b)
    (σ₁ : qbar →+* ℂ) (θ : row.Y → Circle)
    (hs : row.S (ψ d₁.sigma) = ℓ.S true) (hc : row.S (ψ d₁.cusp) = ℓ.S false)

set_option maxHeartbeats 400000 in
/-- The last implication of `physical_germ` at one occurrence. Use the
two conclusions of `compiled_shot_tags` for this label. Use the same
price twice if the issued ink already has the frame bound. Otherwise
`analytic` may come from the local chart estimate for this embedding. -/
theorem physical_germ_shot [Algebra.Etale (MvPolynomial X₁ k₁) A₁]
    (a₂ : row.A) (issued analytic : ∀ j, R.ShotPrice paths frames levels u
      (f j).i h₀ (f j).hi L₁ π u₁ (row.depth ∘ ψ) ℓ)
    (hrow : (⟨row.p a₂, row.b a₂⟩ : Σ p : HRead v, p.moving.Chart row.Y) =
      (⟨beltRead v f issued σ₁ (row.S ∘ ψ) hs hc (θ ∘ ψ),
        beltChart v f σ₁ row.depth row.S θ ψ row.ax hψ issued hs hc⟩ :
        Σ p : HRead v, p.moving.Chart row.Y))
    (y : Z → ℂ) (hy : ∀ j ∈ d₁.free, y j = row.point obs₁ (ψ j))
    (hf : ∀ j, (u₁.val j).support.Finite)
    {D₁ : ℝ} (hw₁ : ∀ j, (analytic j).ink.s (Emb.ofCompleted none (Prod.fst (Prod.fst x))) ≤ D₁)
    (hD₁ : ∀ y, D₁ < row.S (row.ax y))
    (depth : ∀ y, H₀ * (1 + L₀) < row.S (row.ax y))
    {ρ : ℝ} (hρ : 1 < ρ)
    (hr : ∀ z ∈ ball (0 : row.Y → ℂ) ρ, ∀ t, H₀ * (1 + L₀) < row.S t →
      ‖scale row.depth row.S t z‖ ^ (row.depth t).val < exp (-H₀ * (1 + L₀)))
    (tags : ∀ u : Towers →+* ℂ, R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀
      (b ∘ xb) u → ∀ w l, cloud.tags u w l = (tag₀ ρ) u l)
    (moved : Towers →+* qbar) (hv : R.SameReadings paths frames levels u moved)
    (π₁ : C.P.Cover B.ring →+* A₁) (hπ : π.comp R.coverBase = π₁.comp R.coverBase)
    (graph : (Z → ℂ) → Towers →+* ℂ) (start : graph 0 = ((x).1.1).comp moved)
    (W : Set (Z → ℂ)) (hW : W ∈ 𝓝 0) (cont : ∀ c, ContinuousOn (fun z => graph z c) W)
    (hp : p₁.comp π₁ = xb moved)
    (hh : ∀ z ∈ W, (readPoint L₁ u₁ (Prod.fst (Prod.fst x)) z).comp π₁ = xb (graph z))
    (hb : ∀ z ∈ W, R.discAt allPaths allFrames allLevels Prod.snd H₀ L₀ (b ∘ xb) (graph z))
    (w' : Fin w₀) (j : B₀ × Fin v.N) (l : Fin (w₀ * d b₁)) :
    ∀ᶠ z : ℂ in 𝓝 0, z • y ∈ W →
      let u' := ordinaryRay (beltAxes ((row.p a₂).moving.r j).axis)
        (FourierPump.read (row.ax true) (row.ax false) 1 (row.point obs₁) l (0 : Fin 1) ∘
          (row.b a₂).wire j) z
      let g' := ((row.p a₂).moving.r j).full
        (TensorBand.span (j₁ + 3)) b₁ (TensorBand.tone κ η (j₁ + 3) b₁)
      ∃ h : AbsoluteGate (Prod.fst (Prod.fst x)) u' g',
        cloud.tags (graph (z • y)) w' l j = evalUnit (Prod.fst (Prod.fst x)) u' g' h := by
  have ray := beltRead_ray (N₀ := w₀ * d b₁) v f σ₁ row.depth row.S θ ψ row.ax hψ analytic
    hs hc moved hv π₁ hπ (Prod.fst (Prod.fst x)) graph start hW cont hp hh (b ∘ xb) hb hρ hr
    (depth true) (depth false)
    (fun j => (((analytic j).ink.hs _ _).trans (hw₁ j)).trans_lt (hD₁ true))
    (fun j => (((analytic j).ink.hs _ _).trans (hw₁ j)).trans_lt (hD₁ false))
    hf (row.angles obs₁) y hy η (j₁ + 3) b₁ j l
  filter_upwards [ray] with z hz
  intro hz'
  let tag := cloud.tags (graph (z • y)) w' l
  change shotTest (v := v) η (j₁ + 3) b₁ row.ax (row.point obs₁) (Prod.fst (Prod.fst x)) j l tag z
    ⟨row.p a₂, row.b a₂⟩
  rw [hrow, shotTest_price (v := v) h₀ f row.depth row.S θ ψ row.ax hψ σ₁ hs hc
    issued analytic η (j₁ + 3) b₁ (row.point obs₁) (Prod.fst (Prod.fst x)) j l tag z]
  obtain ⟨ha, he⟩ := hz
  exact ⟨ha, (congrFun (tags _ (hb _ hz') w' l) j).trans he⟩

end Occurrence

end BlockModel
end SectionConjecture.LogBound.TraceCharts
