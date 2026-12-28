import SectionConjecture.LogBound.MarkedCentres.TapeInputs
import SectionConjecture.LogBound.TraceCharts.SheetCutoff

/-!
# The reference estimate for one H key

Trmark 465–483 and trmean 217–250. The cutoff precedes the packet and
the two observations. The same estimates hold for every point of the
continuation region, on every sheet above it, including the inverses.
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
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking AGp.Mark JointPlan PeriodBoxes Sampling

variable [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)

open CategoryTheory AlgebraicGeometry Limits TraceCharts Trace TraceRows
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

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart cᵣ).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

variable [DecidableEq J]

variable [Fintype Λ₀] [Fintype J] [FiniteDimensional Kᵣ L]
open OAI.Analysis.Harmonic MeasureTheory Arith ReceiverCost RowLaws PriceRows
open scoped OAI.Analysis.Harmonic EmbeddingLaw
open CostedLists Volume SignedSamples Scored Trace MarkedCatalogue
open Tensor Schanuel Schanuel.Presentation Schanuel.Window Schanuel.ThermalPrice
open Schanuel.Pairing Schanuel.Circuit Pivot FullRows LocalSplitting Specialize Receiver
open Receiver.Pullback
attribute [local instance] Packet.positive TraceRows.Slots.outer_prob
attribute [local instance] PairPatch.ring PairPatch.alg
attribute [local instance] PairPatch.RightData.ring PairPatch.RightData.alg
attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable (org : Origin f.π.A f.π.a)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut f.π.A) (hg : 0 < f.π.a)

variable {X₁ I₀ : Type} [Fintype X₁] [Fintype I₀]
  {slot : X₁ → l.T.R} {δ : I₀ → l.T.R} (patch : PairPatch l.T Cᵣ.P.d slot δ)
  (rightData : patch.RightData)
  (hz : patch.atOrigin.toRingHom.comp patch.plus.toRingHom = Cᵣ.P.zeroPoint)

local notation "SeedWage" => OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Wage

attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hi : ∀ i, b₀ ≤ levels i)
  (v : R.M.D.R →+* qbar)
  (i₀ : ι₀) (hT : (targetCart f.π.toProjector).hom ⁻¹ᵁ (cuts i₀).locus ≤
    (principalEmb l.T Cᵣ.P.d).opensRange)
  (disc : ((Cᵣ.P.Cover Bᵣ.ring) →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
  {P₀ : ℝ → (R.M.D.R →+* ℂ) → Prop} {H₀ L₀ : ℝ}
  (hb : ∀ χ, overPeriod org cuts hg (periodProjection (targetCart f.π.toProjector) Cᵣ) L₀ χ →
    R.coverDisc H₀ L₀ disc χ ∧
    ∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) → P₀ L₀ (disc χ s))
  (K₀ rate : ℝ) (V₁ L₁ : ℕ) (B₁ F₁ : ℝ)

local notation "zone" => SectionChart.region (Divisors.sections (Cut.divisors org cuts hg) w.c)
local notation "target₀" => targetCart f.π.toProjector

set_option maxHeartbeats 400000 in
/-- Test the actual reference rows, their orders and modes and the
seed budgets. The two observations are needed only at accepted labels.
For the compiled program use `Banks.Fits.grid_rows` at the common order.
The two orders use the same depth at the cusp. -/
def TapeCutoff : Prop :=
  ∀ᶠ b₁ in atTop, ∀ {t : ℕ} (P : Packet r E D B W t i w.q)
    (C : ∀ a : P.Label, Centre P a H)
    {c₁ : RowLaws.Parameters} {band : Scales.Band} {N : ℕ}
    (prog : ProgramModes c₁ band N (r.round.k i)) (y : band.ProgramMode N)
    (hy : prog.orders.start ≤ b₁) (j₁ : ℕ),
    let degree := (2 : ℕ) ^ (prog.cutoffs y hy j₁).moving
    ∀ {w₀ N₀ d₀ : ℕ} [NeZero N₀] [NeZero d₀] (hw : 0 < w₀)
    {X I₁ J₁ : Type} [Fintype X] [DecidableEq X] {bank : Scored.Bank X}
    (leaf : Fin w₀ → I₁ → R.SheetLeaf paths frames levels b₀ N₀ d₀ bank.Leg)
    {q₁ M₁ A₁ K₁ : ℝ}
    (gates : ArcGates w P c₁ b₁ j₁ (R.sheetCount paths frames levels w₀) M₁ q₁ A₁)
    (price : ℝ) (axes : CommonAxes (gates.internal price) f.π.a K₁)
    (u₁ v₁ : Term (Atom I₁ J₁)) (perm : Fin w₀ → J₁ → Equiv.Perm bank.Leg)
    (present future : Fin w₀ → Set bank.Leg) (cost₁ cost₂ : Fin w₀ → ℝ)
    (roof : Roof qbar Set.univ) (ren : X ≃ bank.Leg),
    bank.W.Plain ren →
    (∀ᵐ x ∂axes.slots.outerLaw roof b₁, ∀ a₀ : P.Label,
      accepted (W := U₀) P.point.Z.points P.point.C.sample.s P.readings.shift a₀
        (x.1.1.comp (subq P.point.C.sample.s.L)) →
      let m := gates.internal price a₀
      let obs := axes.slots.recover b₁ (x, a₀, (0 : UnitAddTorus (Fin f.π.a)))
      ∃ (ζ : m.K) (_hζ : IsPrimitiveRoot ζ d₀) (jσ jκ : m.L)
        (_hσ : m.e jσ = 1) (_hs : H₀ * (1 + L₀) < m.S jσ) (_he : m.S jκ = K₀)
        (_hκ : ∀ i c, (m.e jκ).val =
          Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels (leaf i c).moving.i))))
        (U₁ : Fin w₀ → I₁ → Type) (_fU : ∀ j c, Fintype (U₁ j c))
        (_ψ : ∀ j c, U₁ j c ↪ m.L) (ψ' : Unit ↪ m.L) (_hψ : ψ' () = jκ)
        (_series : ∀ j c, Air (U₁ j c) qbar (leaf j c).moving.Port)
        (s₁ l₁ f₁ : Fin w₀ → I₁ → ℕ) (wage : Fin w₀ → I₁ → SeedWage m.K),
      let p₀ := fun j c => paid (wage j c) (m.e ∘ ψ') ()
        (2 * (30 * l₁ j c * ((s₁ j c + 1) * degree)) + f₁ j c)
      (∀ j c, Stored m.ι (p₀ j c) (leaf j c).seed) ∧
      (∀ j c t, (p₀ j c).h none ((palette m obs).1.1.comp m.ι) t ≤ m.S (ψ' t)) ∧
      (gates.second a₀).N ≤ rate ∧
      (∀ j c, (leaf j c).moving.l ≤ L₁ ∧ (leaf j c).moving.d = degree ∧
        (∃ n ≤ V₁, (leaf j c).moving.m = n * degree) ∧
        s₁ j c ≤ V₁ ∧ l₁ j c ≤ L₁ ∧ (f₁ j c : ℝ) ≤ F₁ ∧
        (wage j c).b none ((palette m obs).1.1.comp m.ι) ≤ B₁) ∧
      (∃ (μ : Type) (order : Fin (R.sheetCount paths frames levels w₀) ≃ μ × Fin w₀)
        (row : Fin (R.sheetCount paths frames levels w₀) → SheetRow bank u₁ v₁ m.L m.K),
        (∀ i, (gates.second a₀).rows i = (row i).data) ∧
        (∀ i, (row i).C₁ = cost₁ (order i).2) ∧ ∀ i, (row i).C₂ = cost₂ (order i).2) ∧
      ∀ᵐ z ∂(tags P.Label).prod (Flags.PhaseTests.law f.π.a),
        accepted (W := U₀) P.point.Z.points P.point.C.sample.s P.readings.shift z.1
          (x.1.1.comp (subq P.point.C.sample.s.L)) →
        OnTape w C R paths frames levels org cuts hg patch rightData hz h₀ leaf gates price
          axes u₁ v₁ perm present future cost₁ cost₂ H₀ L₀ x a₀ z.1 z.2 jσ jκ ζ) →
    TapeInputs w C R paths frames levels org cuts hg patch rightData hz h₀ leaf gates price
      axes u₁ v₁ perm present future cost₁ cost₂ roof ren i₀ hT disc
      (fun χ h => (hb χ h).1) hw rate

include hi v in
set_option maxHeartbeats 400000 in
/-- The uniform bounds in `TapeInputs` follow at the cutoff for the moving and seed rates. -/
theorem tape_cutoff (hP : Growth P₀) (hH : 1 ≤ H₀) (hL : 0 ≤ L₀)
    (hK : H₀ * (1 + L₀) < K₀) {C₀ : ℝ} (hk : 2 ≤ (r.round.k i : ℝ))
    (hl : L₀ ≤ r.round.k i) (hC : 0 ≤ C₀) (hk' : K₀ ≤ C₀ * r.round.k i)
    (hrate : movingRate H₀ C₀ (V₁ + 1) L₁ + seedRate C₀ V₁ L₁ ≤ rate) :
    TapeCutoff (H := H) (W := W) (B := B) (r := r) (E := E) (i := i)
      w R paths frames levels org cuts hg patch rightData hz h₀ i₀ hT disc hb K₀ rate V₁ L₁ B₁ F₁ := by
  unfold TapeCutoff
  filter_upwards [R.sheet_bound_cutoff paths frames levels target₀ org cuts hg i₀ hT disc
    h₀ hi v hP hH hL hK hb hk hl hC hk' V₁ L₁ B₁ F₁ rate hrate] with b₁ bound
  intro t P C c₁ band N prog y hy j₁ degree w₀ N₀ d₀ _ _ hw X I₁ J₁ _ _ bank leaf q₁ M₁ A₁ K₁
    gates price axes u₁ v₁ perm present future cost₁ cost₂ roof ren hwire data
  unfold TapeInputs
  filter_upwards [data] with x hx a₀ ha
  intro m obs
  refine (hx a₀ ha).elim fun ζ h => h.elim fun hζ h => h.elim fun jσ h => h.elim
    fun jκ h => h.elim fun hσ h => h.elim fun hs h => h.elim fun he h => h.elim
    fun hκ h => h.elim fun U₁ h => h.elim fun fU h => h.elim fun ψ h => h.elim
    fun ψ' h => h.elim fun hψ h => h.elim fun series h => h.elim fun s₁ h => h.elim
    fun l₁ h => h.elim fun f₁ h => h.elim fun wage h => ?_
  refine ⟨ζ, hζ, jσ, jκ, hσ, hs, hK.trans_eq he.symm, hκ, U₁, fU, ψ, ψ', hψ, series,
    _, h.1, h.2.1, ?_, h.2.2.2.2.2⟩
  intro _ hincl ev x₀ hx₀ hE ρ ρ₀ hρ hlt hr
  refine h.2.2.2.2.1.elim fun μ h' => h'.elim fun order h' => h'.elim fun row h' => ?_
  exact bound hincl ev hx₀ w.c (Set.Subset.refl _) hE prog y hy j₁ leaf (gates.second a₀)
    A₁ price gates.strike obs hζ jσ jκ hρ hlt hr hσ hs he hκ ψ ψ' hψ series s₁ l₁ f₁ wage
    h.1 h.2.1 u₁ v₁ perm ren present future cost₁ cost₂ _ ((zone).open_domain L₀) hw
    order row h'.1 h'.2.1 h'.2.2 hwire h.2.2.1 h.2.2.2.1

end SectionConjecture.LogBound.MarkedCentres
