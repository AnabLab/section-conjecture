import SectionConjecture.LogBound.MarkedCentres.CoverTape
import SectionConjecture.LogBound.TraceCharts.GraphField
import SectionConjecture.LogBound.MarkedCentres.TapeCutoff
import SectionConjecture.LogBound.TraceCharts.GridObservation
import SectionConjecture.LogBound.TorusLevels.GridSlots

/-!
# The reference bound on the compiled internal rows

Trmean 217–250. Use the internal fit in its own marked order, at the
same depth and reference label as the observation of the two lists.
All estimates of the seed and moving letters precede the outer draw.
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

local notation "zone" => SectionChart.region (Divisors.sections (Cut.divisors org cuts hg) w.c)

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

open OperandSheets OperandLetters PlacementMean
attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

set_option maxHeartbeats 400000 in
/-- The internal blocks use the common slots and the original window
of each marked lift. The two row costs are the two aligned radii. -/
def GridCover : Prop :=
  ∀ᶠ b₁ in atTop, ∀ {t : ℕ} (P : Packet r E D B W t i w.q)
    (C : ∀ a : P.Label, Centre P a H)
    {c₁ : RowLaws.Parameters} {band : Scales.Band} {N : ℕ}
    (prog : ProgramModes c₁ band N (r.round.k i)) (y : band.ProgramMode N)
    (hy : prog.orders.start ≤ b₁) (j₁ : ℕ),
    let degree := (2 : ℕ) ^ (prog.cutoffs y hy j₁).moving
    ∀ {w₀ N₀ d₀ : ℕ} [NeZero N₀] [NeZero d₀] (hw : 0 < w₀)
    {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {bank : Scored.Bank X} {D₀ : Design}
    (win : Fin w₀ → D₀.I → R.WindowLetter paths frames levels h₀ N₀ d₀ bank.Leg)
    (prep : Fin w₀ → D₀.I ⊕ D₀.J → Slot D₀.q × List Bool → Equiv.Perm bank.Leg)
    (present future : Fin w₀ → Set bank.Leg) (disj : ∀ j, Disjoint (present j) (future j))
    {q₁ M₁ A₁ K₁ ε : ℝ} (hε : 0 < ε) (dir : Bool)
    (raw : ArcGates w P c₁ b₁ j₁ (R.sheetCount paths frames levels w₀) M₁ q₁ A₁)
    (lead : Blocks w P c₁ b₁ j₁ (R.sheetCount paths frames levels w₀) M₁)
    (Hs : HSlots (c₁.ordinary + c₁.privateDim) d₀)
    {μ : P.Label → Type}
    (order : ∀ a, Fin (R.sheetCount paths frames levels w₀) ≃ μ a × Fin w₀)
    (s : P.Label → GrowthBudget Hs.K Hs.e)
    (leaf : P.Label → Fin (R.sheetCount paths frames levels w₀) →
      D₀.I → MovingLeaf N₀ d₀ Hs.L bank.Leg)
    {env : Envelope},
    letI frame := fun a => HFrame.uniform (D := D₀) bank (fun i => (order a i).2)
      prep present future disj
    letI progB := fun a => Hs.common (F := frame a) (s a) (leaf a)
    ∀ (fit : ∀ a, ((progB a).banks fun _ _ => 1).Fits (P.two w) b₁ j₁
        (M₁ + ε / (units (P.two w) b₁ j₁).R) env),
    letI block := fun a => (GateBlock.AtPrice.compile (M := M₁) p hε ((fit a).price false) dir).gates
    letI gates := {raw with first := lead, second := block}
    let sig := signal (r.round.k i : ℝ) j₁
    let u₁ := alignTerm p ε (D₀.pair.term sig (!dir))
    let v₁ := alignTerm p ε (D₀.pair.term sig dir)
    let cost₁ := fun _ : Fin w₀ => align p ε (D₀.pair.radius sig (!dir))
    let cost₂ := fun _ : Fin w₀ => align p ε (D₀.pair.radius sig dir)
    let letters := fun j (c : Address D₀.I D₀.q) =>
      (win j c.1).sheet.prepare (prep j (.inl c.1) c.2)
    let perm := fun j (c : Address D₀.J D₀.q) => prep j (.inr c.1) c.2
    ∀ (price : ℝ) (axes : CommonAxes (gates.internal price) f.π.a K₁)
      (roof : Roof qbar Set.univ) (ren : X ≃ bank.Leg),
    ∀ {C₀ c₀ : ℝ} (hC : 0 < C₀) (hc : 0 < c₀),
    (CommonAxes.observation_disk zone org).choose ≤ L₀ →
    (CommonAxes.observation_disk zone org).choose_spec.choose ≤ K₁ →
    (zone).ContainsBoth K₁ L₀ →
    ∀ {m₀ : ℕ}, D₀.pair.letters ≤ m₀ → (m₀ : ℝ) + 2 ≤ env.F →
    bank.W.Plain ren → env.F ≤ rate →
    Hs.e Hs.js = 1 → H₀ * (1 + L₀) < Hs.S Hs.js → Hs.S Hs.jc = K₀ →
    (∀ j c, (Hs.e Hs.jc).val = Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels (win j c).atom.i)))) →
    ∀ (jc : Unit ↪ Hs.L), jc () = Hs.jc →
    ∀ (_series : P.Label → ∀ j c, Air Hs.L qbar (win j c).atom.Port)
      (s₁ l₁ f₁ : Fin w₀ → D₀.I → ℕ) (wage : Fin w₀ → D₀.I → SeedWage Hs.K),
    let p₀ := fun j c => paid (wage j c) (Hs.e ∘ jc) ()
      (2 * (30 * l₁ j c * ((s₁ j c + 1) * degree)) + f₁ j c)
    (∀ j c, Stored Hs.ι (p₀ j c) (win j c).seed.series) →
    (∀ j c (τ : qbar →+* ℂ) t, (p₀ j c).h none (τ.comp Hs.ι) t ≤ Hs.S (jc t)) →
    (∀ j c, (win j c).atom.l ≤ L₁ ∧ (win j c).atom.d = degree ∧
      (∃ n ≤ V₁, (win j c).atom.m = n * degree) ∧
      s₁ j c ≤ V₁ ∧ l₁ j c ≤ L₁ ∧ (f₁ j c : ℝ) ≤ F₁ ∧
      ∀ τ : qbar →+* ℂ, (wage j c).b none (τ.comp Hs.ι) ≤ B₁) →
    (∀ᵐ x ∂axes.slots.outerLaw roof b₁, ∀ a₀ : P.Label,
      accepted (W := U₀) P.point.Z.points P.point.C.sample.s P.readings.shift a₀
        (x.1.1.comp (subq P.point.C.sample.s.L)) →
      ∀ᵐ z ∂(tags P.Label).prod (Flags.PhaseTests.law f.π.a),
        accepted (W := U₀) P.point.Z.points P.point.C.sample.s P.readings.shift z.1
          (x.1.1.comp (subq P.point.C.sample.s.L)) →
        OnTape w C R paths frames levels org cuts hg patch rightData hz h₀ letters gates price
          axes u₁ v₁ perm present future cost₁ cost₂ H₀ L₀ x a₀ z.1 z.2
          (by exact Hs.js) (by exact Hs.jc) (by exact Hs.ζ)) →
    Covered (R := roof) (w := w) (gates.lead price) (gates.internal price) axes.slots
      zone K₁ L₀ (TraceBounds.ofControl zone hC hc
        (rowControl env.F (rowRate m₀ rate))).cost

variable (hopen : IsOpenImmersion (pairMap l.T patch.left patch.right))
  (hU : U₀ ⊆ TraceRows.good (Cut.divisors org cuts hg).M)
  (ha : 0 ≤ rate)

include hopen hU ha in
set_option maxHeartbeats 400000 in
/-- Use the finite enlargement fixed by the chart alone, before choosing
the stage, packet, order or marking. Both lists and their inverses are covered
under the original law, at every compatible embedding. -/
theorem covered_at_grid [Algebra.IsAlgebraic ℚ k]
    (K' : IntermediateField ℚ k) [FiniteDimensional ℚ K']
    (hK : TorusCharts.Contains (f := f) E (R.graph_field f.π.toProjector K').choose)
    (bound : TapeCutoff (H := H) (W := W) (B := B) (r := r) (E := E) (i := i)
      w R paths frames levels org cuts hg patch rightData hz h₀ i₀ hT disc hb K₀ rate V₁ L₁ B₁ F₁) :
    GridCover (H := H) (W := W) (B := B) (r := r) (E := E) (i := i)
      w R paths frames levels org cuts hg patch rightData hz h₀ (H₀ := H₀) (L₀ := L₀)
      K₀ rate V₁ L₁ B₁ F₁ := by
  obtain ⟨_, _, s₀, ht, t₀, htest, _, fix⟩ :=
    (R.graph_field f.π.toProjector K').choose_spec
  unfold GridCover
  unfold TapeCutoff at bound
  filter_upwards [bound] with b₁ cut
  intro t P C c₁ band N prog y hy j₁ degree w₀ N₀ d₀ _ _ hw X _ _ _ bank D₀ win prep present future
    disj q₁ M₁ A₁ K₁ ε hε dir raw lead Hs μ order s leaf env fit sig u₁ v₁
    cost₁ cost₂ letters perm price axes roof ren C₀ c₀ hC hc hL hK₁ both m₀ hm hN plain he
    hσ hs hk hκ jc hj series s₁ l₁ f₁ wage p₀ store slope caps obs
  let block := fun a => (GateBlock.AtPrice.compile (M := M₁) p hε ((fit a).price false) dir).gates
  let gates := {raw with first := lead, second := block}
  let ref : P.Label := Classical.arbitrary _
  have size := HExpansion.grid_size (x := Hs.common
    (F := HFrame.uniform (D := D₀) bank (fun i => (order ref i).2) prep present future disj)
    (s ref) (leaf ref)) p hε (fit ref) dir
  obtain ⟨D₂, hsize, hcharge⟩ := size.2.2.1
  refine covered_on_tape w C R paths frames levels org cuts hg patch rightData hz h₀
    letters gates price axes u₁ v₁ perm present future cost₁ cost₂ roof ren i₀ hT disc
    (fun χ h => (hb χ h).1) hw rate hopen hK ht fix htest hU hL hK₁ both hC hc
    size.2.1 hsize hcharge (size.2.2.2.1.le.trans hm) hN ha plain ?_
  refine cut P C prog y hy j₁ hw letters gates price axes u₁ v₁ perm present future cost₁ cost₂
    roof ren plain ?_
  filter_upwards [obs] with x hx a₀ ha
  intro m a
  let frame := fun a => HFrame.uniform (D := D₀) bank (fun i => (order a i).2) prep present future disj
  let progB := fun a => Hs.common (F := frame a) (s a) (leaf a)
  let bankB := (progB a₀).banks (fun _ _ => 1)
  let row := fun i => (bankB.row i).gridSheet p ε sig dir
  refine ⟨Hs.ζ, Hs.hζ, Hs.js, Hs.jc, hσ, hs, hk, fun j c => hκ j c.1, fun _ _ => Hs.L,
    fun _ _ => inferInstance, fun _ _ => Function.Embedding.refl _, jc, hj,
    fun j c => series a₀ j c.1, fun j c => s₁ j c.1, fun j c => l₁ j c.1, fun j c => f₁ j c.1,
    fun j c => wage j c.1, fun j c => store j c.1, fun j c => slope j c.1 (palette m a).1.1,
    (GateBlock.AtPrice.compile (M := M₁) p hε ((fit a₀).price false) dir).size.trans he, ?_,
    ⟨μ a₀, order a₀, row, (fit a₀).grid_rows p hε dir, fun _ => rfl, fun _ => rfl⟩, hx a₀ ha⟩
  intro j c
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := caps j c.1
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇ (palette m a).1.1⟩

end SectionConjecture.LogBound.MarkedCentres
