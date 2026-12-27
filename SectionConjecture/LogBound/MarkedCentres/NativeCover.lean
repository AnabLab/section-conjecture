import SectionConjecture.LogBound.MarkedCentres.GridCover
import SectionConjecture.LogBound.TorusLevels.WindowBank

/-!
# Coverage on the uniform key at the original strike

Trchoice 407–425 and trmean 217–250. Use each label's own full
marking order on the common windows. The lead and common gates are
compiled from the two fitted banks. Only the observed label needs
to be accepted in the pointwise comparison.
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

variable [Fintype Λ₀] [Fintype J]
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
  {slot : X₁ → l.T.R} {δ₀ : I₀ → l.T.R} (patch : PairPatch l.T Cᵣ.P.d slot δ₀)
  (rightData : patch.RightData)
  (hz : patch.atOrigin.toRingHom.comp patch.plus.toRingHom = Cᵣ.P.zeroPoint)

local notation "zone" => SectionChart.region (Divisors.sections (Cut.divisors org cuts hg) w.c)

local notation "SeedWage" => OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Wage

attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

variable {b₀ : ℕ} (h₀ : 1 ≤ b₀) {H₀ L₀ : ℝ}
  (K₀ rate : ℝ) (V₁ L₁ : ℕ) (B₁ F₁ : ℝ)

open OperandSheets OperandLetters PlacementMean
attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

/-- Keep the entire ordering, exposing the common window by reduction. -/
private def atWindow {n w : ℕ} {μ : Type} (ob : Fin n ≃ μ × Fin w)
    (whereAt : Fin n → Fin w) (same : ∀ i, (ob i).2 = whereAt i) :
    Fin n ≃ μ × Fin w where
  toFun i := ((ob i).1, whereAt i)
  invFun := ob.symm
  left_inv i := by
    change ob.symm ((ob i).1, whereAt i) = i
    rw [← same i]
    exact ob.symm_apply_apply i
  right_inv z := by
    change ((ob (ob.symm z)).1, whereAt (ob.symm z)) = z
    rw [← same (ob.symm z), ob.apply_symm_apply]

set_option maxHeartbeats 400000 in
/-- At one key, the internal rows fix their own axes. The pointwise
observation has the conclusion of the comparison at the shared slots. -/
def NativeCover : Prop :=
  ∀ᶠ b₁ in atTop, ∀ {t : ℕ} (P : Packet r E D B W t i w.q)
    (C : ∀ a : P.Label, Centre P a H)
    {c₁ : RowLaws.Parameters} {band : Scales.Band} {N : ℕ}
    (prog : ProgramModes c₁ band N (r.round.k i)) (y : band.ProgramMode N)
    (hy : prog.orders.start ≤ b₁) (j₁ : ℕ),
    let degree := (2 : ℕ) ^ (prog.cutoffs y hy j₁).moving
    ∀ {w₀ N₀ d₀ : ℕ} [NeZero N₀] [NeZero d₀] (hw : 0 < w₀)
    {D₀ : Design} (wb : HSlots.WindowBank D₀ w₀) [Nonempty wb.X]
    (win : Fin w₀ → D₀.I → R.WindowLetter paths frames levels h₀ N₀ d₀ wb.bank.Leg)
    {q₁ M₁ A₁ K₁ ε : ℝ} (hε : 0 < ε) (dir : Bool)
    (raw : ArcGates w P c₁ b₁ j₁ (R.sheetCount paths frames levels w₀) M₁ q₁ A₁)
    (price : ℝ) {Λ : Type} [Fintype Λ] {m₁ : ℕ} {κ₀ α₀ charge : ℝ}
    (alloc : HSlots.Allocation (c₁.ordinary + c₁.privateDim) d₀ Λ m₁ κ₀ α₀ charge)
    (whereAt : Fin (R.sheetCount paths frames levels w₀) → Fin w₀)
    {μ : P.Label → Type}
    (ob : ∀ a, Fin (R.sheetCount paths frames levels w₀) ≃ μ a × Fin w₀)
    (_same : ∀ a j, (ob a j).2 = whereAt j)
    (data : P.Label → HSlots.LabelData alloc wb whereAt N₀)
    {env : Envelope}
    (fitA : ∀ a, (data a).program.lead.Fits (P.two w) b₁ j₁
      (M₁ + ε / (units (P.two w) b₁ j₁).R) env)
    (fitB : ∀ a, (data a).program.internal.Fits (P.two w) b₁ j₁
      (M₁ + ε / (units (P.two w) b₁ j₁).R) env)
    (ref : P.Label) (e₀ : I₀ ≃ Fin f.π.a) (δ : I₀ → alloc.slots.L)
    (pos : Fin f.π.a ↪ Fin c₁.ordinary)
    (hpos : ∀ j, alloc.slots.slot (δ (e₀.symm j)) = finSumFinEquiv (.inl (pos j)))
    (hK : ∀ j, alloc.slots.S (δ j) = K₁),
    letI first : Blocks w P c₁ b₁ j₁ (R.sheetCount paths frames levels w₀) M₁ := fun a =>
      (GateBlock.AtPrice.compile (M := M₁) p hε ((fitA a).price false) dir).gates
    letI second : Blocks w P c₁ b₁ j₁ (R.sheetCount paths frames levels w₀) M₁ := fun a =>
      (GateBlock.AtPrice.compile (M := M₁) p hε ((fitB a).price false) dir).gates
    letI gates : ArcGates w P c₁ b₁ j₁ (R.sheetCount paths frames levels w₀) M₁ q₁ A₁ := {raw with first := first, second := second}
    letI axes : CommonAxes (gates.internal price) f.π.a K₁ :=
      alloc.slots.gridAxes (A := P.Label) (n := N₀) (F := fun _ => wb.frame whereAt)
        (fun a => (data a).s) (fun a => (data a).leaf) p hε fitB dir A₁ price raw.strike
        ref e₀ δ pos hpos hK
    let sig := signal (r.round.k i : ℝ) j₁
    let u₁ := alignTerm p ε (D₀.pair.term sig (!dir))
    let v₁ := alignTerm p ε (D₀.pair.term sig dir)
    let cost₁ := fun _ : Fin w₀ => align p ε (D₀.pair.radius sig (!dir))
    let cost₂ := fun _ : Fin w₀ => align p ε (D₀.pair.radius sig dir)
    let letters := fun j (c : Address D₀.I D₀.q) =>
      (win j c.1).sheet.prepare (wb.prep j (.inl c.1) c.2)
    let perm := fun j (c : Address D₀.J D₀.q) => wb.prep j (.inr c.1) c.2
    ∀ (roof : Roof qbar Set.univ) (ren : wb.X ≃ wb.bank.Leg),
    ∀ {C₀ c₀ : ℝ} (hC : 0 < C₀) (hc : 0 < c₀),
    (CommonAxes.observation_disk zone org).choose ≤ L₀ →
    (CommonAxes.observation_disk zone org).choose_spec.choose ≤ K₁ →
    (zone).ContainsBoth K₁ L₀ →
    ∀ {m₀ : ℕ}, D₀.pair.letters ≤ m₀ → (m₀ : ℝ) + 2 ≤ env.F →
    wb.bank.W.Plain ren → env.F ≤ rate →
    alloc.slots.e alloc.slots.js = 1 → H₀ * (1 + L₀) < alloc.slots.S alloc.slots.js →
    alloc.slots.S alloc.slots.jc = K₀ →
    (∀ j c, (alloc.slots.e alloc.slots.jc).val =
      Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels (win j c).atom.i)))) →
    ∀ (jc : Unit ↪ alloc.slots.L), jc () = alloc.slots.jc →
    ∀ (s₁ l₁ f₁ : Fin w₀ → D₀.I → ℕ) (wage : Fin w₀ → D₀.I → SeedWage alloc.slots.K),
    let p₀ := fun j c => paid (wage j c) (alloc.slots.e ∘ jc) ()
      (2 * (30 * l₁ j c * ((s₁ j c + 1) * degree)) + f₁ j c)
    (∀ j c, Stored alloc.slots.ι (p₀ j c) (win j c).seed.series) →
    (∀ j c (τ : qbar →+* ℂ) t, (p₀ j c).h none (τ.comp alloc.slots.ι) t ≤ alloc.slots.S (jc t)) →
    (∀ j c, (win j c).atom.l ≤ L₁ ∧ (win j c).atom.d = degree ∧
      (∃ n ≤ V₁, (win j c).atom.m = n * degree) ∧
      s₁ j c ≤ V₁ ∧ l₁ j c ≤ L₁ ∧ (f₁ j c : ℝ) ≤ F₁ ∧
      ∀ τ : qbar →+* ℂ, (wage j c).b none (τ.comp alloc.slots.ι) ≤ B₁) →
    (∀ (o₁ : axes.slots.Outer b₁) (a₀ a' : P.Label) (t' : UnitAddTorus (Fin f.π.a)),
      accepted (W := U₀) P.point.Z.points P.point.C.sample.s P.readings.shift a'
        (o₁.1.1.comp (subq P.point.C.sample.s.L)) →
      OnTape w C R paths frames levels org cuts hg patch rightData hz h₀ letters gates
        price axes u₁ v₁ perm wb.present wb.future cost₁ cost₂ H₀ L₀ o₁ a₀ a' t'
        (by exact alloc.slots.js) (by exact alloc.slots.jc) (by exact alloc.slots.ζ)) →
    ∃ slots : TraceRows.Slots c₁ f.π.a,
      Covered (R := roof) (w := w) (gates.lead price) (gates.internal price) slots
        zone K₁ L₀ (TraceBounds.ofControl zone hC hc (rowControl env.F (rowRate m₀ rate))).cost

set_option maxHeartbeats 400000 in
/-- Supply the actual grid axes and integrate pointwise readings on the original law. -/
theorem native_cover_of_grid
    (grid : GridCover (H := H) (W := W) (B := B) (r := r) (E := E) (i := i)
      w R paths frames levels org cuts hg patch rightData hz h₀ (H₀ := H₀) (L₀ := L₀)
      K₀ rate V₁ L₁ B₁ F₁) :
    NativeCover (H := H) (W := W) (B := B) (r := r) (E := E) (i := i)
      w R paths frames levels org cuts hg patch rightData hz h₀ (H₀ := H₀) (L₀ := L₀)
      K₀ rate V₁ L₁ B₁ F₁ := by
  unfold GridCover at grid
  unfold NativeCover
  filter_upwards [grid] with b₁ run
  intro t P C c₁ band N prog y hy j₁ degree w₀ N₀ d₀ _ _ hw D₀ wb _ win
    q₁ M₁ A₁ K₁ ε hε dir raw price Λ _ m₁ κ₀ α₀ charge alloc whereAt μ ob same
    data env fitA fitB ref e₀ δ pos hpos hK sig u₁ v₁ cost₁ cost₂
    letters perm roof ren C₀ c₀ hC hc hL hK₁ both m₀ hm hN plain he hσ hs hk hκ
    jc hj s₁ l₁ f₁ wage p₀ store slope caps obs
  let order := fun a => atWindow (ob a) whereAt (same a)
  let first : Blocks w P c₁ b₁ j₁ (R.sheetCount paths frames levels w₀) M₁ := fun a =>
    (GateBlock.AtPrice.compile (M := M₁) p hε ((fitA a).price false) dir).gates
  let axes := alloc.slots.gridAxes (A := P.Label) (n := N₀) (F := fun _ => wb.frame whereAt)
    (fun a => (data a).s) (fun a => (data a).leaf) p hε fitB dir A₁ price raw.strike
    ref e₀ δ pos hpos hK
  -- The auxiliary formal matrix is immaterial by GraphData.leafCover_inVariables.
  -- The two actual matrices at every observation are part of obs.
  refine ⟨axes.slots, run (X := wb.X) (bank := wb.bank) (D₀ := D₀) (μ := μ)
    (K₁ := K₁) (env := env) P C prog y hy j₁ hw win wb.prep wb.present wb.future wb.disjoint
    hε dir raw first alloc.slots order (fun a => (data a).s) (fun a => (data a).leaf) fitB
    price axes roof ren hC hc hL hK₁ both hm hN plain he hσ hs hk hκ jc hj
    (fun _ _ _ => 1) s₁ l₁ f₁ wage store slope caps ?_⟩
  exact Filter.Eventually.of_forall fun o₁ a₀ _ =>
    Filter.Eventually.of_forall fun z hz' => obs o₁ a₀ z.1 z.2 hz'

end SectionConjecture.LogBound.MarkedCentres
