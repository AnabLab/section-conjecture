import SectionConjecture.LogBound.MarkedCentres.GridTape
import SectionConjecture.LogBound.TorusLevels.GridSlots
import SectionConjecture.LogBound.TorusLevels.WindowBank

/-!
# The two observations on the program of a uniform H key

Trchoice 407–425 and trmean 190–268. The lengths and both sets of
leaves refer to the original windows at every label. Read the common
axes from the actual internal rows and keep the two lead actions.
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
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking AGp.Mark JointPlan PeriodBoxes Sampling

variable [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  {P : Packet r E D B W t i w.q} (C : ∀ a : P.Label, Centre P a H)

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

local notation "N₁" => Cᵣ.P.Cover Bᵣ.ring

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart cᵣ).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

variable [DecidableEq J]

local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

variable [Fintype Λ₀] [Fintype J]

local notation "R₁" => Localization.Away Cᵣ.P.d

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

open InverseChart Radial Ground

variable
  (geom : TraceCharts.Perturbation f.π.toProjector)
  {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut f.π.A) (hg : 0 < f.π.a)
  (ν : InverseChart.Parameters l.T.origin u)
  (patch : PairPatch l.T Cᵣ.P.d (u ∘ ν.index) ν.coord)
  (rightData : patch.RightData)
  (hz : patch.atOrigin.toRingHom.comp patch.plus.toRingHom = Cᵣ.P.zeroPoint)
  {w₀ b₀ N₀ d₀ : ℕ} (h₀ : 1 ≤ b₀)
  [NeZero N₀] [NeZero d₀]

open OperandSheets OperandLetters PlacementMean
attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

variable {D₀ : Design} (wb : HSlots.WindowBank D₀ w₀)
  (win : Fin w₀ → D₀.I → R.WindowLetter paths frames levels h₀ N₀ d₀ wb.bank.Leg)
  {b₁ j₁ : ℕ} {q₁ M₁ A₁ K₁ : ℝ} {c₁ : RowLaws.Parameters}
  (raw : ArcGates w P c₁ b₁ j₁ (R.sheetCount paths frames levels w₀) M₁ q₁ A₁)
  (price : ℝ)

local notation "count₀" => R.sheetCount paths frames levels w₀
local notation "ringC" => Receiver.Pullback.Cover patch.plus.toRingHom N₁
local notation "π" => fromCover patch.plus.toRingHom N₁
local notation "inc" => algebraMap patch.A ringC

local notation "zone" => SectionChart.region (Divisors.sections (Cut.divisors geom.q cuts hg) w.c)

variable (e₀ : ν.J ≃ Fin f.π.a) (p' : Nat.Primes) (c₂ N₂ : ℕ)
  (P₂ B₂ t₂ : ℝ)

variable {Λ : Type} [Fintype Λ] {m₀ : ℕ} {κ₀ α₀ charge : ℝ}
  (alloc : HSlots.Allocation (c₁.ordinary + c₁.privateDim) d₀ Λ m₀ κ₀ α₀ charge)
  (hne : alloc.slots.jc ≠ alloc.slots.js) (δ : ν.J → alloc.slots.L)
  (hd : ∀ j, δ j ∈ (Axes.mk alloc.slots.jc alloc.slots.js hne).free)
  (whereAt : Fin (R.sheetCount paths frames levels w₀) → Fin w₀)
  (data : P.Label → HSlots.LabelData alloc wb whereAt N₀)
  {ε : ℝ} (hε : 0 < ε) (dir : Bool) {env : Envelope}
  (fitA : ∀ a, (data a).program.lead.Fits (P.two w) b₁ j₁
    (M₁ + ε / (units (P.two w) b₁ j₁).R) env)
  (fitB : ∀ a, (data a).program.internal.Fits (P.two w) b₁ j₁
    (M₁ + ε / (units (P.two w) b₁ j₁).R) env)
  (ref : P.Label) (pos : Fin f.π.a ↪ Fin c₁.ordinary)
  (hpos : ∀ j, alloc.slots.slot (δ (e₀.symm j)) = finSumFinEquiv (.inl (pos j)))
  (hK : ∀ j, alloc.slots.S (δ j) = K₁)

local notation "Hs" => alloc.slots
local notation "Ax" => alloc.axes
local notation "bank₀" => wb.bank
local notation "σ₁" => signal (r.round.k i : ℝ) j₁
local notation "term₀" b:max => alignTerm p ε (D₀.pair.term σ₁ b)
local notation "fare" b:max => (fun _ : Fin w₀ => align p ε (D₀.pair.radius σ₁ b))
local notation "prepared" => (fun j (c : Address D₀.I D₀.q) =>
  BlockModel.SheetLeaf.prepare (BlockModel.WindowLetter.sheet (win j (Prod.fst c)))
    (wb.prep j (Sum.inl (Prod.fst c)) (Prod.snd c)))
local notation "refs" => (fun j (r : Address D₀.J D₀.q) => wb.prep j (Sum.inr (Prod.fst r)) (Prod.snd r))
local notation "S₀" => Sum.elim alloc.axes.S alloc.slots.S
local notation "ζ₀" => Function.Embedding.refl alloc.slots.L
local notation "ζ₁" => Function.Embedding.refl (Option Λ ⊕ alloc.slots.L)
variable {k₀ : Type} [Field k₀] [Algebra k₀ patch.A] {σ₀ : k₀ →+* ℂ}
  (D₂₀ : Set (Sol σ₀ patch.A))


set_option maxHeartbeats 400000 in
/-- At an accepted label it suffices to identify the two issued leaf
functions and the windows. Both prices, the four shared slots and the
identity of the two palettes are taken on the compiled program. -/
def AtSlots : Prop :=
  let first : Blocks w P c₁ b₁ j₁ count₀ M₁ := fun a =>
    (GateBlock.AtPrice.compile (M := M₁) p hε ((fitA a).price false) dir).gates
  let second : Blocks w P c₁ b₁ j₁ count₀ M₁ := fun a =>
    (GateBlock.AtPrice.compile (M := M₁) p hε ((fitB a).price false) dir).gates
  let gates : ArcGates w P c₁ b₁ j₁ count₀ M₁ q₁ A₁ := {raw with first := first, second := second}
  let axes : CommonAxes (gates.internal price) f.π.a K₁ :=
    (Hs).gridAxes (A := P.Label) (n := N₀) (F := fun _ => wb.frame whereAt)
      (fun a => (data a).s) (fun a => (data a).leaf) p hε fitB dir A₁ price raw.strike
      ref e₀ δ pos hpos hK
  geom.ReadsBoth l.T ν patch rightData e₀ N₁ cuts hg w.c p' c₂ N₂ P₂ B₂ t₂ (r.round.k i) →
  R.LetterEstimates paths frames patch.plus.toRingHom rightData.args patch.atOrigin hz
    D₂₀ p' b₀ c₂ N₂ P₂ B₂ t₂ (r.round.k i) →
  IsOpenImmersion (pairMap l.T patch.left patch.right) →
  Fintype.card (ν.J ⊕ ν.J) ≤ N₂ →
  (∀ j c, ∃ n, (win j c).atom.m = n * (win j c).atom.d) →
  (∀ j c, ((Hs).e (Hs).jc).val = Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels (win j c).atom.i)))) →
  (Hs).e (Hs).js = 1 →
  ∀ {F V₁ D₂ : Type} [Field F] [Fintype D₂]
    {φ₀ : F →+* qbar} {v : Emb qbar} {b : ℕ} (U₂ : Rule φ₀ v p' b)
    {a₂ : ℕ} {H₂ L₂ : ℝ} (weight : V₁ → ℕ) (P₁ : Ground.Chart φ₀ V₁ D₂ a₂ H₂ L₂)
    (y₂ : D₂ → Small φ₀ v U₂.t b) (E₂ : IntermediateField ℚ qbar)
    (hE : ∀ x, φ₀ x ∈ E₂) (err : ν.J → Option Λ) (n₂ : ℕ) (slot : ν.J → V₁),
    0 ≤ L₂ → Fintype.card D₂ ≤ N₂ → L₂ + U₂.D ≤ P₂ → (n₂ : ℝ) ≤ (r.round.k i : ℝ) ^ 2 →
    (∀ j, B₂ * (r.round.k i : ℝ) ^ t₂ ≤ S₀ j) →
    ∀ {H₀ L₀ : ℝ}, (zone).ContainsBoth K₁ L₀ →
    ∀ (o₁ : axes.slots.Outer b₁) (a₀ a' : P.Label) (t' : UnitAddTorus (Fin f.π.a)),
      accepted (W := U₀) P.point.Z.points P.point.C.sample.s P.readings.shift a'
        (o₁.1.1.comp (subq P.point.C.sample.s.L)) →
    let χ := (C a').ext.toQ
    let v₀ := (C a').g.q (r.level i)
    let := coordinates (k := k) patch.plus.toRingHom N₁ rightData.args
    ∀ (ΓA ΓB : Type) [Fintype ΓA] [Nonempty ΓA] [Fintype ΓB] [Nonempty ΓB]
    (b₂ : R₁ →+* k)
    (rA : MarkingOrder ΓA (fun x : Sol Cᵣ.P.zeroPoint N₁ => Sol x.toRingHom Towers))
    (rB : MarkingOrder ΓB (fun x : Sol b₂ N₁ => Sol x.toRingHom Towers))
    (twist : qbar ≃ₐ[ℚ] qbar) (pair : Sol Cᵣ.P.zeroPoint N₁ ≃ Sol b₂ N₁)
    (qb : Sol Cᵣ.P.zeroPoint N₁ → ringC →+* qbar),
    let χ₀ := twist.symm.toRingEquiv.toRingHom.comp χ
    (∀ z, (qb z).comp ((inc).comp patch.left.toRingHom) = χ₀.comp v₀.toRingHom) →
    (∀ z, (qb z).comp ((inc).comp patch.right.toRingHom) = χ₀.comp l.T.origin.toRingHom) →
    (∀ z, (qb z).comp π = χ₀.comp (pair z).toRingHom) →
    let uA := (Axes.arc U₂ weight c₂ P₁ y₂ E₂ (Ax).e (Hs).e none err n₂ slot δ hE hd).transport
      twist.toRingEquiv.toRingHom
    let uB := Axes.common E₂ (Hs).e δ hd
    let a := fun j => (Pullback.fibre patch.plus.toRingHom patch.atOrigin hz).symm (rA.base j)
    let lead := fun j => Pullback.origin patch.plus.toRingHom patch.atOrigin χ (a j)
    let common := fun j => twist.toRingEquiv.toRingHom.comp (qb (pair.symm (rB.base j)))
    ∀ (oa : Fin count₀ ≃ Fin rA.marks × Fin w₀) (ob : Fin count₀ ≃ Fin rB.marks × Fin w₀)
      (la : ∀ j, Receiver.Lift k (lead j) (some : ν.J ⊕ ν.J → Option (ν.J ⊕ ν.J)))
      (lb : ∀ j, Receiver.Lift k (common j) (freeze (X := ν.J) (I := ν.J))),
    let ma := orderedSheet Cᵣ.P.zeroPoint χ rA
    let mb := orderedSheet b₂ χ rB
    (∀ j, ∃ z ∈ D₂₀, (o₁.1.1.comp (common j)).comp inc = z.toRingHom) →
    (∀ j i c, (win i c).sheet.InField (ma j) h₀ (la (rA.lift j)) π uA (Set.range (Hs).ι)) →
    (∀ j i c, (win i c).sheet.InField (mb j) h₀ (lb (rB.lift j)) π uB (Set.range (Hs).ι)) →
    ∀ (jc : Unit ↪ (Hs).L) (jc' : Unit ↪ (Option Λ ⊕ (Hs).L)), jc () = (Hs).jc → jc' () = .inr (Hs).jc →
    (∀ j c, ∃ s : GrowthBudget (Hs).K ((Hs).e ∘ jc), Stored (Hs).ι s (win j c).seed.series) →
    ∀ {ia : ∀ i : Fin count₀, ∀ c : D₀.I, Ink (R.M.D.coords R.M.line R.M.cusp
          ((frames (win (oa i).2 c).atom.i).level b₀)).Var}
      {ib : ∀ i : Fin count₀, ∀ c : D₀.I, Ink (R.M.D.coords R.M.line R.M.cusp
          ((frames (win (ob i).2 c).atom.i).level b₀)).Var}
      (litA : ∀ i c, (win (oa i).2 c).sheet.LitAt (ma (oa i).1) h₀ (ia i c))
      (litB : ∀ i c, (win (ob i).2 c).sheet.LitAt (mb (ob i).1) h₀ (ib i c)),
    let issueA := R.issuedLetters paths frames levels h₀ (bank := bank₀) (D₁ := D₀) (c₁ := c₁)
      win π uA oa ma (fun j => lead (rA.lift j)) (fun j => la (rA.lift j)) (Ax).full ζ₁ jc' litA
    let issueB := R.issuedLetters paths frames levels h₀ (bank := bank₀) (D₁ := D₀) (c₁ := c₁)
      win π uB ob mb (fun j => common (rB.lift j)) (fun j => lb (rB.lift j)) Hs ζ₀ jc litB
    (∀ i, (oa i).2 = whereAt i) → (∀ i, (ob i).2 = whereAt i) →
    (data a').leaf' = issueA → (data a').leaf = issueB →
    OnTape w C R paths frames levels geom.q cuts hg patch rightData hz h₀ prepared gates
      price axes (term₀ (!dir)) (term₀ dir) refs wb.present wb.future (fare (!dir)) (fare dir)
      H₀ L₀ o₁ a₀ a' t' (by exact (Hs).js) (by exact (Hs).jc) (by exact (Hs).ζ)

/-- The two marked rows at one program label. Only the slot and window
indices and the two functions of moving leaves are used from the layout. -/
private theorem nativeRows {D : Design} {v : RowLaws.Parameters} {κ : ℝ} {hk : 2 ≤ κ}
    {b j m n d w : ℕ} [NeZero n] [NeZero d] {M q ε : ℝ} {env : Envelope}
    {Λ : Type} [Fintype Λ] {m₀ : ℕ} {κ₀ α₀ charge : ℝ}
    {a : HSlots.Allocation (v.ordinary + v.privateDim) d Λ m₀ κ₀ α₀ charge}
    {B : HSlots.WindowBank D w} {f : Fin m → Fin w} (data : HSlots.LabelData a B f n)
    (p : ℕ) [Fact p.Prime] (hε : 0 < ε) (dir : Bool) (U W : ℝ) (hq : |q| ≤ M)
    (ha : data.program.lead.Fits hk b j (M + ε / (units hk b j).R) env)
    (hb : data.program.internal.Fits hk b j (M + ε / (units hk b j).R) env)
    (fa fb : Fin m → Fin w) (hf : ∀ i, fa i = f i) (hg : ∀ i, fb i = f i)
    (ua : Fin m → D.I → MovingLeaf n d (Option Λ ⊕ a.slots.L) B.bank.Leg)
    (ub : Fin m → D.I → MovingLeaf n d a.slots.L B.bank.Leg)
    (h₁ : data.leaf' = ua) (h₂ : data.leaf = ub) :
    ∃ (sa : ((HSlots.arc (F := B.frame fa) a.axes data.s' ua).banks data.last).Fits
      hk b j (M + ε / (units hk b j).R) env)
      (sb : ((a.slots.common (F := B.frame fb) data.s ub).banks fun _ _ => 1).Fits
      hk b j (M + ε / (units hk b j).R) env),
      (GateBlock.AtPrice.compile (M := M) p hε (ha.price false) dir).gates.marked U W hq =
        (GateBlock.AtPrice.compile (M := M) p hε (sa.price false) dir).gates.marked U W hq ∧
      (GateBlock.AtPrice.compile (M := M) p hε (hb.price false) dir).gates.marked U W hq =
        (GateBlock.AtPrice.compile (M := M) p hε (sb.price false) dir).gates.marked U W hq ∧
      ∀ {ι : Type} (x : Arch v b ι) (j₀ : a.slots.L),
        let y := (GateBlock.AtPrice.compile (M := M) p hε (hb.price false) dir).gates.marked U W hq
        let z := (GateBlock.AtPrice.compile (M := M) p hε (sb.price false) dir).gates.marked U W hq
        tint a.slots.e a.slots.S (palette y x).2 j₀ =
          tint a.slots.e a.slots.S (palette z x).2 j₀ := by
  have hef := funext hf
  subst fa
  have heg := funext hg
  subst fb
  subst ua ub
  exact ⟨ha, hb, rfl, rfl, fun _ _ => rfl⟩

set_option maxHeartbeats 400000 in
/-- Use the common substitution slots of the issued program itself. -/
theorem on_tape_at_slots :
    AtSlots w C R paths frames levels geom cuts hg ν patch rightData hz h₀ wb win raw
      price e₀ p' c₂ N₂ P₂ B₂ t₂ alloc hne δ hd whereAt data hε dir fitA fitB ref pos
      hpos hK D₂₀ := by
  unfold AtSlots
  intro first second gates axes reads estimates hopen hI hjet hκ hσ F V₁ D₂ _ _ φ₀ v b U₂
    a₂ H₂ L₂ weight P₁ y₂ E₂ hE err n₂ slot hL hN hD hn hS H₀ L₀ both o₁ a₀ a' t'
    accepted χ v₀ alg ΓA ΓB _ _ _ _ b₂ rA rB twist pair qb χ₀ hl hr hb uA uB
    a lead common oa ob la lb ma mb hτ fa fb jc jc' hj hj' hseed ia ib litA litB
    issueA issueB wA wB eqA eqB
  let d := data a'
  have rows := nativeRows (v := c₁) (D := D₀) (hk := P.two w) (b := b₁) (j := j₁)
    (m := count₀) (n := N₀) (d := d₀) (w := w₀) (q := q₁) (M := M₁) (env := env)
    (a := alloc) (B := wb) (f := whereAt) (data a') p hε dir A₁ price raw.strike
    (fitA a') (fitB a') (fun i => (oa i).2) (fun i => (ob i).2) wA wB issueA issueB eqA eqB
  have aF := rows.choose
  have bF := rows.choose_spec.choose
  have rowA := rows.choose_spec.choose_spec.1
  have rowB := rows.choose_spec.choose_spec.2.1
  have hy := rows.choose_spec.choose_spec.2.2 (axes.slots.recover b₁ (o₁, a', t'))
  have shared := axes.shared_samples a₀ ⟨(Hs).jc, (Hs).js, hne⟩ ζ₀
    (fun i => δ (e₀.symm i)) (fun i => hd _) (fun _ => rfl)
  have hpa := (shared
    ((GateBlock.AtPrice.compile (M := M₁) p hε (aF.price false) dir).gates.marked A₁ price raw.strike)
    (Sum.inr (Hs).js) (Sum.inr (Hs).jc) rfl rfl).2.2
  have hpb := (shared
    ((GateBlock.AtPrice.compile (M := M₁) p hε (bF.price false) dir).gates.marked A₁ price raw.strike)
    (Hs).js (Hs).jc rfl rfl).2.2
  have run := on_tape_at_grid w C R paths frames levels geom cuts hg ν patch rightData hz h₀
    (D₀ := D₀) (bank := bank₀) win wb.prep wb.present wb.future wb.disjoint gates price axes
    e₀ p' c₂ N₂ P₂ B₂ t₂ Hs Ax hne δ hd hε dir env D₂₀
  unfold GridTape at run
  have upto := run (H₀ := H₀) (L₀ := L₀) reads estimates hopen hI hjet hκ hσ
    U₂ weight P₁ y₂ E₂ hE err n₂ slot hL hN hD hn hS both o₁ a₀ a' t' accepted
  have step := upto (Hs).js (Hs).jc (Hs).ζ hne.symm rfl ζ₀ rfl (fun _ => rfl) ΓA ΓB b₂ rA rB twist pair
    qb hl hr hb oa ob la lb hτ fa fb jc jc' hj hj' hseed litA litB d.s' d.s d.last
  have applyFits := step aF bF
  have applyRows := applyFits rowA rowB
  have applyPalette := applyRows hy
  have result := applyPalette hpa.1 hpa.2 hpb.1 hpb.2
  exact result

end SectionConjecture.LogBound.MarkedCentres
