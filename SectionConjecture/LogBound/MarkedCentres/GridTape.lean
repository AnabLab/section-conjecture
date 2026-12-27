import SectionConjecture.LogBound.MarkedCentres.ReadTape
import SectionConjecture.LogBound.TraceCharts.GridObservation
import SectionConjecture.LogBound.TraceCharts.OrderedPrices
import SectionConjecture.LogBound.LocalSplitting.OrderedPairs

/-!
# Both observations on the issued score grid

Trperiod 982–1013 and trmean 190–268. Price every position of both
issued lists at the observed embedding. Feed the two palettes directly
to the Taylor comparisons on the original division tape.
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
  {X : Type} [Fintype X] {bank : Scored.Bank X}
  [NeZero N₀] [NeZero d₀]

open OperandSheets OperandLetters PlacementMean
attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports

variable {D₀ : Design}
  (win : Fin w₀ → D₀.I → R.WindowLetter paths frames levels h₀ N₀ d₀ bank.Leg)
  (prep : Fin w₀ → D₀.I ⊕ D₀.J → Slot D₀.q × List Bool → Equiv.Perm bank.Leg)
  (present future : Fin w₀ → Set bank.Leg)
  (disj : ∀ j, Disjoint (present j) (future j))
  {b₁ j₁ : ℕ} {q₁ M₁ A₁ K₁ : ℝ} {c₁ : RowLaws.Parameters}
  (gates : ArcGates w P c₁ b₁ j₁ (R.sheetCount paths frames levels w₀) M₁ q₁ A₁)
  (price : ℝ) (axes : CommonAxes (gates.internal price) f.π.a K₁)

local notation "count₀" => R.sheetCount paths frames levels w₀
local notation "ringC" => Receiver.Pullback.Cover patch.plus.toRingHom N₁
local notation "π" => fromCover patch.plus.toRingHom N₁
local notation "inc" => algebraMap patch.A ringC

local notation "zone" => SectionChart.region (Divisors.sections (Cut.divisors geom.q cuts hg) w.c)

variable (e₀ : ν.J ≃ Fin f.π.a) (p' : Nat.Primes) (c₂ N₂ : ℕ)
  (P₂ B₂ t₂ : ℝ)

variable {Λ : Type} [Fintype Λ] (Hs : HSlots (c₁.ordinary + c₁.privateDim) d₀)
  (Ax : Hs.ArcAxes Λ) (hne : Hs.jc ≠ Hs.js) (δ : ν.J → Hs.L)
  (hd : ∀ j, δ j ∈ (Axes.mk Hs.jc Hs.js hne).free)
  {ε : ℝ} (hε : 0 < ε) (dir : Bool) (env : Envelope)

local notation "σ₁" => signal (r.round.k i : ℝ) j₁
local notation "term₀" b:max => alignTerm p ε (D₀.pair.term σ₁ b)
local notation "fare" b:max => (fun _ : Fin w₀ => align p ε (D₀.pair.radius σ₁ b))
local notation "prepared" => (fun j (c : Address D₀.I D₀.q) =>
  BlockModel.SheetLeaf.prepare (BlockModel.WindowLetter.sheet (win j (Prod.fst c)))
    (prep j (Sum.inl (Prod.fst c)) (Prod.snd c)))
local notation "refs" => (fun j (r : Address D₀.J D₀.q) => prep j (Sum.inr (Prod.fst r)) (Prod.snd r))
local notation "frm" ord:max => HFrame.uniform (D := D₀) bank (fun i => Prod.snd (ord i))
  prep present future disj
local notation "S₀" => Sum.elim Ax.S Hs.S
local notation "ζ₀" => Function.Embedding.refl Hs.L
local notation "ζ₁" => Function.Embedding.refl (Option Λ ⊕ Hs.L)
local notation "rows₀" fit:max => GateBlock.marked
  (GateBlock.AtPrice.gates (GateBlock.AtPrice.compile (M := M₁) p hε (Banks.Fits.price fit false) dir))
  A₁ price gates.strike

variable {k₀ : Type} [Field k₀] [Algebra k₀ patch.A] {σ₀ : k₀ →+* ℂ}
  (D₂₀ : Set (Sol σ₀ patch.A))

set_option maxHeartbeats 400000 in
/-- At a fixed accepted label the two rows keep their own marked orders
and their own fits. Their distinguished slots refer to one reference row. -/
def GridTape : Prop :=
  geom.ReadsBoth l.T ν patch rightData e₀ N₁ cuts hg w.c p' c₂ N₂ P₂ B₂ t₂ (r.round.k i) →
  R.LetterEstimates paths frames patch.plus.toRingHom rightData.args patch.atOrigin hz
    D₂₀ p' b₀ c₂ N₂ P₂ B₂ t₂ (r.round.k i) →
  IsOpenImmersion (pairMap l.T patch.left patch.right) →
  Fintype.card (ν.J ⊕ ν.J) ≤ N₂ →
  (∀ j c, ∃ n, (win j c).atom.m = n * (win j c).atom.d) →
  (∀ j c, (Hs.e Hs.jc).val = Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels (win j c).atom.i)))) →
  Hs.e Hs.js = 1 →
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
    let m := gates.internal price a₀
    let m' := gates.internal price a'
    let := coordinates (k := k) patch.plus.toRingHom N₁ rightData.args
    ∀ (jσ jκ : m.L) (ζ : m.K), jσ ≠ jκ → m.ι ζ = Hs.ι Hs.ζ →
    ∀ (ψ : Hs.L ↪ m'.L), m'.e ∘ ψ = Hs.e → (∀ j, ψ (δ (e₀.symm j)) = axes.axis a' j) →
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
    let uA := (Axes.arc U₂ weight c₂ P₁ y₂ E₂ Ax.e Hs.e none err n₂ slot δ hE hd).transport
      twist.toRingEquiv.toRingHom
    let uB := Axes.common E₂ Hs.e δ hd
    let ob' := axes.slots.recover b₁ (o₁, a', t')
    let a := fun j => (Pullback.fibre patch.plus.toRingHom patch.atOrigin hz).symm (rA.base j)
    let lead := fun j => Pullback.origin patch.plus.toRingHom patch.atOrigin χ (a j)
    let common := fun j => twist.toRingEquiv.toRingHom.comp (qb (pair.symm (rB.base j)))
    ∀ (oa : Fin count₀ ≃ Fin rA.marks × Fin w₀) (ob : Fin count₀ ≃ Fin rB.marks × Fin w₀)
      (la : ∀ j, Receiver.Lift k (lead j) (some : ν.J ⊕ ν.J → Option (ν.J ⊕ ν.J)))
      (lb : ∀ j, Receiver.Lift k (common j) (freeze (X := ν.J) (I := ν.J))),
    let ma := orderedSheet Cᵣ.P.zeroPoint χ rA
    let mb := orderedSheet b₂ χ rB
    (∀ j, ∃ z ∈ D₂₀, (o₁.1.1.comp (common j)).comp inc = z.toRingHom) →
    (∀ j i c, (win i c).sheet.InField (ma j) h₀ (la (rA.lift j)) π uA (Set.range Hs.ι)) →
    (∀ j i c, (win i c).sheet.InField (mb j) h₀ (lb (rB.lift j)) π uB (Set.range Hs.ι)) →
    ∀ (jc : Unit ↪ Hs.L) (jc' : Unit ↪ (Option Λ ⊕ Hs.L)), jc () = Hs.jc → jc' () = .inr Hs.jc →
    (∀ j c, ∃ s : GrowthBudget Hs.K (Hs.e ∘ jc), Stored Hs.ι s (win j c).seed.series) →
    ∀ {ia : ∀ i : Fin count₀, ∀ c : D₀.I, Ink (R.M.D.coords R.M.line R.M.cusp
          ((frames (win (oa i).2 c).atom.i).level b₀)).Var}
      {ib : ∀ i : Fin count₀, ∀ c : D₀.I, Ink (R.M.D.coords R.M.line R.M.cusp
          ((frames (win (ob i).2 c).atom.i).level b₀)).Var}
      (litA : ∀ i c, (win (oa i).2 c).sheet.LitAt (ma (oa i).1) h₀ (ia i c))
      (litB : ∀ i c, (win (ob i).2 c).sheet.LitAt (mb (ob i).1) h₀ (ib i c))
      (sA : GrowthBudget Hs.K (Sum.elim Ax.e Hs.e)) (sB : GrowthBudget Hs.K Hs.e)
      (last : Fin count₀ → Bool → (Block bank.W.gen.portLayout (Option Λ ⊕ Hs.L) Hs.K)ˣ),
    let issueA := R.issuedLetters paths frames levels h₀ (bank := bank) (D₁ := D₀) (c₁ := c₁)
      win π uA oa ma (fun j => lead (rA.lift j)) (fun j => la (rA.lift j)) Ax.full ζ₁ jc' litA
    let issueB := R.issuedLetters paths frames levels h₀ (bank := bank) (D₁ := D₀) (c₁ := c₁)
      win π uB ob mb (fun j => common (rB.lift j)) (fun j => lb (rB.lift j)) Hs ζ₀ jc litB
    let bound := M₁ + ε / (units (P.two w) b₁ j₁).R
    ∀ (fitA : ((HSlots.arc (F := frm oa) Ax sA issueA).banks last).Fits (P.two w) b₁ j₁ bound env)
      (fitB : ((Hs.common (F := frm ob) sB issueB).banks fun _ _ => 1).Fits (P.two w) b₁ j₁ bound env),
    let rowA := rows₀ fitA
    let rowB := rows₀ fitB
    gates.lead price a' = rowA → m' = rowB →
    (∀ j, tint m'.e m'.S (palette m' ob').2 (ψ j) =
      tint Hs.e Hs.S (palette rowB ob').2 j) →
    SharedSlot axes.slots m rowA jκ (.inr Hs.jc) → SharedSlot axes.slots m rowA jσ (.inr Hs.js) →
    SharedSlot axes.slots m rowB jκ Hs.jc → SharedSlot axes.slots m rowB jσ Hs.js →
    OnTape w C R paths frames levels geom.q cuts hg patch rightData hz h₀ prepared gates
      price axes (term₀ (!dir)) (term₀ dir) refs present future (fare (!dir)) (fare dir)
      H₀ L₀ o₁ a₀ a' t' jσ jκ ζ

private theorem transfer_grid {X : Type 1} {Y : Type} (P : X → Y → Prop) {x x' : X} {y y' : Y}
    (hx : x = x') (hy : y = y') (h : P x' y') : P x y := by
  rw [hx, hy]
  exact h

set_option maxHeartbeats 400000 in
/-- Apply the uniform moving prices at both orders. The actual seed is
stored on the common cusp coordinate in each list. -/
theorem on_tape_at_grid :
    GridTape w C R paths frames levels geom cuts hg ν patch rightData hz h₀
      (D₀ := D₀) (bank := bank) win prep present future disj gates price axes e₀ p' c₂ N₂ P₂ B₂ t₂
      Hs Ax hne δ hd hε dir env D₂₀ := by
  intro reads estimates hopen hI hjet hκ hσ F V₁ D₂ _ _ φ₀ v b U₂ a₂ H₂ L₂ weight P₁ y₂
    E₂ hE err n₂ slot hL hN hD hn hS H₀ L₀ both o₁ a₀ a' t' accepted χ v₀ m m' alg
    jσ jκ ζ hm hζ ψ hψ hδ ΓA ΓB _ _ _ _ b₂ rA rB twist pair qb χ₀ hl hr hb uA uB ob'
    a lead common oa ob la lb ma mb hτ fa fb jc jc' hj hj' hseed ia ib litA litB sA sB last
    issueA issueB bound fitA fitB rowA rowB eqA eqB hy hcA hsA hcB hsB
  have hc := (patch.ordered_pairs N₁ χ twist hopen hz rA.base rB.base pair v₀ qb hl hr hb).2.2.1
  have prices := R.ordered_prices paths frames patch.plus.toRingHom rightData.args patch.atOrigin
    hz D₂₀ p' b₀ c₂ N₂ P₂ B₂ t₂ estimates U₂ weight P₁ y₂ E₂ hE Ax.e Hs.e none err n₂ slot
    δ hd twist.toRingEquiv.toRingHom hL hI hN hD hn S₀ hS levels h₀ win hjet hκ hσ χ b₂ rA rB
    oa ob common hc Hs.ι o₁.1.1 hτ la lb fa fb
  refine on_tape_of_readings w C R paths frames levels geom cuts hg ν patch rightData hz h₀
    prepared gates price axes (term₀ (!dir)) (term₀ dir) refs present future (fare (!dir))
    (fare dir) e₀ p' c₂ N₂ P₂ B₂ t₂ reads U₂ weight P₁ y₂ E₂ hE Ax.e Hs.e none err n₂ slot
    δ hd hL hN hD S₀ hS both o₁ a₀ a' t' accepted jσ jκ ζ ψ hψ hδ ΓA ΓB b₂ rA rB twist pair
    qb hl hr hb (palette rowA ob').2 E₂ oa ob la lb ?_ ?_
  · refine transfer_grid (fun row z =>
        R.AtObservation (H₀ := H₀) (L₀ := L₀) (ζ := ζ) (η := some) (k₁ := k)
          paths frames levels h₀ prepared m row jσ jκ o₁ a' t'
          (term₀ (!dir)) (term₀ dir) refs present future (fare (!dir)) (fare dir) π uA
          oa ma (fun j => lead (rA.lift j)) (fun j => la (rA.lift j)) z)
        eqA rfl ?_
    have ha : Ax.full.js ≠ Ax.full.jc := fun he => hne (Sum.inr.inj he.symm)
    have hs : ∀ j c, ∃ s : GrowthBudget Hs.K (Ax.full.e ∘ jc'),
        Stored Hs.ι s (win j c).seed.series := by
      have he : Ax.full.e ∘ jc' = Hs.e ∘ jc := by
        funext t
        cases t
        exact (congrArg Ax.full.e hj').trans (congrArg Hs.e hj).symm
      rw [he]
      exact hseed
    exact R.at_grid (H₀ := H₀) (L₀ := L₀) (ζ := ζ) (s₀ := axes.slots)
      paths frames levels h₀ (bank := bank) (D₁ := D₀) win prep present future disj
      m A₁ price gates.strike jσ jκ o₁ a' t' π uA oa ma (fun j => lead (rA.lift j))
      (fun j => la (rA.lift j)) Ax.full ζ₁ jc' litA sA last p hε fitA dir hm ha hcA hsA hj'
      hζ rfl rfl hs prices.1
  · refine transfer_grid (fun row z =>
        R.AtObservation (H₀ := H₀) (L₀ := L₀) (ζ := ζ) (η := freeze) (k₁ := k)
          paths frames levels h₀ prepared m row jσ jκ o₁ a' t'
          (term₀ (!dir)) (term₀ dir) refs present future (fare (!dir)) (fare dir) π uB
          ob mb (fun j => common (rB.lift j)) (fun j => lb (rB.lift j)) z)
        eqB (funext hy) ?_
    exact R.at_grid (H₀ := H₀) (L₀ := L₀) (ζ := ζ) (s₀ := axes.slots)
      paths frames levels h₀ (bank := bank) (D₁ := D₀) win prep present future disj
      m A₁ price gates.strike jσ jκ o₁ a' t' π uB ob mb (fun j => common (rB.lift j))
      (fun j => lb (rB.lift j)) Hs ζ₀ jc litB sB (fun _ _ => 1) p hε fitB dir hm hne.symm hcB hsB
      hj hζ rfl rfl hseed prices.2

end SectionConjecture.LogBound.MarkedCentres
