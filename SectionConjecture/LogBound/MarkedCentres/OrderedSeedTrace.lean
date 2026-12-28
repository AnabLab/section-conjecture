import SectionConjecture.LogBound.MarkedCentres.SeedPricedIssued
import SectionConjecture.LogBound.MarkedCentres.OrderedSeedGerms
import SectionConjecture.LogBound.PriceChange.WireDepth

/-!
# Coverage on the actual ordered H rows

Trperiod 982–1013 and trmean 190–268, 316–323. The two orders of each label
are fixed before taking the outer observation. Apply the time and error
bounds on the corrected moving alphabet and use the independent common
increments of that same layout. The conclusion retains the original law
and the raw strike of the two compiled arrays.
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
  {Bᵣ : TorusCharts.Centre Uᵣ N Kᵣ L}
  {Seed : Type} {J I Hᵣ : Seed → Type} {Dᵣ : ∀ t, Bᵣ.Paths (J t) (I t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : V.family.Normalized l.T}
  {ι : Type} {zᵣ : ι → l.T.R}
  {Cᵣ : (TorusCharts.Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport SeedLines

variable (R : SeedLines Cᵣ) (frames : ∀ t, SeedFrames (R.line t).cage.W)
    [Fintype Seed] (levels : Seed → ℕ) (pitch : ℕ+)
    (hpitch : ∀ t, Nat.card (GL (frames t).I (ZMod (2 ^ levels t))) ∣ pitch.val)
    [DecidableEq Seed] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [FiniteDimensional Kᵣ L]

local notation "N₁" => Cᵣ.P.Cover Bᵣ.ring
local notation "R₁" => Localization.Away Cᵣ.P.d

open OAI.Analysis.Harmonic MeasureTheory Arith ReceiverCost RowLaws PriceRows
open scoped OAI.Analysis.Harmonic EmbeddingLaw
open CostedLists Volume SignedSamples Scored Trace MarkedCatalogue
open Tensor Schanuel Schanuel.Presentation Schanuel.Window Schanuel.ThermalPrice
open Schanuel.Pairing Schanuel.Circuit Pivot FullRows
attribute [local instance] Packet.positive TraceRows.Slots.outer_prob

open Presentation Circuit CAT Window HodgeBounds.FourierGates
open HodgeBounds.DiagramBounds BoundaryCosts LeafTemplates LeafPlacement
open Seating Arena SeedCompilation Adapter ShiftedLattice Construction
open OperandSheets OperandLetters PriceChange SeedEstimates.ArchSlice
open scoped Grid Alphabet
local instance orderedSeedTraceSky : InterpolationSystem := recovery.sky

local notation "Towers" => SeedLines.AtOrder.joint R frames levels pitch hpitch
local notation "xb" => SeedLines.AtOrder.base R frames levels pitch hpitch

variable (geom : TraceCharts.Perturbation f.π.toProjector)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut f.π.A) (hg : 0 < f.π.a)
    (i₀ : ι₀) (hT : (targetCart f.π.toProjector).hom ⁻¹ᵁ (cuts i₀).locus ≤
      (principalEmb l.T Cᵣ.P.d).opensRange)

    {H₀ L₀ : ℝ} {b₀ : ℕ} (h₀ : 1 ≤ b₀)
    (disc : R.Discs)
    (hi : ∀ t, b₀ ≤ levels t) (base₀ : ∀ t, (R.line t).M.D.R →+* qbar)

local notation "zone" => SectionChart.region (Divisors.sections (Cut.divisors geom.q cuts hg) w.c)
local notation "domain₀" => Region.domain zone L₀
local notation "target₀" => targetCart f.π.toProjector
local notation "scale₀" => (r.round.k i : ℝ)

open Groups Arith SeedLines

open AffinePackets.Graph.Extensions LocalSplitting Specialize Receiver Receiver.Pullback
open Radial Ground
attribute [local instance] PairPatch.ring PairPatch.alg PairPatch.RightData.ring
  PairPatch.RightData.alg
attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {ν : InverseChart.Parameters l.T.origin u}
  {patch : PairPatch l.T Cᵣ.P.d (u ∘ ν.index) ν.coord}
  {rightData : patch.RightData} {e₀ : ν.J ≃ Fin f.π.a}
  {p' : Nat.Primes} {c₂ N₂ : ℕ} {P₂ B₂ t₂ : ℝ}

local notation "ringC" => Receiver.Pullback.Cover patch.plus.toRingHom N₁
local notation "π" => fromCover patch.plus.toRingHom N₁
local notation "inc" => algebraMap patch.A ringC


open PriceChange.RoleSlots

include hT hi base₀ in
set_option maxHeartbeats 400000 in
/-- For one H key, supply the original marked arrays and interpolation.
Both path comparisons, including all possible common starts, and both
convergence tests are consequences. -/
theorem ordered_seed_trace [Algebra.IsAlgebraic ℚ k]
    {P₀ : ∀ t, ℝ → ((R.line t).M.D.R →+* ℂ) → Prop} (hP : ∀ t, Growth (P₀ t))
    (hH : 1 ≤ H₀) (hL : 0 ≤ L₀) {K₀ : ℝ} (hK : H₀ * (1 + L₀) < K₀)
    (hb : ∀ χ, overPeriod geom.q cuts hg (periodProjection target₀ Cᵣ) L₀ χ →
      ∀ t, (R.line t).seedDiscAt H₀ L₀ χ (disc t χ) ∧
        ∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) → P₀ t L₀ (disc t χ s))
    {C₀ : ℝ} (hl : L₀ ≤ scale₀) (hC : 0 ≤ C₀)
    (hk' : K₀ ≤ C₀ * scale₀) (C₂₀ L₁ : ℕ)
    {J₀ α₀ η' : ℝ} (s₀ : SeedEstimates.Program scale₀ η' J₀ α₀) :
    ∀ᶠ b₁ in atTop,
    ∀ {c₁ : RowLaws.Parameters} {band : Scales.Band} {N₀ : ℕ}
      (plan : ProgramModes c₁ band N₀ (r.round.k i)) (y : band.ProgramMode N₀),
      plan.orders.start ≤ b₁ →
    ∀ (j₁ : ℕ) {B₀ : Type} [Fintype B₀] {ι₁ : B₀ → Type} [∀ z, Finite (ι₁ z)]
      (v : Moving ι₁ scale₀ J₀ α₀)
      (sources : ∀ t, R.BeltSource frames levels b₀ (SeedEstimates.band ι₁ v.p t))
      (norm : R.TicketShift frames levels pitch hpitch),
      (∀ t, (sources t).l ≤ L₁ ∧ (sources t).jets ≤ C₂₀) → Ready (r.round.k i) v.m v.p →
    let η := Flags.Amplitude.dyadic y.val.val.2.2
    let ma := DiagramBounds.size v.budget.invoice.recipe.pile * movingRate H₀ C₀ (C₂₀ + 1) L₁
    ∀ {w₀ : ℕ} [NeZero w₀] (M : Reg ℕ) (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R₀ : Type} {m₁ m₂ : Menu} (hm : v.prep.meal.menu = m₁) (hm' : s₀.prep.meal.menu = m₂)
    {t₁ C₂ ζ : ℝ} {r₁ : R₀ → List ℝ}
      (fit : Fits (Sum.elim (pairSites (r.round.k i : ℝ) m₁ m₂) r₁) t₁)
    (F : SignalTerms.Tree R₀) (q : ℕ) (hc₂ : 0 < C₂) (K₂ : ℝ) (hz : 0 < ζ)
    (D₀ : DigitLayout (v.page η (j₁ + 3)) M (scalarPage s₀ (j₁ + 3))
      (pairSites (r.round.k i : ℝ) m₁ m₂) r₁)
    (hw : (Reg.prod (v.page η (j₁ + 3)) (M.prod (scalarPage s₀ (j₁ + 3)))).Dyadic)
    {env : Envelope}
    {q₁ M₁ A₁ ε : ℝ} (hε : 0 < ε) (dir : Bool)
    (gates : ArcGates w P c₁ b₁ j₁ (AtOrder.sheetCount R frames levels pitch hpitch w₀) M₁ q₁ A₁)
    (price : ℝ)
    (roof : Roof qbar Set.univ) (rate : ℝ),
    ma + env.F ≤ rate →
    let Rows := BeltRows v η s₀ (j₁ + 3) M w₀ d hm hm' fit F q hc₂ K₂ hz D₀ hw b₁ c₁
      (AtOrder.sheetCount R frames levels pitch hpitch w₀) (P.two w) j₁ M₁ ε env
    ∀ arc common : P.Label → Rows,
    ∀ {Δ : Type} [Fintype Δ] [DecidableEq Δ] {layout : RoleSlots.Slots Δ c₁.ordinary c₁.privateDim}
    {wind : RoleSlots.Arc Δ → ℕ+} {shift : RoleSlots.Arc Δ → Circle}
    {ord : RoleSlots.Orders} {dep : RoleSlots.Depths} {σ₀ : ℝ}
    (roleA : ∀ a, (arc a).RoleView layout wind shift ord dep σ₀)
    (roleB : ∀ a, (common a).RoleView layout wind shift ord dep σ₀)
    (ix : Fin f.π.a ↪ Δ) (_anchor : P.Label),
    H₀ * (1 + L₀) < scale₀ ^ σ₀ → dep.Sm.val = K₀ →
    ord.em.val = pitch.val →
    (∀ τ : qbar →+* ℂ, s₀.P.w.s (Emb.ofCompleted none τ) ≤ dep.Ss.val) →
    ∀ (K' : IntermediateField ℚ k) [FiniteDimensional ℚ K']
    (_hK' : TorusCharts.Contains (f := f) E (R.joint_field f.π.toProjector K').choose)
    (_hU : U₀ ⊆ TraceRows.good (Cut.divisors geom.q cuts hg).M)
    (_hL' : (CommonAxes.observation_disk zone geom.q).choose ≤ L₀)
    (_hK₁ : (CommonAxes.observation_disk zone geom.q).choose_spec.choose ≤ dep.delta.val * scale₀)
    (_both : (zone).ContainsBoth (dep.delta.val * scale₀) L₀)
    {C₃ c₀ : ℝ} (hC₃ : 0 < C₃) (hc : 0 < c₀) {m₀ : ℕ}
    (_hm₀ : (pairDesign fit F q hc₂ K₂ hz).pair.letters ≤ m₀) (_hm₁ : (m₀ : ℝ) + 2 ≤ env.F)
    (family : ∀ z, SeedEstimates.CuspPath.Family s₀.P s₀.o s₀.d (SeedEstimates.band s₀.ι s₀.p z))
    (_hr : s₀.mesh = SeedEstimates.tateMesh family) (_own : ↑s₀.o.2.1 ⊆ Set.range s₀.φ)
    (_first : ∀ a, gates.first a = (arc a).compiled p hε dir)
    (_second : ∀ a, gates.second a = (common a).compiled p hε dir),

    ∀ (_reads : geom.ReadsBoth l.T ν patch rightData e₀ N₁ cuts hg w.c p' c₂ N₂ P₂ B₂ t₂ scale₀)
    (_hopen : IsOpenImmersion (pairMap l.T patch.left patch.right))
    {F₀ V₁ D₂ : Type} [Field F₀] [Fintype D₂]
    {φ₀ : F₀ →+* qbar} {v₀ : Emb qbar} {b₃ : ℕ} (U₂ : Rule φ₀ v₀ p' b₃)
    {a₂ : ℕ} {H₂ L₂ : ℝ} (weight : V₁ → ℕ) (P₁ : Ground.Chart φ₀ V₁ D₂ a₂ H₂ L₂)
    (y₂ : D₂ → Small φ₀ v₀ U₂.t b₃) (E₂ : IntermediateField ℚ qbar)
    (hE : ∀ x, φ₀ x ∈ E₂) (err : ν.J → Option Δ) (n₂ : ℕ) (slot : ν.J → V₁)
    (_hL₂ : 0 ≤ L₂) (_hN : Fintype.card D₂ ≤ N₂) (_hD : L₂ + U₂.D ≤ P₂)
    (hz₀ : patch.atOrigin.toRingHom.comp patch.plus.toRingHom = Cᵣ.P.zeroPoint)
    {k₀ : Type} [Field k₀] [Algebra k₀ patch.A] {σ₁ : k₀ →+* ℂ}
    {compact : Set (Sol σ₁ patch.A)} {D₁ L₃ : ℝ} {c₃ odd : ℕ}
    (_hdvd : ∃ n : ℕ, pitch.val ∣ odd * 2 ^ n)
    (frame : R.FrameEstimates frames patch.plus.toRingHom rightData.args
      rightData.etale patch.atOrigin hz₀ (freeze (X := ν.J) (I := ν.J)) b₀ compact p' D₁ L₃ c₃ odd)
    (hcut : c₃ ≤ c₂) (hL₃ : 0 ≤ L₃) (hP₂ : 0 ≤ P₂) (hD₀ : 0 ≤ D₁)
    (hB₂ : 0 < B₂) (ht₂ : 0 < t₂)
    (_hκ : (eventually_atTop.1 (R.pair_local_shots frames patch.plus.toRingHom
      rightData.args rightData.etale patch.atOrigin hz₀ frame hcut N₂ hL₃ hP₂ hD₀ hB₂ ht₂)).choose
      ≤ scale₀)
    (_hI : Fintype.card (ν.J ⊕ ν.J) ≤ N₂) (_hn : (n₂ : ℝ) ≤ scale₀ ^ 2)
    (_hc' : B₂ ≤ 1) (_ht : t₂ ≤ σ₀) (_ht' : t₂ ≤ 1)
    (_hcusp : B₂ * scale₀ ≤ dep.Sm.val) (_hδ : B₂ ≤ dep.delta.val)
    (_htime : B₂ ≤ dep.time.val) (_ha : t₂ ≤ dep.a) (_herr : B₂ ≤ dep.error.val)
    (twist : qbar ≃ₐ[ℚ] qbar),
    let := coordinates (k := k) patch.plus.toRingHom N₁ rightData.args
    let δ : ν.J → Bool ⊕ Δ := fun j => Sum.inr (ix (e₀ j))
    let hd : ∀ j, δ j ∈ wireAxes.free := fun _ => wire_free _
    let eB := ord.common ∘ (wire (Δ := Δ))
    let uA := (Axes.arc U₂ weight c₂ P₁ y₂ E₂ ord.extra eB none err n₂ slot δ hE hd).transport
      twist.toRingEquiv.toRingHom
    let uB := Axes.common E₂ eB δ hd
    let χ := fun a => (C a).ext.toQ
    let ψB := fun a => wire.trans (roleB a).port
    ∀ (ψA : ∀ a, Option Δ ⊕ Bool ⊕ Δ ↪ (arc a).Y)
      (_same : ∀ a x, ψA a (.inr x) = (roleA a).port (wire x))
      (_extra : ∀ a x, (arc a).depth (ψA a (.inl x)) = ord.extra x)
      (_depth : ∀ a x, (arc a).S (ψA a (.inl x)) = dep.arc scale₀ σ₀ (.inl x))
      {Γ : P.Label → Type} [∀ a, Fintype (Γ a)] [∀ a, Nonempty (Γ a)]
      (bB : P.Label → R₁ →+* k)
      (rA : ∀ a, MarkingOrder (Γ a) (fun j : Sol Cᵣ.P.zeroPoint N₁ => Sol j.toRingHom Towers))
      (rB : ∀ a, MarkingOrder (Γ a) (fun j : Sol (bB a) N₁ => Sol j.toRingHom Towers))
      (labelsA : ∀ a, (arc a).A ≃ Fin (rA a).marks)
      (labelsB : ∀ a, (common a).A ≃ Fin (rB a).marks)
      (_pair : ∀ a, Sol Cᵣ.P.zeroPoint N₁ ≃ Sol (bB a) N₁)
      (ptB : ∀ a, Sol (bB a) N₁ → ringC →+* qbar)
      (_left : ∀ a j, (ptB a j).comp ((inc).comp patch.left.toRingHom) =
        (twist.symm.toRingEquiv.toRingHom.comp (χ a)).comp ((C a).g.q (r.level i)).toRingHom)
      (_right : ∀ a j, (ptB a j).comp ((inc).comp patch.right.toRingHom) =
        (twist.symm.toRingEquiv.toRingHom.comp (χ a)).comp l.T.origin.toRingHom)
      (_base : ∀ a j, (ptB a j).comp π =
        (twist.symm.toRingEquiv.toRingHom.comp (χ a)).comp j.toRingHom),
    let origin := fun a j =>
      (Pullback.fibre patch.plus.toRingHom patch.atOrigin hz₀).symm ((rA a).base j)
    let lead := fun a j => Pullback.origin patch.plus.toRingHom patch.atOrigin (χ a) (origin a j)
    -- These are the reference points before any choice of an event pairing.
    let comm := fun a j =>
      twist.toRingEquiv.toRingHom.comp (ptB a ((rB a).base j))
    let markA := fun a => orderedSheet (D := Towers) (N := N₁) Cᵣ.P.zeroPoint (χ a) (rA a)
    let markB := fun a => orderedSheet (D := Towers) (N := N₁) (bB a) (χ a) (rB a)
    (∀ a (τ : qbar →+* ℂ), accepted (W := U₀) P.point.Z.points P.point.C.sample.s
      P.readings.shift a (τ.comp (subq P.point.C.sample.s.L)) →
      ∀ j, ∃ z ∈ compact, (τ.comp (comm a j)).comp inc = z.toRingHom) →
    ∀ (la : ∀ a j, Receiver.Lift k (lead a j) (some : ν.J ⊕ ν.J → Option (ν.J ⊕ ν.J)))
      (lb : ∀ a j, Receiver.Lift k (comm a j) (freeze (X := ν.J) (I := ν.J)))
      (ℓA ℓB : P.Label → PrescribedBranch ℂ)
      (σA σB : P.Label → qbar →+* ℂ)
      (θA : ∀ a, (arc a).Y → Circle) (θB : ∀ a, (common a).Y → Circle)
      (haxA : ∀ a (b : Bool), ψA a (cond b (.inr (.inl true)) (.inr (.inl false))) = (arc a).ax b)
      (haxB : ∀ a (b : Bool), ψB a (cond b (.inl true) (.inl false)) = (common a).ax b)
      (hsA : ∀ a, (arc a).S (ψA a (.inr (.inl true))) = (ℓA a).S true)
      (hcA : ∀ a, (arc a).S (ψA a (.inr (.inl false))) = (ℓA a).S false)
      (hsB : ∀ a, (common a).S (ψB a (.inl true)) = (ℓB a).S true)
      (hcB : ∀ a, (common a).S (ψB a (.inl false)) = (ℓB a).S false),
    (∀ a, ord.em = (ℓA a).d) → (∀ a, ord.em = (ℓB a).d) →
    let _dArc : DecidableEq (Option Δ) := Classical.typeDecidableEq _
    let _dWire : DecidableEq (Bool ⊕ Δ) := Classical.typeDecidableEq _
    (∀ a, let Z := arc a
          let PA := fun i j => R.ShotPrice frames levels pitch hpitch (markA a i) (sources j).i h₀
            (sources j).hi (la a ((rA a).lift i)) π uA (Z.depth ∘ ψA a) (ℓA a)
          ∀ i : Z.A, ∃ paid : (∀ j, PA (labelsA a i) j),
          (⟨Z.p i, Z.b i⟩ : Σ p : HRead v, p.moving.Chart Z.Y) =
            (⟨beltRead v (fun j => (sources j).translate
              (norm.raw (markA a (labelsA a i)))) paid (σA a)
               (Z.S ∘ ψA a) (hsA a) (hcA a) (θA a ∘ ψA a),
              beltChart v (fun j => (sources j).translate
              (norm.raw (markA a (labelsA a i)))) (σA a)
               Z.depth Z.S (θA a) (ψA a) Z.ax (haxA a) paid (hsA a) (hcA a)⟩ :
              Σ p : HRead v, p.moving.Chart Z.Y)) →
    (∀ a, let Z := common a
          let PB := fun i j => R.ShotPrice frames levels pitch hpitch (markB a i) (sources j).i h₀
            (sources j).hi (lb a ((rB a).lift i)) π uB (Z.depth ∘ ψB a) (ℓB a)
          ∀ i : Z.A, ∃ paid : (∀ j, PB (labelsB a i) j),
          (⟨Z.p i, Z.b i⟩ : Σ p : HRead v, p.moving.Chart Z.Y) =
            (⟨beltRead v (fun j => (sources j).translate
              (norm.raw (markB a (labelsB a i)))) paid (σB a)
               (Z.S ∘ ψB a) (hsB a) (hcB a) (θB a ∘ ψB a),
              beltChart v (fun j => (sources j).translate
              (norm.raw (markB a (labelsB a i)))) (σB a)
               Z.depth Z.S (θB a) (ψB a) Z.ax (haxB a) paid (hsB a) (hcB a)⟩ :
              Σ p : HRead v, p.moving.Chart Z.Y)) →
    ∃ slots : TraceRows.Slots c₁ f.π.a,
      Covered (R := roof) (w := w) (gates.lead price) (gates.internal price) slots
        zone (dep.delta.val * scale₀) L₀ (TraceBounds.ofControl zone hC₃ hc
          (rowControl env.F (rowRate m₀ rate))).cost := by
  filter_upwards [seed_priced_issued w C R frames levels pitch hpitch geom.q cuts
    hg i₀ hT h₀ disc hi base₀
    hP hH hL hK hb hl hC hk' C₂₀ L₁ s₀] with b₁ enough
  intro c₁ band N₀ plan y hy j₁ B₀ _ ι₁ _ v sources norm size ready η ma w₀ _ M d _
    R₀ m₁ m₂ hm hm' t₁ C₂ ζ r₁ fit F q hc₂ K₂ hz D₀ hw env q₁ M₁ A₁ ε hε dir
    gates price roof rate hrate Rows arc common Δ _ _ layout wind shift ord dep σ₀ roleA roleB
    ix anchor hs he horder ink K' _ hk'' hU hL' hK₁ both C₃ c₀ hC₃ hc m₀ hm₀ hm₁
      family hr own first second
    reads hopen F₀ V₁ D₂ _ _ φ₀ v₀ b₃ U₂ a₂ H₂ L₂ weight P₁ y₂ E₂ hE err n₂ slot hL₂ hN hD
    hz₀ k₀ _ _ σ₁ compact D₁ L₃ c₃ odd hdvd frame hcut hL₃ hP₂ hD₀ hB₂ ht₂ hκ hI hn
    hc' ht ht' hcusp hδ htime ha herr twist alg δ hd eB uA uB χ ψB
    ψA same extra depth Γ _ _ bB rA rB labelsA labelsB pair ptB left right base
    origin lead comm markA markB compactB la lb ℓA ℓB σA σB θA θB haxA haxB hsA hcA hsB hcB
    hℓA hℓB dArc dWire issuedA issuedB
  refine enough plan y hy j₁ v sources norm size ready M d hm hm' fit F q hc₂ K₂ hz D₀ hw
    hε dir gates price roof rate hrate arc common roleA roleB ix anchor hs he horder ink K'
    hk'' hU hL' hK₁ both hC₃ hc hm₀ hm₁ family hr own first second ?_
  let lead₀ : Blocks w P c₁ b₁ j₁ (AtOrder.sheetCount R frames levels pitch hpitch w₀) M₁ :=
    fun a => (arc a).compiled p hε dir
  let inner : Blocks w P c₁ b₁ j₁ (AtOrder.sheetCount R frames levels pitch hpitch w₀) M₁ :=
    fun a => (common a).compiled p hε dir
  let actual : ArcGates w P c₁ b₁ j₁
    (AtOrder.sheetCount R frames levels pitch hpitch w₀) M₁ q₁ A₁ :=
    { gates with first := lead₀, second := inner }
  let axes : CommonAxes (c := c₁) (actual.internal price) f.π.a (dep.delta.val * scale₀) :=
    BeltRows.issuedAxes p hε dir A₁ price gates.strike common roleB ix anchor
  refine Filter.Eventually.of_forall fun x₁ => ?_
  intro a₀ _ φ hφ ev hev x₀ hx G₀ Z
  refine Filter.Eventually.of_forall fun z => ?_
  intro obs localTags tagsA tagsB accepted₁ change
  have ca := (roleA z.1).arc_wire hB₂.le hc' ht ht' hcusp hδ htime ha herr
    (ψA z.1) (same z.1) (extra z.1) (depth z.1)
  have cb := (roleB z.1).common_wire hB₂.le hc' ht ht' hcusp hδ
  have pos (j : Fin f.π.a) : (common z.1).slot
      ((wire.trans (roleB z.1).port) (δ (e₀.symm j))) =
      finSumFinEquiv (.inl (axes.slots.order (.inr j))) := by
    dsimp only [δ]
    rw [e₀.apply_symm_apply]
    exact axes.position z.1 j
  rw [hφ] at accepted₁
  exact ordered_seed_germs (ax := wireAxes (Δ := Δ)) (ℓA := ℓA z.1) (ℓB := ℓB z.1)
    (H₀ := H₀) (K₁ := dep.delta.val * scale₀) (L₀ := L₀)
    w C R frames levels pitch hpitch geom cuts hg i₀ hT hε dir actual price h₀ disc
    v η s₀ M d hm hm' fit F q hc₂ K₂ hz D₀ hw arc common sources norm (fun χ h t => (hb χ h t).1)
    axes x₁ a₀ z.1 z.2 φ hφ ev hev hx reads hopen U₂ weight P₁ y₂ E₂ hE
    ord.extra eB none err n₂ slot δ hd hL₂ hN hD both rfl (ψA z.1) (ψB z.1)
    ca.1 cb.1 pos ca.2.2 cb.2.2 hz₀ (rA z.1) (rB z.1) (labelsA z.1) (labelsB z.1)
    twist (pair z.1) (ptB z.1) (left z.1) (right z.1) (base z.1)
    (haxA z.1) (haxB z.1) (σA z.1) (σB z.1) (θA z.1) (θB z.1)
    (hsA z.1) (hcA z.1) (hsB z.1) (hcB z.1)
    hdvd frame hcut hL₃ hP₂ hD₀ hB₂ ht₂ hκ hI hn horder rfl (hℓA z.1) (hℓB z.1)
    (compactB z.1 _ accepted₁) (la z.1) (lb z.1) (issuedA z.1) (issuedB z.1) Z tagsA tagsB change

end SectionConjecture.LogBound.MarkedCentres
