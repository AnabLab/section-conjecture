import SectionConjecture.LogBound.MarkedCentres.TaylorPoints
import SectionConjecture.LogBound.MarkedCentres.OuterBelts
import SectionConjecture.LogBound.TraceCharts.SeedObserved
import SectionConjecture.LogBound.TraceCharts.SeedLocalPair

/-!
# Comparison of both physical lists at one observation

Trperiod 982–1013 and trmean 190–268, 316–323. Use one graph over
the reference evaluation and the two orders supplied by the observed
label. The common germ works at every start with the required projection.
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
local instance orderedSeedSky : InterpolationSystem := recovery.sky

local notation "Towers" => SeedLines.AtOrder.joint R frames levels pitch hpitch
local notation "xb" => SeedLines.AtOrder.base R frames levels pitch hpitch

variable (geom : TraceCharts.Perturbation f.π.toProjector)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut f.π.A) (hg : 0 < f.π.a)
    (i₀ : ι₀) (hT : (targetCart f.π.toProjector).hom ⁻¹ᵁ (cuts i₀).locus ≤
      (principalEmb l.T Cᵣ.P.d).opensRange)
    {b₁ j₁ w₀ : ℕ} [NeZero w₀] {q₁ M₁ A₁ L₀ ε : ℝ} {c₁ : RowLaws.Parameters}
    (hε : 0 < ε) (dir : Bool)
    (gates : ArcGates w P c₁ b₁ j₁ (AtOrder.sheetCount R frames levels pitch hpitch w₀) M₁ q₁ A₁)
    (price : ℝ)
    {H₀ K₁ : ℝ} {b₀ : ℕ} (h₀ : 1 ≤ b₀)
    (disc : R.Discs)
local notation "zone" => SectionChart.region (Divisors.sections (Cut.divisors geom.q cuts hg) w.c)
local notation "domain₀" => Region.domain zone L₀
local notation "target₀" => targetCart f.π.toProjector
local notation "scale₀" => (r.round.k i : ℝ)

open Groups Arith SeedLines

variable {B₀ : Type} [Fintype B₀] {ι₁ : B₀ → Type} [∀ z, Finite (ι₁ z)]
    {J₀ α₀ η' : ℝ} (v : Moving ι₁ (r.round.k i : ℝ) J₀ α₀) (η : ℝ)
    (s₀ : SeedEstimates.Program (r.round.k i : ℝ) η' J₀ α₀) (M : Reg ℕ) (d : ℕ → ℕ)
    [∀ i, NeZero (d i)]
    {R₀ : Type} {m₁ m₂ : Menu} (hm : v.prep.meal.menu = m₁) (hm' : s₀.prep.meal.menu = m₂)
    {t₁ C₂ ζ : ℝ} {r₁ : R₀ → List ℝ}
      (fit : Fits (Sum.elim (pairSites (r.round.k i : ℝ) m₁ m₂) r₁) t₁)
    (F : SignalTerms.Tree R₀) (q : ℕ) (hc₂ : 0 < C₂) (K₂ : ℝ) (hz : 0 < ζ)
    (D₀ : DigitLayout (v.page η (j₁ + 3)) M (scalarPage s₀ (j₁ + 3))
      (pairSites (r.round.k i : ℝ) m₁ m₂) r₁)
    (hw : (Reg.prod (v.page η (j₁ + 3)) (M.prod (scalarPage s₀ (j₁ + 3)))).Dyadic)
    {env : Envelope}

variable (arc common : P.Label → BeltRows v η s₀ (j₁ + 3) M w₀ d hm hm' fit F q hc₂ K₂ hz
  D₀ hw b₁ c₁ (AtOrder.sheetCount R frames levels pitch hpitch w₀) (P.two w) j₁ M₁ ε env)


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

set_option maxHeartbeats 400000 in
/-- At the recovered observation, the two ordered price lists yield the moving
bounds and the central and common path comparisons for the same germ. -/
def OrderedSeedGerms : Prop :=
  ∀ (sources : ∀ t, R.BeltSource frames levels b₀ (SeedEstimates.band ι₁ v.p t))
    (norm : R.TicketShift frames levels pitch hpitch)
    (_hdisc : ∀ χ, overPeriod geom.q cuts hg (periodProjection target₀ Cᵣ) L₀ χ →
      ∀ t, (R.line t).seedDiscAt H₀ L₀ χ (disc t χ))
    (axes : CommonAxes (gates.internal price) f.π.a K₁)
    (x₁ : axes.slots.Outer b₁) (a₀ a₁ : P.Label) (t' : UnitAddTorus (Fin f.π.a))
    (φ : P.point.C.sample.s.L →ₐ[f.π.F] ℂ)
    (he : φ.toRingHom = x₁.1.1.comp (subq P.point.C.sample.s.L))
    (ev : P.Label → Evaluation Cᵣ (zone).B domain₀)
    (_hev : ∀ a : P.Label,
      letI : Algebra k ℂ := (x₁.1.1.comp (C a).ext.toQ).toAlgebra
      have hi : (algebraMap k ℂ).comp f.π.incl = algebraMap f.π.F ℂ := (C a).arch_incl x₁.1.1 φ he
      (ev a).emb = x₁.1.1.comp (C a).ext.toQ ∧
        ∀ v ∈ domain₀, (ev a).u v = chartValue l.T (pointAt hi target₀ geom.q.lie v))
    {x₀ : Space f.π.a} (hx : x₀ ∈ domain₀)
    (_reads : geom.ReadsBoth l.T ν patch rightData e₀ N₁ cuts hg w.c
      p' c₂ N₂ P₂ B₂ t₂ (r.round.k i))
    (_hopen : IsOpenImmersion (pairMap l.T patch.left patch.right))
    {F₀ V₁ D₂ A₂ J₂ : Type} [Field F₀] [Fintype D₂] [Fintype A₂] [Fintype J₂]
    {φ₀ : F₀ →+* qbar} {v₀ : Emb qbar} {b₃ : ℕ} (U₂ : Rule φ₀ v₀ p' b₃)
    {a₂ : ℕ} {H₂ L₂ : ℝ} (weight : V₁ → ℕ) (P₁ : Ground.Chart φ₀ V₁ D₂ a₂ H₂ L₂)
    (y₂ : D₂ → Small φ₀ v₀ U₂.t b₃) {ax : Axes J₂} (E₂ : IntermediateField ℚ qbar)
    (hE : ∀ x, φ₀ x ∈ E₂) (eA : A₂ → ℕ+) (eB : J₂ → ℕ+) (tA : A₂) (err : ν.J → A₂)
    (n₂ : ℕ) (slot : ν.J → V₁) (δ : ν.J → J₂) (hd : ∀ i, δ i ∈ ax.free)
    (_hL : 0 ≤ L₂) (_hN : Fintype.card D₂ ≤ N₂) (_hD : L₂ + U₂.D ≤ P₂)
    (_both : (zone).ContainsBoth K₁ L₀)
    (_second : gates.second a₁ = (common a₁).compiled p hε dir)
    (ψA : A₂ ⊕ J₂ ↪ (arc a₁).Y) (ψB : J₂ ↪ (common a₁).Y)
    (_hψA : (arc a₁).depth ∘ ψA = Sum.elim eA eB) (_hψB : (common a₁).depth ∘ ψB = eB)
    (_hδ : ∀ j, (common a₁).slot (ψB (δ (e₀.symm j))) =
      finSumFinEquiv (.inl (axes.slots.order (.inr j))))
    (_hSA : ∀ j, B₂ * scale₀ ^ t₂ ≤ (arc a₁).S (ψA j))
    (_hSB : ∀ j, B₂ * scale₀ ^ t₂ ≤ (common a₁).S (ψB j))
    {ΓA ΓB : Type} [Fintype ΓA] [Nonempty ΓA] [Fintype ΓB] [Nonempty ΓB]
    {bB : R₁ →+* k} (hz₀ : patch.atOrigin.toRingHom.comp patch.plus.toRingHom = Cᵣ.P.zeroPoint)
    (rA : MarkingOrder ΓA (fun j : Sol Cᵣ.P.zeroPoint N₁ => Sol j.toRingHom Towers))
    (rB : MarkingOrder ΓB (fun j : Sol bB N₁ => Sol j.toRingHom Towers))
    (labelsA : (arc a₁).A ≃ Fin rA.marks) (labelsB : (common a₁).A ≃ Fin rB.marks)
    (twist : qbar ≃ₐ[ℚ] qbar) (_pair : Sol Cᵣ.P.zeroPoint N₁ ≃ Sol bB N₁)
    (ptB : Sol bB N₁ → ringC →+* qbar)
    (_hl : ∀ j, (ptB j).comp ((inc).comp patch.left.toRingHom) =
      (twist.symm.toRingEquiv.toRingHom.comp (C a₁).ext.toQ).comp
        ((C a₁).g.q (r.level i)).toRingHom)
    (_hr : ∀ j, (ptB j).comp ((inc).comp patch.right.toRingHom) =
      (twist.symm.toRingEquiv.toRingHom.comp (C a₁).ext.toQ).comp l.T.origin.toRingHom)
    (_hb : ∀ j, (ptB j).comp π =
      (twist.symm.toRingEquiv.toRingHom.comp (C a₁).ext.toQ).comp j.toRingHom)

    {ℓA ℓB : PrescribedBranch ℂ}
    (haxA : ∀ b : Bool, ψA (cond b (ax.right A₂).sigma (ax.right A₂).cusp) = (arc a₁).ax b)
    (haxB : ∀ b : Bool, ψB (cond b ax.sigma ax.cusp) = (common a₁).ax b)
    (σA σB : qbar →+* ℂ) (θA : (arc a₁).Y → Circle) (θB : (common a₁).Y → Circle)
    (hsA : (arc a₁).S (ψA (ax.right A₂).sigma) = ℓA.S true)
    (hcA : (arc a₁).S (ψA (ax.right A₂).cusp) = ℓA.S false)
    (hsB : (common a₁).S (ψB ax.sigma) = ℓB.S true)
    (hcB : (common a₁).S (ψB ax.cusp) = ℓB.S false)
    {k₀ : Type} [Field k₀] [Algebra k₀ patch.A] {σ₁ : k₀ →+* ℂ}
    {compact : Set (Sol σ₁ patch.A)} {D₁ L₁ : ℝ} {c₃ odd : ℕ}
    (_hdvd : ∃ n : ℕ, pitch.val ∣ odd * 2 ^ n)
    (frame : R.FrameEstimates frames patch.plus.toRingHom rightData.args
      rightData.etale patch.atOrigin hz₀ (freeze (X := ν.J) (I := ν.J)) b₀ compact p' D₁ L₁ c₃ odd)
    (hcut : c₃ ≤ c₂) (hL₁ : 0 ≤ L₁) (hP₂ : 0 ≤ P₂) (hD₀ : 0 ≤ D₁)
    (hB₂ : 0 < B₂) (ht₂ : 0 < t₂)
    (_hκ : (eventually_atTop.1 (R.pair_local_shots frames patch.plus.toRingHom
      rightData.args rightData.etale patch.atOrigin hz₀ frame hcut N₂ hL₁ hP₂ hD₀ hB₂ ht₂)).choose
      ≤ scale₀)
    (_hI : Fintype.card (ν.J ⊕ ν.J) ≤ N₂) (_hn : (n₂ : ℝ) ≤ scale₀ ^ 2)
    (_order : (eB ax.cusp).val = pitch.val)
    (_hσ : eB ax.sigma = 1) (_hℓA : eB ax.cusp = ℓA.d) (_hℓB : eB ax.cusp = ℓB.d),
    let := coordinates (k := k) patch.plus.toRingHom N₁ rightData.args
    let χ := (C a₁).ext.toQ
    let τ := x₁.1.1
    let obs := axes.slots.recover b₁ (x₁, a₁, t')
    let A' := arc a₁
    let B' := common a₁
    let uA := (Axes.arc U₂ weight c₂ P₁ y₂ E₂ eA eB tA err n₂ slot δ hE hd).transport
      twist.toRingEquiv.toRingHom
    let uB := Axes.common E₂ eB δ hd
    let origin := fun j => (Pullback.fibre patch.plus.toRingHom patch.atOrigin hz₀).symm (rA.base j)
    let lead := fun j => Pullback.origin patch.plus.toRingHom patch.atOrigin χ (origin j)
    let comm := fun j => twist.toRingEquiv.toRingHom.comp (ptB (rB.base j))
    (∀ j, ∃ z ∈ compact, (τ.comp (comm j)).comp inc = z.toRingHom) →
    let ma := orderedSheet (D := Towers) (N := N₁) Cᵣ.P.zeroPoint χ rA
    let mb := orderedSheet (D := Towers) (N := N₁) bB χ rB
    ∀ (la : ∀ j, Receiver.Lift k (lead j) (some : ν.J ⊕ ν.J → Option (ν.J ⊕ ν.J)))
      (lb : ∀ j, Receiver.Lift k (comm j) (freeze (X := ν.J) (I := ν.J))),
    let PA := fun i j => R.ShotPrice frames levels pitch hpitch (ma i) (sources j).i h₀
      (sources j).hi
      (la (rA.lift i)) π uA (A'.depth ∘ ψA) ℓA
    (∀ i : A'.A, ∃ paid : (∀ j, PA (labelsA i) j),
      (⟨A'.p i, A'.b i⟩ : Σ p : HRead v, p.moving.Chart A'.Y) =
        (⟨beltRead v (fun j => (sources j).translate (norm.raw (ma (labelsA i))))
            paid σA (A'.S ∘ ψA) hsA hcA (θA ∘ ψA),
          beltChart v (fun j => (sources j).translate (norm.raw (ma (labelsA i))))
            σA A'.depth A'.S θA ψA A'.ax haxA paid hsA hcA⟩ :
          Σ p : HRead v, p.moving.Chart A'.Y)) →
    let PB := fun i j => R.ShotPrice frames levels pitch hpitch (mb i) (sources j).i h₀
      (sources j).hi
      (lb (rB.lift i)) π uB (B'.depth ∘ ψB) ℓB
    (∀ i : B'.A, ∃ paid : (∀ j, PB (labelsB i) j),
      (⟨B'.p i, B'.b i⟩ : Σ p : HRead v, p.moving.Chart B'.Y) =
        (⟨beltRead v (fun j => (sources j).translate (norm.raw (mb (labelsB i))))
            paid σB (B'.S ∘ ψB) hsB hcB (θB ∘ ψB),
          beltChart v (fun j => (sources j).translate (norm.raw (mb (labelsB i))))
            σB B'.depth B'.S θB ψB B'.ax haxB paid hsB hcB⟩ :
          Σ p : HRead v, p.moving.Chart B'.Y)) →
    let G₀ := AtOrder.graph R frames levels pitch hpitch (ev a₀) hx w₀
    letI : NeZero G₀.w := inferInstanceAs (NeZero w₀)
    ∀ Z : BeltCloud v η (j₁ + 3) d b₁ G₀,
        let localTags := fun row : BeltRows v η s₀ (j₁ + 3) M w₀ d hm hm' fit F q hc₂ K₂ hz
          D₀ hw b₁ c₁ (AtOrder.sheetCount R frames levels pitch hpitch w₀) (P.two w) j₁ M₁ ε env =>
          (∀ y, H₀ * (1 + L₀) < row.S (row.ax y)) ∧
          ∃ ρ > (1 : ℝ),
            (∀ z ∈ ball (0 : row.Y → ℂ) ρ, ∀ t, H₀ * (1 + L₀) < row.S t →
              ‖scale row.depth row.S t z‖ ^ (row.depth t).val < exp (-H₀ * (1 + L₀))) ∧
            ∀ u : Towers →+* ℂ, R.onDiscs frames levels pitch hpitch disc H₀ L₀ u →
              ∀ w l, Z.tags u w l = ticketTags norm v η (j₁ + 3) b₁ sources h₀ disc
                x₁.1.1 row.depth row.S (row.ax true) (row.ax false) ρ (row.angles obs) u l
        localTags (arc a₁) → localTags (common a₁) →
        (∃ (d' : R₁ ≃+* R₁) (j : N₁ ≃+* N₁) (e : Towers ≃+* Towers),
          (∀ t, j.toRingHom.comp (R.coverBase t) = R.coverBase t) ∧
          (∀ a, j (algebraMap R₁ N₁ a) = algebraMap R₁ N₁ (d' a)) ∧
          (∀ a, e (algebraMap N₁ Towers a) = algebraMap N₁ Towers (j a)) ∧
          (∀ v ∈ domain₀, ((ev a₁).ρ hx v).comp d'.toRingHom = (ev a₀).ρ hx v) ∧
          ∀ u : Towers →+* qbar, (xb u).comp j.toRingHom = xb (u.comp e.toRingHom) ∧
            R.SameReadings frames levels pitch hpitch u (u.comp e.toRingHom)) →
        (arc a₁).MovingAt x₁.1.1 ∧ (common a₁).MovingAt x₁.1.1 ∧
        (∃ (path : ℂ → Space f.π.a) (V : Set ℂ), IsOpen V ∧ Convex ℝ V ∧
          0 ∈ V ∧ 1 ∈ V ∧ DifferentiableOn ℂ path V ∧ Set.MapsTo path V domain₀ ∧
          path 1 ∈ (zone).C ∧ (arc a₁).Germ G₀ Z obs path) ∧
        ∀ y ∈ (zone).D, TraceRows.project (zone).B y =
          w.c.values P.point.Z.points P.point.C.sample.s P.readings.shift φ a₁ →
          let path := fun u => y + geom.q.κ (axes.ray x₁ t' a₁ u)
          ∀ ρ > 1, DifferentiableOn ℂ path (ball 0 ρ) →
            Set.MapsTo path (ball 0 ρ) domain₀ → (common a₁).Germ G₀ Z obs path

include hT in
set_option maxHeartbeats 400000 in
/-- At a single recovered observation the two orderings give both moving
estimates, the path to the central set and all the projected common paths.
The observation is fixed before either list is read. -/
theorem ordered_seed_germs :
    OrderedSeedGerms w C R frames levels pitch hpitch geom cuts hg hε dir gates price h₀ disc
      v η s₀ M d hm hm' fit F q hc₂ K₂ hz D₀ hw arc common
      (L₀ := L₀) (H₀ := H₀) (K₁ := K₁) (ν := ν) (patch := patch) (rightData := rightData)
      (e₀ := e₀) (p' := p') (c₂ := c₂) (N₂ := N₂) (P₂ := P₂) (B₂ := B₂) (t₂ := t₂) := by
  intro sources norm hdisc axes x₁ a₀ a₁ t' φ he ev hev x₀ hx reads hopen F₀ V₁ D₂ A₂ J₂ _ _ _ _ φ₀
    v₀ b₃ U₂ a₂ H₂ L₂ weight P₁ y₂ ax E₂ hE eA eB tA err n₂ slot δ hd hL hN hD both second ψA
    ψB hψA hψB hδ hSA hSB ΓA ΓB _ _ _ _ bB hz₀ rA rB labelsA labelsB twist pair ptB hl hr hb ℓA
    ℓB haxA haxB σA σB θA θB hsA hcA hsB hcB k₀ _ _ σ₁ compact D₁ L₁ c₃ odd hdvd frame
      hcut hL₁ hP₂ hD₀
    hB₂ ht₂ hκ hI hn order hσ hℓA hℓB
  intro alg χ τ obs A' B' uA uB origin lead comm acceptedB ma mb la lb PA issuedA PB issuedB
    G₀ Z localTags tagsA tagsB change
  obtain ⟨d', j, e', hj₀, hj, he', hρ, he₀⟩ := change
  let mA := fun a => ((arc a).compiled p hε dir).marked A₁ price gates.strike
  let mB := (B'.compiled p hε dir).marked A₁ price gates.strike
  have hrow : gates.internal price a₁ = mB :=
    congrArg (fun Q => GateBlock.marked Q A₁ price gates.strike) second
  have read :=
    (C a₁).taylor_order_at_points (params := c₁) (T₁ := Towers)
      reads hopen U₂ weight P₁ y₂ E₂ hE eA eB tA err n₂ slot δ hd hL hN hD both
      mA mB axes hrow x₁ t' φ he ψA ψB hψA hψB hδ hSA hz₀ rA rB labelsA labelsB
      twist pair ptB hl hr hb E₂
  have hp := (eventually_atTop.1 (R.pair_local_shots frames patch.plus.toRingHom
    rightData.args rightData.etale patch.atOrigin hz₀ frame hcut N₂ hL₁ hP₂
      hD₀ hB₂ ht₂)).choose_spec
    scale₀ hκ
  have hD₁ := hp.1
  have prices := hp.2 U₂ weight P₁ y₂ E₂ hE eA eB tA err n₂ slot δ hd
    twist.toRingEquiv.toRingHom hL hI hN hD hn levels pitch hpitch hdvd h₀
    (band := SeedEstimates.band ι₁ v.p) sources order hσ ℓA ℓB hℓA hℓB
    (A'.depth ∘ ψA) (B'.depth ∘ ψB) hψA hψB
    χ bB rA rB comm read.2.2.2.2.1 la lb τ acceptedB
  let : Algebra k ℂ := (τ.comp (C a₀).ext.toQ).toAlgebra
  have hi₀ := (C a₀).arch_incl τ φ he
  have hi := (C a₁).arch_incl τ φ he
  let w' := rightData.r ∘ rightData.coord
  have pointA := R.observed_belt (slots := axes.slots) frames levels pitch hpitch target₀
    geom.q cuts hg i₀ hi₀ (ev a₀) hx hT w.c (Set.Subset.refl _) (hev a₀).2 disc
    A' Z x₁ a₁ t' h₀ norm sources patch uA Cᵣ.P.zeroPoint χ rA w' some
    ψA haxA σA θA hsA hcA (ev a₁) (τ.comp χ) hi (hev a₁).2
    d' j e' hj he' hρ hj₀ he₀ rightData.etale ((zone).open_domain L₀) hdisc
    read.1 labelsA lead read.2.2.1 read.2.2.2.1 hD₁ hSA la issuedA prices.1 tagsA.1 tagsA.2
  have pointB := R.observed_belt (slots := axes.slots) frames levels pitch hpitch target₀
    geom.q cuts hg i₀ hi₀ (ev a₀) hx hT w.c (Set.Subset.refl _) (hev a₀).2 disc
    B' Z x₁ a₁ t' h₀ norm sources patch uB bB χ rB w' (freeze (X := ν.J) (I := ν.J))
    ψB haxB σB θB hsB hcB (ev a₁) (τ.comp χ) hi (hev a₁).2
    d' j e' hj he' hρ hj₀ he₀ rightData.etale ((zone).open_domain L₀) hdisc
    read.2.1 labelsB comm read.2.2.2.2.1 read.2.2.2.2.2.1 hD₁ hSB lb
      issuedB prices.2 tagsB.1 tagsB.2

  refine ⟨pointA.1, pointB.1, ?_, ?_⟩
  · obtain ⟨path, V, hop, hcv, hzero, hone, hdif, hmap, hend, hpath, hsum⟩ :=
      read.2.2.2.2.2.2.1
    exact ⟨path, V, hop, hcv, hzero, hone, hdif, hmap, hend, pointA.2 path hpath (hsum la A'.first)⟩
  · intro y hy hproj pathB ρ' hρ' _ hmap'
    have sb := read.2.2.2.2.2.2.2 y hy hproj ρ' hρ' hmap'
    exact pointB.2 pathB sb.1 (sb.2 lb B'.first)

end SectionConjecture.LogBound.MarkedCentres
