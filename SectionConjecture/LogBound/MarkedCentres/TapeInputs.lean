import SectionConjecture.LogBound.MarkedCentres.OnTape

/-!
# A single reference cover above each outer observation

Trmean 190–268 and 316–323. Separate the reference rows and their
uniform bound from the Taylor comparisons on the two ordered lists.
Both lists use the same recovered outer observation.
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

variable [Fintype Λ₀] [Fintype J] [FiniteDimensional Kᵣ L]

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

variable (org : Origin f.π.A f.π.a)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut f.π.A) (hg : 0 < f.π.a)

local notation "zone" => SectionChart.region (Divisors.sections (Cut.divisors org cuts hg) w.c)

variable {X₁ I₀ : Type} [Fintype X₁] [Fintype I₀]
  {slot : X₁ → l.T.R} {δ : I₀ → l.T.R} (patch : PairPatch l.T Cᵣ.P.d slot δ)
  (rightData : patch.RightData)
  (hz : patch.atOrigin.toRingHom.comp patch.plus.toRingHom = Cᵣ.P.zeroPoint)
  {w₀ b₀ N₀ d₀ : ℕ} (h₀ : 1 ≤ b₀)
  {X I₁ J₁ : Type} [Fintype X] [DecidableEq X] {bank : Scored.Bank X}
  (leaf : Fin w₀ → I₁ → R.SheetLeaf paths frames levels b₀ N₀ d₀ bank.Leg)
  {b₁ j₁ : ℕ} {q₁ M₁ A₁ K₁ : ℝ} {c₁ : RowLaws.Parameters}
  (gates : ArcGates w P c₁ b₁ j₁ (R.sheetCount paths frames levels w₀) M₁ q₁ A₁)
  (price : ℝ) (axes : CommonAxes (gates.internal price) f.π.a K₁)
  (u₁ v₁ : Term (Atom I₁ J₁)) (perm : Fin w₀ → J₁ → Equiv.Perm bank.Leg)
  (present future : Fin w₀ → Set bank.Leg) (cost₁ cost₂ : Fin w₀ → ℝ)
  [NeZero N₀] [NeZero d₀]

variable (roof : Roof qbar Set.univ) (ren : X ≃ bank.Leg)
  (i₀ : ι₀) (hT : (targetCart f.π.toProjector).hom ⁻¹ᵁ (cuts i₀).locus ≤
    (principalEmb l.T Cᵣ.P.d).opensRange)
  (disc : ((Cᵣ.P.Cover Bᵣ.ring) →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
  {H₀ L₀ : ℝ} (hb : ∀ χ, overPeriod org cuts hg
    (periodProjection (targetCart f.π.toProjector) Cᵣ) L₀ χ → R.coverDisc H₀ L₀ disc χ)
  (hw : 0 < w₀) (rate : ℝ)

local notation "level₀" => units (P.two w) b₁ j₁
local notation "domain₀" => Region.domain zone L₀
local notation "target₀" => targetCart f.π.toProjector

local notation "fallback₀" q => (fun j => complexWindow (fun _ => 1) (perm j) ren
  (present j) (future j) (cost₁ j) (cost₂ j) q)

set_option maxHeartbeats 400000 in
/-- Data to verify for an issued H key. The only estimate here is the
uniform bound of `BlockModel.sheet_bound_cutoff`. It applies throughout
the continuation region, before the observed label and angles. -/
def TapeInputs : Prop :=
  ∀ᵐ x ∂axes.slots.outerLaw roof b₁, ∀ a₀ : P.Label,
    accepted (W := U₀) P.point.Z.points P.point.C.sample.s P.readings.shift a₀
      (x.1.1.comp (subq P.point.C.sample.s.L)) →
    let m := gates.internal price a₀
    let obs := axes.slots.recover b₁ (x, a₀, (0 : UnitAddTorus (Fin f.π.a)))
    ∃ (ζ : m.K) (hζ : IsPrimitiveRoot ζ d₀) (jσ jκ : m.L)
      (hσ : m.e jσ = 1) (hs : H₀ * (1 + L₀) < m.S jσ) (hk' : H₀ * (1 + L₀) < m.S jκ)
      (hκ : ∀ i c, (m.e jκ).val =
        Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels (leaf i c).moving.i))))
      (U₁ : Fin w₀ → I₁ → Type) (_fU : ∀ j c, Fintype (U₁ j c))
      (ψ : ∀ j c, U₁ j c ↪ m.L) (ψ' : Unit ↪ m.L) (hψ : ψ' () = jκ)
      (series : ∀ j c, Air (U₁ j c) qbar (leaf j c).moving.Port)
      (p₀ : Fin w₀ → I₁ → GrowthBudget m.K (m.e ∘ ψ'))
      (hseed : ∀ j c, Stored m.ι (p₀ j c) (leaf j c).seed)
      (hprice : ∀ j c i, (p₀ j c).h none ((palette m obs).1.1.comp m.ι) i ≤ m.S (ψ' i)),
    (∀ [Algebra k ℂ] (hi : (algebraMap k ℂ).comp f.π.incl = algebraMap f.π.F ℂ)
      (ev : Evaluation Cᵣ (zone).B domain₀) {x₀ : Space f.π.a} (hx : x₀ ∈ domain₀)
      (hE : ∀ u ∈ domain₀, ev.u u = chartValue l.T (pointAt hi target₀ org.lie u))
      {ρ ρ₀ : ℝ} (hρ : 1 < ρ) (hlt : ρ < ρ₀)
      (hr : ∀ z ∈ ball (0 : m.L → ℂ) ρ₀, ∀ j, H₀ * (1 + L₀) < m.S j →
        ‖scale m.e m.S j z‖ ^ (m.e j).val < exp (-H₀ * (1 + L₀))),
      let strike := (level₀).R * q₁
      let fallback : Fin w₀ → Stack.Window bank (level₀).lam (Branch.compile u₁)
        (SignalTerms.scores 1 (-strike) (Branch.compile v₁)) := fallback₀ strike
      let F₀ := R.sheetCover paths frames levels target₀ org cuts hg i₀ hi ev hx hT w.c
        (Set.Subset.refl _) hE disc h₀ leaf m obs hζ jσ jκ hb hρ hlt hr hσ hs hk' hκ
        ψ ψ' hψ series p₀ hseed hprice perm ren present future cost₁ cost₂ strike fallback
        ((zone).open_domain L₀) hw
      let cost := rate * (level₀).R / (level₀).lam
      ∀ z ∈ domain₀, ∀ y, F₀.π y = TraceRows.project (zone).B z →
        Bounds (F₀.W y) (exp cost) (exp cost) cost) ∧
    ∀ᵐ z ∂(tags P.Label).prod (Flags.PhaseTests.law f.π.a),
      accepted (W := U₀) P.point.Z.points P.point.C.sample.s P.readings.shift z.1
        (x.1.1.comp (subq P.point.C.sample.s.L)) →
      OnTape w C R paths frames levels org cuts hg patch rightData hz h₀ leaf gates price
        axes u₁ v₁ perm present future cost₁ cost₂ H₀ L₀ x a₀ z.1 z.2 jσ jκ ζ

end SectionConjecture.LogBound.MarkedCentres
