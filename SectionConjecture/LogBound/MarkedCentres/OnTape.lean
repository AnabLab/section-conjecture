import SectionConjecture.LogBound.MarkedCentres.OuterGraphs
import SectionConjecture.LogBound.MarkedCentres.OrderedStart
import SectionConjecture.LogBound.TraceCharts.AssignedPair
import SectionConjecture.LogBound.SignedSamples.CoverEntry

/-!
# The physical H lists on the original outer law

Trmean 190–268 and 316–323. Use the change of graph on the whole continuation
region, for each extension of the restricted embedding and all accepted labels.
The raw strike is the scale times the catalogue strike.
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

local notation "count₀" => R.sheetCount paths frames levels w₀
local notation "ringC" => Receiver.Pullback.Cover patch.plus.toRingHom N₁
local notation "π" => fromCover patch.plus.toRingHom N₁
local notation "inc" => algebraMap patch.A ringC

set_option maxHeartbeats 400000 in
/-- The input at a single recovered observation. The point of the
division tape and both lists are fixed before the two Taylor comparisons.
The internal equality applies to every start on the indicated chart. -/
def OnTape (H₀ L₀ : ℝ) (x : axes.slots.Outer b₁) (a₀ a' : P.Label)
    (t' : UnitAddTorus (Fin f.π.a))
    (jσ jκ : (gates.internal price a₀).L) (ζ : (gates.internal price a₀).K) : Prop :=
  let τ := x.1.1
  let χ := (C a').ext.toQ
  let v₀ := (C a').g.q (r.level i)
  let m := gates.internal price a₀
  let := coordinates (k := k) patch.plus.toRingHom N₁ rightData.args
  ∃ (ZA ZB : Type) (_fa : Fintype ZA) (_fb : Fintype ZB)
    (EA EB : IntermediateField ℚ qbar) (dA : Axes ZA) (dB : Axes ZB)
    (uA : Axes.Inputs dA EA (X₁ ⊕ I₀)) (uB : Axes.Inputs dB EB I₀)
    (ΓA ΓB : Type) (_ga : Fintype ΓA) (_na : Nonempty ΓA) (_gb : Fintype ΓB) (_nb : Nonempty ΓB)
    (b₂ : R₁ →+* k)
    (rA : MarkingOrder ΓA (fun x : Sol Cᵣ.P.zeroPoint N₁ => Sol x.toRingHom Towers))
    (rB : MarkingOrder ΓB (fun x : Sol b₂ N₁ => Sol x.toRingHom Towers))
    (twist : qbar ≃ₐ[ℚ] qbar) (pair : Sol Cᵣ.P.zeroPoint N₁ ≃ Sol b₂ N₁)
    (qb : Sol Cᵣ.P.zeroPoint N₁ → ringC →+* qbar),
    let χ₀ := twist.symm.toRingEquiv.toRingHom.comp χ
    (∀ z, (qb z).comp ((inc).comp patch.left.toRingHom) = χ₀.comp v₀.toRingHom) ∧
    (∀ z, (qb z).comp ((inc).comp patch.right.toRingHom) = χ₀.comp l.T.origin.toRingHom) ∧
    (∀ z, (qb z).comp π = χ₀.comp (pair z).toRingHom) ∧
    let a := fun j => (Pullback.fibre patch.plus.toRingHom patch.atOrigin hz).symm (rA.base j)
    let lead := fun j => Pullback.origin patch.plus.toRingHom patch.atOrigin χ (a j)
    let common := fun j => twist.toRingEquiv.toRingHom.comp (qb (pair.symm (rB.base j)))
    ∃ (oa : Fin count₀ ≃ Fin rA.marks × Fin w₀) (ob : Fin count₀ ≃ Fin rB.marks × Fin w₀)
      (yA : ZA → ℂ) (yB : ZB → ℂ)
      (la : ∀ j, Receiver.Lift k (lead j) (some : X₁ ⊕ I₀ → Option (X₁ ⊕ I₀)))
      (lb : ∀ j, Receiver.Lift k (common j) (freeze (X := X₁) (I := I₀))),
    R.AtObservation (H₀ := H₀) (L₀ := L₀) (ζ := ζ) (η := some) (k₁ := k)
      paths frames levels h₀ leaf m (gates.lead price a') jσ jκ x a' t' u₁ v₁ perm
      present future cost₁ cost₂ π uA oa (orderedSheet Cᵣ.P.zeroPoint χ rA)
      (fun j => lead (rA.lift j)) (fun j => la (rA.lift j)) yA ∧
    R.AtObservation (H₀ := H₀) (L₀ := L₀) (ζ := ζ) (η := freeze) (k₁ := k)
      paths frames levels h₀ leaf m (gates.internal price a') jσ jκ x a' t' u₁ v₁ perm
      present future cost₁ cost₂ π uB ob (orderedSheet b₂ χ rB)
      (fun j => common (rB.lift j)) (fun j => lb (rB.lift j)) yB ∧
    (∀ j, (uA.val j).support.Finite) ∧ (∀ j, (uB.val j).support.Finite) ∧
    ∃ ρA > 1,
    letI : Algebra k ℂ := (τ.comp χ).toAlgebra
    ∀ hi : (algebraMap k ℂ).comp f.π.incl = algebraMap f.π.F ℂ,
    (∃ path : ℂ → Space f.π.a, path 0 = 0 ∧ DifferentiableOn ℂ path (ball 0 ρA) ∧
       Set.MapsTo path (ball 0 ρA) ((zone).domain L₀) ∧ path 1 ∈ (zone).C ∧
       ∀ z : Sol patch.atOrigin.toRingHom ringC,
         let q := Pullback.origin patch.plus.toRingHom patch.atOrigin χ z
         ∀ L : Receiver.Lift k q (some : X₁ ⊕ I₀ → Option (X₁ ⊕ I₀)), ∀ᶠ s : ℂ in 𝓝 0,
           (((readPoint L uA τ (s • yA)).comp π).comp (algebraMap R₁ N₁)).comp
             (algebraMap l.T.R R₁) =
             chartValue l.T (pointAt hi (targetCart f.π.toProjector) org.lie (path s))) ∧
     ∀ (q : ringC →+* qbar) (y : patch.A →ₐ[k] ℂ),
       ((τ).comp q).comp inc = y.toRingHom → y.comp patch.right = l.T.atZero ℂ →
     ∀ t, l.T.point (y.comp patch.left) = pointAt hi (targetCart f.π.toProjector) org.lie t →
       let pathB := fun z => t + org.κ (axes.ray x t' a' z)
       ∀ ρ' > 1, Set.MapsTo pathB (ball 0 ρ') ((zone).domain L₀) →
       ∀ L : Receiver.Lift k q (freeze (X := X₁) (I := I₀)), ∀ᶠ s : ℂ in 𝓝 0,
         (((readPoint L uB τ (s • yB)).comp π).comp (algebraMap R₁ N₁)).comp
           (algebraMap l.T.R R₁) =
             chartValue l.T (pointAt hi (targetCart f.π.toProjector) org.lie (pathB s))

end SectionConjecture.LogBound.MarkedCentres
