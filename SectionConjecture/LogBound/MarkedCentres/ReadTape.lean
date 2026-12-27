import SectionConjecture.LogBound.MarkedCentres.OnTape
import SectionConjecture.LogBound.TraceCharts.ReadBoth

/-!
# The division tape at the two actual Taylor arguments

Trperiod 982–1013 and trmean 190–268, 316–323. Use the same right
coordinates as in the pairing. The lead palette is read on the sum
of the axes and the common argument is read on the restricted palette.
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
  {X I₁ J₁ : Type} [Fintype X] {bank : Scored.Bank X}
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

local notation "zone" => SectionChart.region (Divisors.sections (Cut.divisors geom.q cuts hg) w.c)

variable (e₀ : ν.J ≃ Fin f.π.a) (p' : Nat.Primes) (c₂ N₂ : ℕ)
  (P₂ B₂ t₂ : ℝ)

set_option maxHeartbeats 400000 in
/-- The chart inequalities are imposed before selecting the label.
The shared slots and the two ordered observations are tested after
drawing the label, with its original embedding and group point. -/
def ReadsTape : Prop :=
  geom.ReadsBoth l.T ν patch rightData e₀ N₁ cuts hg w.c p' c₂ N₂ P₂ B₂ t₂ (r.round.k i) →
  ∀ {F V₁ D₂ A₂ J₂ : Type} [Field F] [Fintype D₂] [Fintype A₂] [Fintype J₂]
    {φ₀ : F →+* qbar} {v : Emb qbar} {b : ℕ} (U₂ : Rule φ₀ v p' b)
    {a₂ : ℕ} {H₂ L₂ : ℝ} (weight : V₁ → ℕ) (P₁ : Ground.Chart φ₀ V₁ D₂ a₂ H₂ L₂)
    (y₂ : D₂ → Small φ₀ v U₂.t b) {d : Axes J₂} (E₂ : IntermediateField ℚ qbar)
    (hE : ∀ x, φ₀ x ∈ E₂) (eA : A₂ → ℕ+) (eB : J₂ → ℕ+) (tA : A₂) (err : ν.J → A₂)
    (n₂ : ℕ) (slot : ν.J → V₁) (δ : ν.J → J₂) (hd : ∀ i, δ i ∈ d.free),
    0 ≤ L₂ → Fintype.card D₂ ≤ N₂ → L₂ + U₂.D ≤ P₂ →
  ∀ (S : A₂ ⊕ J₂ → ℝ), (∀ j, B₂ * (r.round.k i : ℝ) ^ t₂ ≤ S j) →
    ∀ {H₀ L₀ : ℝ}, (zone).ContainsBoth K₁ L₀ →
    ∀ (o₁ : axes.slots.Outer b₁) (a₀ a' : P.Label) (t' : UnitAddTorus (Fin f.π.a)),
      accepted (W := U₀) P.point.Z.points P.point.C.sample.s P.readings.shift a'
        (o₁.1.1.comp (subq P.point.C.sample.s.L)) →
    let χ := (C a').ext.toQ
    let v₀ := (C a').g.q (r.level i)
    let m := gates.internal price a₀
    let m' := gates.internal price a'
    let := coordinates (k := k) patch.plus.toRingHom N₁ rightData.args
    ∀ (jσ jκ : m.L) (ζ : m.K)
      (ψ : J₂ ↪ m'.L), m'.e ∘ ψ = eB → (∀ j, ψ (δ (e₀.symm j)) = axes.axis a' j) →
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
    ∀ (θ : A₂ ⊕ J₂ → Circle) (E₁ : IntermediateField ℚ qbar),
    let uA := (Axes.arc U₂ weight c₂ P₁ y₂ E₂ eA eB tA err n₂ slot δ hE hd).transport
      twist.toRingEquiv.toRingHom
    let uB := Axes.common E₁ eB δ hd
    let yA := tint (Sum.elim eA eB) S θ
    let ob' := palette m' (axes.slots.recover b₁ (o₁, a', t'))
    let yB := fun j => tint m'.e m'.S ob'.2 (ψ j)
    let a := fun j => (Pullback.fibre patch.plus.toRingHom patch.atOrigin hz).symm (rA.base j)
    let lead := fun j => Pullback.origin patch.plus.toRingHom patch.atOrigin χ (a j)
    let common := fun j => twist.toRingEquiv.toRingHom.comp (qb (pair.symm (rB.base j)))
    ∀ (oa : Fin count₀ ≃ Fin rA.marks × Fin w₀) (ob : Fin count₀ ≃ Fin rB.marks × Fin w₀)
      (la : ∀ j, Receiver.Lift k (lead j) (some : ν.J ⊕ ν.J → Option (ν.J ⊕ ν.J)))
      (lb : ∀ j, Receiver.Lift k (common j) (freeze (X := ν.J) (I := ν.J))),
    R.AtObservation (H₀ := H₀) (L₀ := L₀) (ζ := ζ) (η := some) (k₁ := k)
      paths frames levels h₀ leaf m (gates.lead price a') jσ jκ o₁ a' t' u₁ v₁ perm
      present future cost₁ cost₂ π uA oa (orderedSheet Cᵣ.P.zeroPoint χ rA)
      (fun j => lead (rA.lift j)) (fun j => la (rA.lift j)) yA →
    R.AtObservation (H₀ := H₀) (L₀ := L₀) (ζ := ζ) (η := freeze) (k₁ := k)
      paths frames levels h₀ leaf m (gates.internal price a') jσ jκ o₁ a' t' u₁ v₁ perm
      present future cost₁ cost₂ π uB ob (orderedSheet b₂ χ rB)
      (fun j => common (rB.lift j)) (fun j => lb (rB.lift j)) yB →
    OnTape w C R paths frames levels geom.q cuts hg patch rightData hz h₀ leaf gates
      price axes u₁ v₁ perm present future cost₁ cost₂ H₀ L₀ o₁ a₀ a' t' jσ jκ ζ

set_option maxHeartbeats 400000 in
/-- Use acceptance to obtain an extension, then apply both Taylor
comparisons in its algebra structure on the complex numbers. -/
theorem on_tape_of_readings :
    ReadsTape w C R paths frames levels geom cuts hg ν patch rightData hz h₀ leaf gates
      price axes u₁ v₁ perm present future cost₁ cost₂ e₀ p' c₂ N₂ P₂ B₂ t₂ := by
  intro reads F V₁ D₂ A₂ J₂ _ _ _ _ φ₀ v b U₂ a₂ H₂ L₂ weight P₁ y₂ d E₂ hE
    eA eB tA err n₂ slot δ hd hL hN hD S hS H₀ L₀ both o₁ a₀ a' t' accepted
    χ v₀ m m' alg jσ jκ ζ ψ hψ hδ ΓA ΓB _ _ _ _ b₂ rA rB twist pair qb χ₀ hl hr hb
    θ E₁ uA uB yA ob' yB a lead common oa ob la lb rowsA rowsB
  let τ := o₁.1.1
  refine accepted.elim fun φ hφ => ?_
  have he := hφ.1
  let : Algebra k ℂ := (τ.comp χ).toAlgebra
  have hi : (algebraMap k ℂ).comp f.π.incl = algebraMap f.π.F ℂ :=
    (C a').arch_incl τ φ he
  have chosen :=
    reads U₂ weight P₁ y₂ E₂ hE eA eB tA err n₂ slot δ hd hL hN hD S hS
  refine chosen.elim fun ρA h => ?_
  have hρA := h.1
  have ha := h.2
  have res := ha hi both axes o₁ t' a' ψ hψ hδ χ rfl twist θ E₁
  exact ⟨A₂ ⊕ J₂, J₂, inferInstance, inferInstance,
    E₂.map twist.toRingEquiv.toRingHom.toRatAlgHom, E₁, d.right A₂, d, uA, uB,
    ΓA, ΓB, inferInstance, inferInstance, inferInstance, inferInstance, b₂, rA, rB,
    twist, pair, qb, hl, hr, hb, oa, ob, yA, yB, la, lb, rowsA, rowsB, res.1, res.2.1,
    ρA, hρA, fun _ => res.2.2⟩

end SectionConjecture.LogBound.MarkedCentres
