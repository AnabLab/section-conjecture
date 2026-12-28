import SectionConjecture.LogBound.MarkedCentres.TaylorInputs
import SectionConjecture.LogBound.TraceCharts.PhysicalRow

/-!
# The two ordered paths of the observed H label

Trperiod 982–1013 and trmean 190–268, 316–323. At the original
observation take the two marked rows with their own slot injections
and their own enumerations. Both paths use the observed embedding.
The internal chart can be compiled separately and identified with
the row on which the common axes were fixed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCentres

open SAV Filter Topology Metric
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {n : ℕ}
  {H : D.ListOnOpen z α K n}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws Marking AGp.Mark
attribute [local instance] Packet.ground Packet.tower Packet.positive

variable [Algebra f.π.F ℂ] {P : Packet r E D B W t i q} {a : P.Label} (C : Centre P a H)

open AffinePackets.Graph.Extensions CategoryTheory AlgebraicGeometry Limits
open TraceCharts Trace TraceRows PeriodBoxes
open TorusCharts (MarkingOrder)
open OAI.Analysis.Harmonic VolumeComparison Puiseux Arith
open MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open PriceRows RowLaws SignedSamples InternalSheets
open MovingGates Radial Ground LocalSplitting Specialize Receiver Receiver.Pullback
open scoped OAI.Analysis.Harmonic Classical

attribute [local instance] PairPatch.ring PairPatch.alg
attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {geom : TraceCharts.Perturbation f.π.toProjector}
  {ι₀ : Type} [Fintype ι₀] {cuts : ι₀ → Cut f.π.A} {hg : 0 < f.π.a}
  {c₀ : PeriodBoxes.Coordinates f.π.A (2 * f.π.a)}
  {ν : InverseChart.Parameters l.T.origin u} {den : l.T.R}
  {patch : PairPatch l.T den (u ∘ ν.index) ν.coord}
  {rightData : patch.RightData} {e₀ : ν.J ≃ Fin f.π.a}
  {N₁ : Type} [CommRing N₁] [Algebra (Localization.Away den) N₁]
  {T₁ : Type} [CommRing T₁] [Algebra N₁ T₁]
  {p' : Nat.Primes} {c₂ N₂ : ℕ} {P₂ B₂ t₂ : ℝ}
  {hk : 2 ≤ (r.round.k i : ℝ)} {b₁ j₁ h : ℕ} {q₁ K₁ L₀ : ℝ}
  {params : RowLaws.Parameters}

local notation "R₁" => Localization.Away den
local notation "ringC" => Receiver.Pullback.Cover patch.plus.toRingHom N₁
local notation "π" => fromCover patch.plus.toRingHom N₁
local notation "inc" => algebraMap patch.A ringC
local notation "zone" => SectionChart.region (Divisors.sections (Cut.divisors geom.q cuts hg) c₀)
local notation "domain₀" => Region.domain zone L₀
local notation "rows₀" => MarkedRows hk b₁ j₁ h q₁ (params.ordinary + params.privateDim)

set_option maxHeartbeats 400000 in
/-- The arguments at each prescribed marking for the two applications of
`BlockModel.physical_row`. With `arc a` and `internal` the marked compiled
blocks, each tint vector is the actual row point restricted along its wire.
The analytic comparison uses the base lift under that very mark. -/
theorem Centre.taylor_order
    (reads : geom.ReadsBoth l.T ν patch rightData e₀ N₁ cuts hg c₀ p' c₂ N₂ P₂ B₂ t₂ (r.round.k i))
    (hopen : IsOpenImmersion (pairMap l.T patch.left patch.right))
    {F V₁ D₂ A₂ J₂ : Type} [Field F] [Fintype D₂] [Fintype A₂] [Fintype J₂]
    {φ₀ : F →+* qbar} {v : Emb qbar} {b₃ : ℕ} (U₂ : Rule φ₀ v p' b₃)
    {a₂ : ℕ} {H₂ L₂ : ℝ} (weight : V₁ → ℕ) (P₁ : Ground.Chart φ₀ V₁ D₂ a₂ H₂ L₂)
    (y₂ : D₂ → Small φ₀ v U₂.t b₃) {d : Axes J₂} (E₂ : IntermediateField ℚ qbar)
    (hE : ∀ x, φ₀ x ∈ E₂) (eA : A₂ → ℕ+) (eB : J₂ → ℕ+) (tA : A₂) (err : ν.J → A₂)
    (n₂ : ℕ) (slot : ν.J → V₁) (δ : ν.J → J₂) (hd : ∀ i, δ i ∈ d.free)
    (hL : 0 ≤ L₂) (hN : Fintype.card D₂ ≤ N₂) (hD : L₂ + U₂.D ≤ P₂)
    (both : (zone).ContainsBoth K₁ L₀)
    (arc : P.Label → rows₀) (internal : rows₀) {mB : P.Label → rows₀}
    (axes : CommonAxes (c := params) mB f.π.a K₁) (hrow : mB a = internal)
    (o₁ : axes.slots.Outer b₁) (t' : UnitAddTorus (Fin f.π.a))
    (φ : P.point.C.sample.s.L →ₐ[f.π.F] ℂ)
    (he : φ.toRingHom = o₁.1.1.comp (subq P.point.C.sample.s.L))
    (ψA : A₂ ⊕ J₂ ↪ (arc a).L) (ψB : J₂ ↪ internal.L)
    (hψA : (arc a).e ∘ ψA = Sum.elim eA eB) (hψB : internal.e ∘ ψB = eB)
    (hδ : ∀ j, internal.slot (ψB (δ (e₀.symm j))) =
      finSumFinEquiv (.inl (axes.slots.order (.inr j))))
    (hS : ∀ j, B₂ * (r.round.k i : ℝ) ^ t₂ ≤ (arc a).S (ψA j))
    {ΓA ΓB : Type} [Fintype ΓA] [Nonempty ΓA] [Fintype ΓB] [Nonempty ΓB]
    {bA bB : R₁ →+* k} (hz : patch.atOrigin.toRingHom.comp patch.plus.toRingHom = bA)
    (rA : MarkingOrder ΓA (fun j : Sol bA N₁ => Sol j.toRingHom T₁))
    (rB : MarkingOrder ΓB (fun j : Sol bB N₁ => Sol j.toRingHom T₁))
    {IA IB : Type} (labelsA : IA ≃ Fin rA.marks) (labelsB : IB ≃ Fin rB.marks)
    (twist : qbar ≃ₐ[ℚ] qbar) (pair : Sol bA N₁ ≃ Sol bB N₁)
    (qb : Sol bA N₁ → ringC →+* qbar)
    (hl : ∀ j, (qb j).comp ((inc).comp patch.left.toRingHom) =
      (twist.symm.toRingEquiv.toRingHom.comp C.ext.toQ).comp (C.g.q (r.level i)).toRingHom)
    (hr : ∀ j, (qb j).comp ((inc).comp patch.right.toRingHom) =
      (twist.symm.toRingEquiv.toRingHom.comp C.ext.toQ).comp l.T.origin.toRingHom)
    (hb : ∀ j, (qb j).comp π =
      (twist.symm.toRingEquiv.toRingHom.comp C.ext.toQ).comp (pair j).toRingHom)
    (E₁ : IntermediateField ℚ qbar) :
    let := coordinates (k := k) patch.plus.toRingHom N₁ rightData.args
    let χ := C.ext.toQ
    let τ := o₁.1.1
    let _alg : Algebra k ℂ := (τ.comp χ).toAlgebra
    let hi : (algebraMap k ℂ).comp f.π.incl = algebraMap f.π.F ℂ := C.arch_incl τ φ he
    let obs := axes.slots.recover b₁ (o₁, a, t')
    let uA := (Axes.arc U₂ weight c₂ P₁ y₂ E₂ eA eB tA err n₂ slot δ hE hd).transport
      twist.toRingEquiv.toRingHom
    let uB := Axes.common E₁ eB δ hd
    let yA := tint (arc a).e (arc a).S (palette (arc a) obs).2 ∘ ψA
    let yB := tint internal.e internal.S (palette internal obs).2 ∘ ψB
    let origin := fun j => (Pullback.fibre patch.plus.toRingHom patch.atOrigin hz).symm (rA.base j)
    let lead := fun j => Pullback.origin patch.plus.toRingHom patch.atOrigin χ (origin j)
    let common := fun j => twist.toRingEquiv.toRingHom.comp (qb (pair.symm (rB.base j)))
    (∀ j, (uA.val j).support.Finite) ∧ (∀ j, (uB.val j).support.Finite) ∧
    (∀ j, (lead j).comp π = χ.comp (rA.base j).toRingHom) ∧
    (∀ j j', (lead j).comp inc = (lead j').comp inc) ∧
    (∀ j, (common j).comp π = χ.comp (rB.base j).toRingHom) ∧
    (∀ j j', (common j).comp inc = (common j').comp inc) ∧
    (∃ (path : ℂ → Space f.π.a) (V : Set ℂ), IsOpen V ∧ Convex ℝ V ∧
      0 ∈ V ∧ 1 ∈ V ∧ DifferentiableOn ℂ path V ∧ Set.MapsTo path V domain₀ ∧
      path 1 ∈ (zone).C ∧ (∀ᶠ s : ℂ in 𝓝 0, path s ∈ domain₀) ∧
      ∀ (la : ∀ j, Receiver.Lift k (lead j) (some : ν.J ⊕ ν.J → Option (ν.J ⊕ ν.J)))
        (iA : IA), ∀ᶠ s : ℂ in 𝓝 0,
        (((readPoint (la (rA.lift (labelsA iA))) uA τ (s • yA)).comp π).comp
          (algebraMap R₁ N₁)).comp (algebraMap l.T.R R₁) =
          chartValue l.T (pointAt hi (targetCart f.π.toProjector) geom.q.lie (path s))) ∧
    ∀ y ∈ (zone).D, TraceRows.project (zone).B y =
      c₀.values P.point.Z.points P.point.C.sample.s P.readings.shift φ a →
      let path := fun s => y + geom.q.κ (axes.ray o₁ t' a s)
      ∀ ρB > 1, Set.MapsTo path (ball 0 ρB) domain₀ →
        (∀ᶠ s : ℂ in 𝓝 0, path s ∈ domain₀) ∧
        ∀ (lb : ∀ j, Receiver.Lift k (common j) (freeze (X := ν.J) (I := ν.J)))
          (iB : IB), ∀ᶠ s : ℂ in 𝓝 0,
          (((readPoint (lb (rB.lift (labelsB iB))) uB τ (s • yB)).comp π).comp
            (algebraMap R₁ N₁)).comp (algebraMap l.T.R R₁) =
            chartValue l.T (pointAt hi (targetCart f.π.toProjector) geom.q.lie (path s)) := by
  subst internal
  have haxis (j : Fin f.π.a) : ψB (δ (e₀.symm j)) = axes.axis a j :=
    (mB a).slot.injective ((hδ j).trans (axes.position a j).symm)
  intro alg χ τ alg' hi obs uA uB yA yB origin lead common
  obtain ⟨hfA, hfB, hBA, hPA, hBB, hPB, readA, readB⟩ :=
    C.taylor_inputs reads hopen U₂ weight P₁ y₂ E₂ hE eA eB tA err n₂ slot δ hd hL hN hD
      both arc axes o₁ t' φ he ψA ψB hψA hψB haxis hS hz rA.base rB.base
      twist pair qb hl hr hb E₁
  obtain ⟨ρA, hρA, path, -, hdif, hmap, hend, hpath, hsum⟩ := readA
  refine ⟨hfA, hfB, hBA, hPA, hBB, hPB, ⟨path, ball 0 ρA, isOpen_ball, convex_ball _ _,
    mem_ball_self (zero_lt_one.trans hρA), by simpa using hρA, hdif, hmap, hend,
    hpath, ?_⟩, ?_⟩
  · intro la iA
    exact hsum (rA.lift (labelsA iA)) (la (rA.lift (labelsA iA)))
  · intro y hy hproj pathB ρB hρB hmapB
    obtain ⟨hpathB, hsumB⟩ := readB y hy hproj ρB hρB hmapB
    exact ⟨hpathB, fun lb iB => hsumB (rB.lift (labelsB iB)) (lb (rB.lift (labelsB iB)))⟩

end SectionConjecture.LogBound.MarkedCentres
