import SectionConjecture.LogBound.MarkedCentres.GridTape
import SectionConjecture.LogBound.MarkedSelection.AcceptedCompact

/-!
# One compact and one cutoff for the H readings

Trperiod 982–1013 and trmean 190–268. The localization and the right
coordinates are the ones used for interpolation. At an accepted label
the internal sheet is evaluated after the same conjugation as the tape.
The scale cutoff precedes the levels, packet, labels and observations.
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

open LocalSplitting Receiver Receiver.Pullback InverseChart Vertical.Family
attribute [local instance] PairPatch.ring PairPatch.alg
attribute [local instance] PairPatch.RightData.ring PairPatch.RightData.alg

variable [DecidableEq J] [Finite J] [Nonempty J] [Finite Λ₀]
  [Finite σ] [Algebra.IsAlgebraic ℚ k]
  (geom : TraceCharts.Perturbation f.π.toProjector)
  (ν : InverseChart.Parameters l.T.origin u)
  (patch : PairPatch l.T Cᵣ.P.d (u ∘ ν.index) ν.coord)
  (rightData : patch.RightData)

local notation "ringC" => Cover patch.plus.toRingHom N₁
local notation "inc" => algebraMap patch.A ringC

omit [DecidableEq J] [Finite J] [Nonempty J] [Finite σ] [Algebra.IsAlgebraic ℚ k] in
omit [CharZero k] [IsAlgClosed k] [Algebra f.π.F ℂ] in
/-- The translation used for the mixed chart evaluates at the prescribed
origin of the translated cover. -/
theorem grid_origin :
    patch.atOrigin.toRingHom.comp patch.plus.toRingHom = Cᵣ.P.zeroPoint := by
  apply IsLocalization.ringHom_ext (Submonoid.powers Cᵣ.P.d)
  ext j
  exact (patch.zero j).trans (Fractions.lift_apply Cᵣ.P.d l.T.origin
    (isUnit_iff_ne_zero.mpr Cᵣ.P.regular) j).symm

variable (hu : Algebra.adjoin k (Set.range u) = ⊤)
  (e₀ : ν.J ≃ Fin f.π.a)
  (v₀ : geom.W.R →ₐ[k] patch.A)
  (hpoint : (target f.π.toProjector).map v₀ (chartPoint geom.W) =
    (target f.π.toProjector).map patch.right (chartPoint l.T))
  (he : ∀ j, rightData.args (.inr j) = v₀ (geom.params (e₀ j)))
  (hopen : IsOpenImmersion (pairMap l.T patch.left patch.right))
  (hz : patch.atOrigin.toRingHom.comp patch.plus.toRingHom = Cᵣ.P.zeroPoint)

include hu hpoint he hopen in
set_option maxHeartbeats 400000 in
/-- Choose the compact and cut before the scale. The two restrictions of
the reference pairing suffice for every accepted label and every base
index in its own marked order. The later constants may be any admissible
bounds on the dimension, height and depths of the actual interpolation. -/
theorem grid_readings (b₀ : ℕ) (p' : Nat.Primes) (hp : p'.val ≠ 2) :
    letI : Algebra f.π.F patch.A := ((algebraMap k patch.A).comp f.π.incl).toAlgebra
    ∃ (cut : Cut f.π.A) (D₂₀ : Set (Sol (algebraMap f.π.F ℂ) patch.A)) (c₃ : ℕ)
      (U₁ : Set ((model f.π.A).pt (base f.π.F ℂ))), IsCompact D₂₀ ∧ U₁ ∈ 𝓝 0 ∧
    (∀ W₀ ⊆ U₁,
      ∀ {C₁ : ℕ} {r : Stages f C₁} {E : IntermediateField f.π.F ℂ_[p]}
        {s : l.Multiple} {D : s.Ring c} {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
        {t i q : ℕ} {P : Packet r E D B W t i q} {a' : P.Label}
        {ρ : Type} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
        {α : Rate T.forms} {F : IntermediateField ℚ k} {n : ℕ} {H : D.ListOnOpen z α F n}
        (C : Centre P a' H) (twist : qbar ≃ₐ[ℚ] qbar) (τ : qbar →+* ℂ),
        PeriodBoxes.accepted (W := W₀) P.point.Z.points P.point.C.sample.s P.readings.shift a'
          (τ.comp (subq P.point.C.sample.s.L)) →
        ∀ {ΓB : Type} {b₂ : Localization.Away Cᵣ.P.d →+* k}
          (baseB : ΓB ≃ Sol b₂ N₁) (pair : Sol Cᵣ.P.zeroPoint N₁ ≃ Sol b₂ N₁)
          (qb : Sol Cᵣ.P.zeroPoint N₁ → ringC →+* qbar),
          let χ₀ := twist.symm.toRingEquiv.toRingHom.comp C.ext.toQ
          (∀ z, (qb z).comp ((inc).comp patch.left.toRingHom) =
            χ₀.comp (C.g.q (r.level i)).toRingHom) →
          (∀ z, (qb z).comp ((inc).comp patch.right.toRingHom) =
            χ₀.comp l.T.origin.toRingHom) →
          let common := fun j => twist.toRingEquiv.toRingHom.comp (qb (pair.symm (baseB j)))
          ∀ j, ∃ z ∈ D₂₀, (τ.comp (common j)).comp inc = z.toRingHom) ∧
    ∀ {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut f.π.A) (i₀ : ι₀),
      (cuts i₀).locus ≤ cut.locus →
      ∀ (hg : 0 < f.π.a) (c₀ : PeriodBoxes.Coordinates f.π.A (2 * f.π.a))
        (c₂ : ℕ), c₃ ≤ c₂ →
      ∀ (N₂ : ℕ) (P₂ B₂ t₂ : ℝ), 0 ≤ P₂ → 0 < B₂ → 0 < t₂ →
      ∀ᶠ κ : ℝ in atTop,
        geom.ReadsBoth l.T ν patch rightData e₀ N₁ cuts hg c₀ p' c₂ N₂ P₂ B₂ t₂ κ ∧
        R.LetterEstimates paths frames patch.plus.toRingHom rightData.args patch.atOrigin hz
          D₂₀ p' b₀ c₂ N₂ P₂ B₂ t₂ κ := by
  have := Cᵣ.P.etale Bᵣ.ring
  have regions := geom.reads_both (P₀ := f.π.toProjector) (u := u) (den := Cᵣ.P.d)
    l.T ν hu patch v₀ hpoint rightData e₀ he N₁
  have compact := compact_accepted (l := l) (f := f) patch.left patch.right
    patch.plus.toRingHom N₁ patch.atOrigin patch.pointL patch.pointR hopen
  let : Algebra f.π.F patch.A := ((algebraMap k patch.A).comp f.π.incl).toAlgebra
  have estimates := R.frame_estimates paths frames patch.plus.toRingHom rightData.args
    rightData.etale patch.atOrigin hz (freeze (X := ν.J) (I := ν.J)) b₀ hp compact.choose_spec.1
  have est := estimates.choose_spec.choose_spec.choose_spec
  refine ⟨regions.choose, compact.choose, estimates.choose_spec.choose_spec.choose,
    compact.choose_spec.2.choose, compact.choose_spec.1, compact.choose_spec.2.choose_spec.1,
    ?_, ?_⟩
  · intro W₀ hW C₁ r E s D B W t i q P a' ρ z T α F n H C twist τ acc ΓB b₂ baseB pair
      qb χ₀ hl hr common j
    exact compact.choose_spec.2.choose_spec.2 W₀ hW C twist τ acc qb hl hr (pair.symm (baseB j))
  · intro ι₀ _ cuts i₀ hi hg c₀ c₂ hc N₂ P₂ B₂ t₂ hP hB ht
    exact (regions.choose_spec cuts i₀ hi hg c₀ p' c₂ N₂ P₂ B₂ t₂ hB ht).and
      (R.letter_estimates paths frames patch.plus.toRingHom rightData.args patch.atOrigin hz
        N₂ rightData.etale est.2.2 hc est.1 est.2.1 hP hB ht)

end SectionConjecture.LogBound.MarkedCentres
