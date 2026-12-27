import SectionConjecture.LogBound.TraceCharts.RebaseRoute
import SectionConjecture.LogBound.TraceCharts.RebaseCover
import SectionConjecture.LogBound.MarkedCentres.ChangeConstants

/-!
# Two labels on the same ordered walk

The common ground field only has to contain the finite test at the
origin. The frame levels and the reference label can be chosen later.
Every lift retains its original position before numbering the frames.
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
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

variable {P : Packet r E D B W t i q} (C : ∀ a : P.Label, Centre P a H)
  {K₀ : IntermediateField ℚ k} (hK : TorusCharts.Contains E K₀)

open TraceCharts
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

variable [Fintype Λ₀] [Fintype J] {Z : Type} [Fintype Z] [Nonempty Z]

local notation "fibre" => (fun u : Sol Cᵣ.P.zeroPoint N₁ => Sol (Sol.toRingHom u) Towers)

include hK in
set_option maxHeartbeats 400000 in
/-- For any two labels the same walk uses the same formal markings
after a permutation over each lift. No archimedean restriction is needed. -/
theorem label_walk (a₁ a₀ : P.Label) (o₁ : MarkingOrder Z fibre)
    {t₀ : Finset k} (ht : ∀ g : k ≃+* k, (∀ x ∈ t₀, g x = x) →
      ∀ u : Sol Cᵣ.P.zeroPoint N₁, g.toRingHom.comp (u.toRingHom.comp R.coverBase) =
        u.toRingHom.comp R.coverBase) (hk : ∀ x ∈ t₀, x ∈ K₀) :
    ∃ d : Equiv.Perm (Fin o₁.marks), (∀ w, o₁.lift (d w) = o₁.lift w) ∧
      ∀ w, R.SameReadings paths frames levels
        (orderedSheet Cᵣ.P.zeroPoint (C a₁).ext.toQ o₁ w)
        (orderedSheet Cᵣ.P.zeroPoint (C a₀).ext.toQ o₁ (d w)) :=
  (change_constants C hK a₁ a₀).elim fun g hg =>
    (R.ordered_walk paths frames levels o₁ g (Equiv.refl (Sol Cᵣ.P.zeroPoint N₁))
      (ht g (fun x hx => hg.1 x (hk x hx)))).elim fun d hd =>
        ⟨d, fun w => o₁.base.injective (hd.1 w),
          hd.2 (C a₁).ext.toQ (C a₀).ext.toQ hg.2⟩

end SectionConjecture.LogBound.MarkedCentres
