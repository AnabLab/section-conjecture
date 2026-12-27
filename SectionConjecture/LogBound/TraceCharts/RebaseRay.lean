import SectionConjecture.LogBound.TraceCharts.RebaseFormal
import SectionConjecture.LogBound.TraceCharts.RoomPrice

/-!
# The original series and prices on the transported graph

The comparisons of the chart readings and of the individual rooms
give the formal gates used to construct the two arrays. At the new
point one may shrink the discs, keeping the route price unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)
open PriceRows RowLaws FullRows SignedSamples
open Schanuel.ThermalPrice Groups FourierGates Arith

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

local notation "N₁" => C.P.Cover B.ring

variable [DecidableEq J]

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

variable {b₀ N₀ d₀ : ℕ} {Port : Type} {κ : ℝ} {hk : 2 ≤ κ} {b₁ j₁ n₁ : ℕ} {q₁ : ℝ}

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver

local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd

namespace SheetLeaf

variable {R paths frames levels} (x : R.SheetLeaf paths frames levels b₀ N₀ d₀ Port)
  (u : (⨂[C.P.Cover B.ring] t : Λ₀ × J,
    R.sheet (frames t.1) (levels t.1) t.2) →+* qbar)
  (h₀ : 1 ≤ b₀)

local notation "blk" => x.moving.i
local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (BlockFrames.level (frames blk) b₀)
local notation "M₀" => R.marked (frames blk) h₀ x.moving.hi (RingHom.comp (xb u) R.coverBase)

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

variable {τ : qbar →+* ℂ} {pσ pκ : ℝ}

set_option maxHeartbeats 400000 in
/-- Change the reading used in the analytic graph, leaving the
lift, gate series and price used on the original row unchanged. -/
theorem rebase_ray (rooms : RoomRadii)
    (j : N₁ ≃+* N₁) (e : Towers ≃+* Towers)
    (hj : j.toRingHom.comp R.coverBase = R.coverBase)
    (hb : (xb u).comp j.toRingHom = xb (u.comp e.toRingHom))
    (hv : R.SameReadings paths frames levels u (u.comp e.toRingHom))
    (hp : p₁.comp π = xb u) (chart : x.RayPrice u h₀ τ pσ pκ) :
    p₁.comp (π.comp j.toRingHom) = xb (u.comp e.toRingHom) ∧
      ∃ chart' : x.RayPrice (u.comp e.toRingHom) h₀ τ pσ pκ,
        chart'.ink = chart.ink ∧ x.formal u h₀ L₁ π u₁ chart.lit =
          x.formal (u.comp e.toRingHom) h₀ L₁ (π.comp j.toRingHom) u₁ chart'.lit := by
  refine ⟨(congrArg (fun d : N₁ →+* qbar => d.comp j.toRingHom) hp).trans hb, ?_⟩
  have hl : x.LitAt (u.comp e.toRingHom) h₀ chart.ink := by
    unfold LitAt
    rw [← hv.1]
    exact chart.lit
  let chart' : x.RayPrice (u.comp e.toRingHom) h₀ τ pσ pκ :=
    { ink := chart.ink
      lit := hl
      sigma := chart.sigma
      cusp := chart.cusp
      small := fun i => by
        let v := u.comp e.toRingHom
        let L := R.roomLift (frames blk) (levels blk) i h₀ x.moving.hi (xb v)
          (R.sampledSheet paths frames levels v blk i)
        exact (rooms L τ).elim fun r h => ⟨r, h.1, fun z hz => (h.2 z hz).2⟩ }
  refine ⟨chart', rfl, x.formal_eq u h₀ L₁ π u₁ chart.lit hv _ ?_ chart'.lit⟩
  exact congrArg (fun d => π.comp d) hj.symm

end SheetLeaf
end BlockModel
end SectionConjecture.LogBound.TraceCharts
