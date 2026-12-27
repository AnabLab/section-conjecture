import SectionConjecture.LogBound.TraceCharts.BlockReadingRay
import SectionConjecture.LogBound.TraceCharts.FullVertex
import SectionConjecture.LogBound.LocalSplitting.FixedConvention

/-!
# The full list of markings from a sampled sheet

Trmark 189–220 and Proof-InternalSpecialization §1. Each factor of
the joint sheet algebra enumerates the markings at one level and
vertex, without repetitions and closed under the deck action. The
marked chart can be frozen at the seed independently of the lift.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock
open VolumeComparison Puiseux MovingGates LocalSplitting
open scoped Classical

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
  {c : E} {a : LegendreBlock.Pair c} {f : Pass R.cage.W (chart c).U}
  (F : BlockFrames R.cage a f)
  (b : ℕ) (j : J) {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b) (χ : C.P.Cover B.ring →+* qbar)

local notation "room₀" => R.room F b j
local notation "S₀" => R.M.D.bottom R.M.line R.M.cusp (F.level b₀)
local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (F.level b₀)
local notation "V₀" => R.vertexChart F b j h₀ hb χ
local notation "δ₀" => R.sampledVertex F b j h₀ hb χ
local notation "M₀" => R.marked F h₀ hb (χ.comp R.coverBase)
local notation "X₀" => R.spread (F.level b₀)

/-- The restricted formal marking still determines the central sheet. -/
theorem sampledVertex_injective : Function.Injective (fun δ => (δ₀ δ).1) := by
  intro δ δ' h
  apply (SheetAlgebras.solEquiv room₀ (R.clear_vertex F b j) χ).injective
  have he := EndpointBase.eq_of_vertexMarking_liftThrough
    (M := V₀) (U := (U₀).withVertex (R.M.centre j)) (r := room₀)
    (R.room_full F b j) (R.sheet_over F b j h₀ hb χ δ) (R.sheet_over F b j h₀ hb χ δ') h
  exact Sol.ext (fun x => RingHom.congr_fun he x)

/-- A change of frame comes from a change of the central sheet in the same room. -/
theorem sampledVertex_closed (δ : Sol χ (R.sheet F b j)) (g : (M₀).G) :
    ∃ δ', (δ₀ δ').1 = (M₀).F.push g (δ₀ δ).1 := by
  obtain ⟨φ, η, he, ht⟩ := (R.room_full F b j).deck g
  let e := SheetAlgebras.solEquiv room₀ (R.clear_vertex F b j) χ
  let δ' := e.symm ((e δ).comp φ)
  refine ⟨δ', ?_⟩
  let L := R.roomLift F b j h₀ hb χ δ
  let L' := R.roomLift F b j h₀ hb χ δ'
  have hc (x : (room₀).E) : MvPowerSeries.constantCoeff (L'.δ x) =
      MvPowerSeries.constantCoeff (L.δ (φ x)) := by
    exact (R.roomLift_constant F b j h₀ hb χ δ' x).trans
      ((DFunLike.congr_fun (e.apply_symm_apply ((e δ).comp φ)) x).trans
        (R.roomLift_constant F b j h₀ hb χ δ (φ x)).symm)
  exact EndpointBase.vertexMarking_push V₀ ((U₀).withVertex (R.M.centre j))
    room₀ L.δ L'.δ L.lift L'.lift g φ η he ht hc

variable (q₀ : R.M.D.R →+* qbar)

local notation "seed₀" => R.marked F h₀ hb q₀

/-- Use the full sheet over the chosen lift in the chart frozen at the seed. -/
def sampledList :
    FullList seed₀ U₀ (χ.comp R.coverBase) (fun _ : Fin 1 => R.M.centre j)
      (fun _ => if R.M.centre j ∈ R.M.line.holes then Polynomial.X else 0)
      (seed₀).e (Sol χ (R.sheet F b j)) :=
  letI : ConnectedSpace (PrimeSpectrum (S₀).C.B) :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum R.cage.W.A))
  fullList_of_isVertex (S := S₀) (a.good.integral.pull f).onAnchorZ h₀ hb (F.frames b₀)
    (F.level b) (F.frames b) q₀ (χ.comp R.coverBase) (seed₀).clear (M₀).clear U₀
    (R.M.centre j) (if R.M.centre j ∈ R.M.line.holes then Polynomial.X else 0)
    (fun δ => (δ₀ δ).1) (fun δ => (δ₀ δ).2)
    (R.sampledVertex_injective F b j h₀ hb χ) (R.sampledVertex_closed F b j h₀ hb χ)

theorem sampledList_γ (δ : Sol χ (R.sheet F b j)) (i : Fin 1) :
    (R.sampledList F b j h₀ hb χ q₀).γ δ i = (δ₀ δ).1 := rfl

/-- A price on every route applies to the one-vertex restriction of each sheet.
This supplies the lit-marking test for the level witness. -/
theorem sampledList_of_lit {ink : Ink (U₀).Var}
    (hlit : ∀ {l : ℕ} {Z : Type} (u : Fin (l + 1) → J) (sh : Fin (l + 1) → Equiv.Perm Z)
      (γ : ((X₀).route u sh).Markings M₀ U₀), Lit ink ((X₀).route u sh) γ)
    (prop : Puiseux (U₀).Var qbar → Prop)
    (h : ∀ {Y' : Type} {M' : MarkedChart S₀} {ρ : Route S₀ Y'} {γ : ρ.Markings M' U₀},
      Lit ink ρ γ → ∀ i x, prop ((γ i).1 x)) (δ : Sol χ (R.sheet F b j)) (i : Fin 1)
    (x : (seed₀).F.A) :
    prop ((R.sampledList F b j h₀ hb χ q₀).γ δ i x) :=
  h (hlit (l := 0) (fun _ => j) (fun _ => Equiv.refl Unit) (fun _ => δ₀ δ)) 0 x

end BlockModel
end SectionConjecture.LogBound.TraceCharts
