import SectionConjecture.LogBound.TraceCharts.SheetLiftAlong
import SectionConjecture.LogBound.TraceCharts.PeriodCoordinates

/-!
# The local sheet above a paired reading

Trmean 243–250. The cover projection selects a period parameter
near the algebraic point. Pull the holomorphic joint sheet back
through this parameter. Its cover reading is the paired Taylor
point on the whole neighbourhood.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock
open Filter Topology Trace TraceRows
open scoped TensorProduct

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace JointRead

local notation "N₁" => C.P.Cover B.ring
local notation "R₁" => Localization.Away C.P.d

variable (Joint : Type) [CommRing Joint] [Algebra (C.P.Cover B.ring) Joint]
  [Algebra (Localization.Away C.P.d) Joint]
  [IsScalarTower (Localization.Away C.P.d) (C.P.Cover B.ring) Joint]
  [Algebra.Etale (Localization.Away C.P.d) Joint]

local notation "xb" => (fun u => RingHom.comp u (algebraMap N₁ Joint))

variable {g : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)}
  (ev : Evaluation C Λ S) {x₀ : Space g} (hx : x₀ ∈ S)

open AlgebraicGeometry CategoryTheory PeriodBoxes
open MovingGates LocalSplitting VolumeComparison Puiseux
open scoped Classical

variable {F : Type} [Field F] [Algebra F ℂ] [Algebra k ℂ]
  {A₀ : AbVar F} {incl : F →+* k}
  (b : SFT.Cart (Sp.map incl) (model G).alg (model A₀).alg)
  (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ) (o : Origin A₀ g)
  {R₁' X Z J₁ : Type} [CommRing R₁'] [Algebra (MvPolynomial X k) R₁']
  [Algebra.Etale (MvPolynomial X k) R₁'] [Fintype Z] [Fintype J₁]
  {p₁ : R₁' →+* qbar} {η : X → Option Z} (l : Receiver.Lift k p₁ η)
  {d : Axes J₁} {E₁ : IntermediateField ℚ qbar} (u : Axes.Inputs d E₁ Z)
  (τ : qbar →+* ℂ) (π : C.P.Cover B.ring →+* R₁')

omit [CharZero k] in
/-- Through a chosen joint point, realize the Taylor reading on a
single holomorphic branch of the period graph. -/
theorem exists_read_sheetLift (hS : IsOpen S)
    (hE : ∀ v ∈ S, ev.u v = chartValue O (pointAt hincl b o.lie v))
    (hin : (schemePt (pointAt hincl b o.lie x₀)).support ∈ O.emb.opensRange)
    (hf : ∀ i, (u.val i).support.Finite) {z₀ : J₁ → ℂ} (hz : ∀ j ∈ d.free, z₀ j = 0)
    (hπ : ∀ t : k, π (algebraMap R₁ N₁ (algebraMap k R₁ t)) =
      algebraMap (MvPolynomial X k) R₁' (MvPolynomial.C t))
    (φ : Joint →+* qbar) (hp : p₁.comp π = xb φ)
    (h₀ : ∀ r, τ (φ (algebraMap R₁ Joint r)) = ev.ρ hx x₀ r) :
    ∃ (v : (J₁ → ℂ) → Space g) (M : Space g → Joint →+* ℂ) (W : Set (J₁ → ℂ)),
      W ∈ 𝓝 z₀ ∧ v z₀ = x₀ ∧ M x₀ = τ.comp φ ∧ ContinuousOn v W ∧
      (∀ x, ContinuousOn (fun z => readPoint l u τ z x) W) ∧
      (∀ x, ContinuousOn (fun z => M (v z) x) W) ∧
      ∀ z ∈ W, v z ∈ S ∧ (∀ x, Absolute τ z (l.read u x)) ∧
        (readPoint l u τ z).comp π = xb (M (v z)) ∧
        (∀ r, M (v z) (algebraMap R₁ Joint r) = ev.ρ hx (v z) r) ∧
        ∀ x, AnalyticAt ℂ (fun w => M w x) (v z) := by
  have he (r : R₁) : τ (p₁ (π (algebraMap R₁ N₁ r))) = ev.ρ hx x₀ r := by
    rw [← h₀, IsScalarTower.algebraMap_apply R₁ N₁ Joint]
    exact congrArg τ (RingHom.congr_fun hp _)
  obtain ⟨v, U₀, hu, hv, hv', hc, hr⟩ :=
    exists_read_period b C o hincl ev hx hS hE hin l u τ π hf hz hπ he
  let χ := fun z => (readPoint l u τ z).comp π
  have ha : ContinuousAt v z₀ := hv'.continuousAt hu
  obtain ⟨M, hM, hm, hj⟩ := exists_sheetLift_along Joint ev hx
    hS v ha (hv.symm ▸ hx) χ (fun x => (hc (π x)).continuousAt hu)
    (Filter.mem_of_superset hu fun z hz => (hr z hz).2.2) (τ.comp φ) (by
      unfold χ
      rw [readPoint_zero l u τ hz]
      exact RingHom.ext fun x => congrArg τ (RingHom.congr_fun hp x).symm)
  rw [hv] at hM
  obtain ⟨W, hW, ho, h₀⟩ := mem_nhds_iff.mp (inter_mem hu (hj.and (ha.eventually hm)))
  have hsub : W ⊆ U₀ := fun z h => (hW h).1
  refine ⟨v, M, W, ho.mem_nhds h₀, hv, hM, hv'.mono hsub, fun x => (hc x).mono hsub,
    fun x z h => ?_, fun z h => ?_⟩
  · exact ((hW h).2.2.2 x).continuousAt.comp_continuousWithinAt (hv'.mono hsub z h)
  · exact ⟨(hr z (hsub h)).1, (hr z (hsub h)).2.1, (hW h).2.1.symm, (hW h).2.2⟩

end JointRead

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ) (vertices : Λ₀ → J)

local notation "N₁" => C.P.Cover B.ring
local notation "R₁" => Localization.Away C.P.d
local notation "Joint" => (⨂[N₁] i, R.sheet (frames i) (levels i) (vertices i))
local notation "xb" => R.coverReading paths frames levels vertices

variable [Fintype Λ₀] [FiniteDimensional K L] {g : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)}
  (ev : Evaluation C Λ S) {x₀ : Space g} (hx : x₀ ∈ S) (nWindows : ℕ)

open AlgebraicGeometry CategoryTheory PeriodBoxes
open MovingGates LocalSplitting VolumeComparison Puiseux
open scoped Classical

variable {F : Type} [Field F] [Algebra F ℂ] [Algebra k ℂ]
  {A₀ : AbVar F} {incl : F →+* k}
  (b : SFT.Cart (Sp.map incl) (model G).alg (model A₀).alg)
  (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ) (o : Origin A₀ g)
  {R₁' X Z J₁ : Type} [CommRing R₁'] [Algebra (MvPolynomial X k) R₁']
  [Algebra.Etale (MvPolynomial X k) R₁'] [Fintype Z] [Fintype J₁]
  {p₁ : R₁' →+* qbar} {η : X → Option Z} (l : Receiver.Lift k p₁ η)
  {d : Axes J₁} {E₁ : IntermediateField ℚ qbar} (u : Axes.Inputs d E₁ Z)
  (τ : qbar →+* ℂ) (π : C.P.Cover B.ring →+* R₁')

include nWindows in
/-- Through a chosen joint point, realize the Taylor reading on a
single holomorphic branch of the period graph. -/
theorem exists_read_sheetLift (hS : IsOpen S)
    (hE : ∀ v ∈ S, ev.u v = chartValue O (pointAt hincl b o.lie v))
    (hin : (schemePt (pointAt hincl b o.lie x₀)).support ∈ O.emb.opensRange)
    (hf : ∀ i, (u.val i).support.Finite) {z₀ : J₁ → ℂ} (hz : ∀ j ∈ d.free, z₀ j = 0)
    (hπ : ∀ t : k, π (algebraMap R₁ N₁ (algebraMap k R₁ t)) =
      algebraMap (MvPolynomial X k) R₁' (MvPolynomial.C t))
    (φ : Joint →+* qbar) (hp : p₁.comp π = xb φ)
    (h₀ : ∀ r, τ (φ (algebraMap R₁ Joint r)) = ev.ρ hx x₀ r) :
    ∃ (v : (J₁ → ℂ) → Space g) (M : Space g → Joint →+* ℂ) (W : Set (J₁ → ℂ)),
      W ∈ 𝓝 z₀ ∧ v z₀ = x₀ ∧ M x₀ = τ.comp φ ∧ ContinuousOn v W ∧
      (∀ x, ContinuousOn (fun z => readPoint l u τ z x) W) ∧
      (∀ x, ContinuousOn (fun z => M (v z) x) W) ∧
      ∀ z ∈ W, v z ∈ S ∧ (∀ x, Absolute τ z (l.read u x)) ∧
        (readPoint l u τ z).comp π = xb (M (v z)) ∧
        (∀ r, M (v z) (algebraMap R₁ Joint r) = ev.ρ hx (v z) r) ∧
        ∀ x, AnalyticAt ℂ (fun w => M w x) (v z) :=
  let _ : Algebra.Etale R₁ Joint :=
    (R.sheetGraph paths frames levels vertices ev hx nWindows).etale
  JointRead.exists_read_sheetLift Joint ev hx b hincl o l u τ π hS hE hin hf hz hπ φ hp h₀

end BlockModel
end SectionConjecture.LogBound.TraceCharts
