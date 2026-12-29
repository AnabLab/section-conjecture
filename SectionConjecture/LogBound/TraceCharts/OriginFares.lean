import SectionConjecture.LogBound.TraceCharts.ArcScale
import SectionConjecture.LogBound.TraceCharts.SheetRay

/-!
# A finite-place cutoff for the lead letters before any complex reading

This is the origin part of the frame estimates. Its quantifiers cover
every scalar embedding and lift, independently of the common centre.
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

variable {Λ₀ : Type} [Finite Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))

open LocalSplitting.Receiver LocalSplitting.Receiver.Pullback

variable [Algebra.IsAlgebraic ℚ k] {A₁ : Type} [CommRing A₁] [Algebra k A₁]
  (m : Localization.Away C.P.d →+* A₁) {Z : Type} [Fintype Z]
  (a₁ : Z → A₁) (he : (MvPolynomial.aeval (R := k) a₁).toRingHom.Etale)
  (p₀ : A₁ →ₐ[k] k) (hm : p₀.toRingHom.comp m = C.P.zeroPoint)
  {p₁ : Nat.Primes}

local notation "N₁" => C.P.Cover B.ring
local notation "R₁" => Cover m N₁
local notation "π" => RingHom.comp (fromCover m N₁) R.coverBase

local notation "paths'" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "frames'" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "levels'" ls => (fun t : Λ₀ × J => ls (Prod.fst t))
local notation "towers" ls =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (ls (Prod.fst t)) (Prod.snd t))

set_option maxHeartbeats 400000 in
/-- Take the maximum of this cutoff and the one from grid_readings.
In particular, a discarded label still has an algebraic moving budget. -/
theorem origin_fares [DecidableEq Λ₀] [DecidableEq J] [Finite J] [Nonempty J]
    (b₀ : ℕ) (hp : p₁.val ≠ 2) :
    let := LocalSplitting.Receiver.Pullback.coordinates (k := k) m N₁ a₁
    have := C.P.etale B.ring
    have := cover_etale m N₁ a₁ he
    ∃ c₀ : ℕ, ∀ c' ≥ c₀, ∀ (χ : k →+* qbar) (z : Sol C.P.zeroPoint N₁)
      (ls : Λ₀ → ℕ) {N₀ d₀ : ℕ} {Port : Type}
      (x : R.SheetLeaf paths frames ls b₀ N₀ d₀ Port)
      (h₀ : 1 ≤ b₀) (u : (towers ls) →+* qbar),
      R.coverReading paths' frames' (levels' ls) Prod.snd u = χ.comp z.toRingHom →
      let W := R.M.D.coords R.M.line R.M.cusp ((frames x.moving.i).level b₀)
      let q₀ := LocalSplitting.Receiver.Pullback.origin m p₀ χ
        ((LocalSplitting.Receiver.Pullback.fibre m p₀ hm).symm z)
      ∃ w : Ink W.Var, x.LitAt u h₀ w ∧
        ∀ l : Lift k q₀ (some : Z → Option Z), ∀ v : Emb qbar, v.base = some p₁ →
          (l.feasible W π).lowest v + w.s v ≤ c' * Real.log p₁.val := by
  intro alg het he'
  let := Fintype.ofFinite J
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := J)).ne'
  let j := (Fintype.equivFinOfCardEq hd).symm
  choose K F H R' r D' c₀ hs using fun i =>
    ((R.spread ((frames i).level b₀)).arc_scale j j.surjective R.cusp_mem
      m a₁ he p₀ hm hp (show (0 : ℝ) < 1 from zero_lt_one)).2.2
  obtain ⟨c₁, hc₁⟩ := (Set.finite_range c₀).bddAbove
  refine ⟨c₁, ?_⟩
  intro c' hcc χ z ls N₀ d₀ Port x h₀ u hu W q₀
  let i := x.moving.i
  have hc : c₀ i ≤ c' := (hc₁ (Set.mem_range_self i)).trans hcc
  obtain ⟨w, _, hl, _, hb⟩ := ((hs i).2.2.2.2.2 c' hc).2 χ z
    ((frames i).level (ls i)) ((frames i).reduces h₀ x.moving.hi)
  refine ⟨w, ?_, fun l v hv => ?_⟩
  · unfold SheetLeaf.LitAt
    rw [hu]
    exact hl
  · obtain ⟨_, _, hb'⟩ := hb l
    exact (hb' v).2.2.2 hv

end BlockModel
end SectionConjecture.LogBound.TraceCharts
end
