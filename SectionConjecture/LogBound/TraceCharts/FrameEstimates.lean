import SectionConjecture.LogBound.TraceCharts.FormalPrice
import SectionConjecture.LogBound.TraceCharts.RouteEstimates

/-!
# A simultaneous price for the marked frame towers

Trperiod 982–1013, trmark 119–141 and 465–483. First bound the finitely
many bottom charts. The receiver restrictions at the origin and at the
translated point then give the two prices in the actual marked charts,
at every higher level and every compatible embedding.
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
  (m : Localization.Away C.P.d →+* A₁) {Z Y₁ : Type} [Fintype Z] [Fintype Y₁]
  (a₁ : Z → A₁) (he : (MvPolynomial.aeval (R := k) a₁).toRingHom.Etale)
  (p₀ : A₁ →ₐ[k] k) (hm : p₀.toRingHom.comp m = C.P.zeroPoint)
  {k₀ : Type} [Field k₀] [Algebra k₀ A₁] {σ₀ : k₀ →+* ℂ}
  {D₁ : Set (Sol σ₀ A₁)} {p₁ : Nat.Primes} (η : Z → Option Y₁)

local notation "N₁" => C.P.Cover B.ring
local notation "R₁" => Cover m N₁
local notation "π" => RingHom.comp (fromCover m N₁) R.coverBase

/-- The bounds at all levels and marks, on the ordinary pair chart.
The first restriction is the one at the origin, and the second uses
the actual lift over the compact. -/
def FrameEstimates (b₀ : ℕ) (D₁ : Set (Sol σ₀ A₁)) (p₁ : Nat.Primes)
    (D₀ K₀ : ℝ) (c₀ : ℕ) : Prop :=
  let := LocalSplitting.Receiver.Pullback.coordinates (k := k) m N₁ a₁
  have := C.P.etale B.ring
  have := cover_etale m N₁ a₁ he
  ∀ i,
    let F := frames i
    let X₀ := R.spread (F.level b₀)
    let W := R.M.D.coords R.M.line R.M.cusp (F.level b₀)
    ∀ {b : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b) (c' : ℕ), c₀ ≤ c' →
    ∀ (χ : k →+* qbar) (x : Sol C.P.zeroPoint N₁) (q' : R₁ →+* qbar)
      (va vb : N₁ →+* qbar), va = χ.comp x.toRingHom → vb = q'.comp (fromCover m N₁) →
    ∀ τ : qbar →+* ℂ, (∃ z ∈ D₁, (τ.comp q').comp (algebraMap A₁ R₁) = z.toRingHom) →
    let q := LocalSplitting.Receiver.Pullback.origin m p₀ χ
      ((LocalSplitting.Receiver.Pullback.fibre m p₀ hm).symm x)
    let M := R.marked F h₀ hb (va.comp R.coverBase)
    let M' := R.marked F h₀ hb (vb.comp R.coverBase)
    ∃ w w' : Ink W.Var,
      (∀ {l : ℕ} {V : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm V)
        (γ : (X₀.route j shear).Markings M W), Lit w (X₀.route j shear) γ) ∧
      (∀ {l : ℕ} {V : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm V)
        (γ : (X₀.route j shear).Markings M' W), Lit w' (X₀.route j shear) γ) ∧
      w.s (Emb.ofCompleted none τ) ≤ D₀ ∧ w'.s (Emb.ofCompleted none τ) ≤ D₀ ∧
      (∀ l : Lift k q (some : Z → Option Z),
        (l.feasible W π).lowest (Emb.ofCompleted none τ) ≤ K₀ ∧
        ∀ o : Emb qbar, o.base = some p₁ →
          (l.feasible W π).lowest o + w.s o ≤ c' * Real.log p₁.val) ∧
      ∀ l : Lift k q' η, (l.feasible W π).lowest (Emb.ofCompleted none τ) ≤ K₀

/-- One choice of constants before specifying any of the levels, lifts,
embeddings, or walks. Only the bottom level and frames are fixed. -/
theorem frame_estimates [Finite J] [Nonempty J] (b₀ : ℕ) (hp : p₁.val ≠ 2)
    (hD : IsCompact D₁) :
    ∃ (D₀ K₀ : ℝ) (c₀ : ℕ), 0 ≤ D₀ ∧ 0 ≤ K₀ ∧
      R.FrameEstimates paths frames m a₁ he p₀ hm η b₀ D₁ p₁ D₀ K₀ c₀ := by
  let := Fintype.ofFinite J
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := J)).ne'
  let u := (Fintype.equivFinOfCardEq hd).symm
  let := LocalSplitting.Receiver.Pullback.coordinates (k := k) m N₁ a₁
  have := C.P.etale B.ring
  have := cover_etale m N₁ a₁ he
  choose f g r _ _ h using fun i =>
    (R.spread ((frames i).level b₀)).route_estimates u m u.surjective R.cusp_mem a₁ he
      p₀ hm hp (show (0 : ℝ) < 1 from zero_lt_one) hD η
  obtain ⟨D₀, hD₀⟩ := (Set.finite_range f).bddAbove
  obtain ⟨K₀, hK₀⟩ := (Set.finite_range g).bddAbove
  obtain ⟨c₀, hc₀⟩ := (Set.finite_range r).bddAbove
  refine ⟨max 0 D₀, max 0 K₀, c₀, le_max_left _ _, le_max_left _ _, ?_⟩
  intro i F X₀ W b h₀ hb c' hc χ x q' va vb ha hb' τ hτ q M M'
  have hM : M = X₀.levelAt χ x R.cusp_mem (F.level b) (F.reduces h₀ hb) :=
    (congrArg (fun z : N₁ →+* qbar => R.marked F h₀ hb (z.comp R.coverBase)) ha).trans
      (R.marked_atLift F h₀ hb χ x)
  have hM' : M'.q = q'.comp π := congrArg (fun z : N₁ →+* qbar => z.comp R.coverBase) hb'
  obtain ⟨w, w', hl, hl', hw, hw', ht, ht'⟩ :=
    h i c' ((hc₀ (Set.mem_range_self i)).trans hc) χ x (F.level b) (F.reduces h₀ hb)
      q' M' hM' τ hτ
  have h₁ := (hD₀ (Set.mem_range_self i)).trans (le_max_right 0 D₀)
  have h₂ := (hK₀ (Set.mem_range_self i)).trans (le_max_right 0 K₀)
  refine ⟨w, w', ?_, hl', hw.trans h₁, hw'.trans h₁,
    fun l => ⟨(ht l).1.trans h₂, (ht l).2⟩, fun l => (ht' l).trans h₂⟩
  rw [hM]
  exact hl

end BlockModel
end SectionConjecture.LogBound.TraceCharts
