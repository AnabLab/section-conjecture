import SectionConjecture.LogBound.TraceCharts.RouteEstimates
import SectionConjecture.LogBound.TraceCharts.SeedGraph

/-!
# Common chart estimates before choosing the levels of the seeds

For every seed use its own list of vertices and its own bottom torsor.
The bounds hold simultaneously for all the prescribed orders dividing
a fixed integer times a power of two, and for every pair of readings.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}


open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open Arith

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S]

open LocalSplitting.Receiver LocalSplitting.Receiver.Pullback

variable [Algebra.IsAlgebraic ℚ k] {A₁ : Type} [CommRing A₁] [Algebra k A₁]
  (m : Localization.Away C.P.d →+* A₁) {Z Y₁ : Type} [Fintype Z] [Fintype Y₁]
  (a₁ : Z → A₁) (he : (MvPolynomial.aeval (R := k) a₁).toRingHom.Etale)
  (p₀ : A₁ →ₐ[k] k) (hm : p₀.toRingHom.comp m = C.P.zeroPoint)
  {k₀ : Type} [Field k₀] [Algebra k₀ A₁] {σ₀ : k₀ →+* ℂ}
  {D₁ : Set (Sol σ₀ A₁)} {p₁ : Nat.Primes} (η : Z → Option Y₁)

local notation "N₁" => C.P.Cover B.ring
local notation "R₁" => Cover m N₁
local notation "πAt" i => RingHom.comp (fromCover m N₁) (a.coverBase i)

/-- The bounds at all levels and marks, on the ordinary pair chart.
The first restriction is the one at the origin, and the second uses
the actual lift over the compact. -/
def FrameEstimates (b₀ : ℕ) (D₁ : Set (Sol σ₀ A₁)) (p₁ : Nat.Primes)
    (D₀ K₀ : ℝ) (c₀ C₀ : ℕ) : Prop :=
  let := LocalSplitting.Receiver.Pullback.coordinates (k := k) m N₁ a₁
  have := C.P.etale B.ring
  have := cover_etale m N₁ a₁ he
  ∀ i,
    let R := a.line i
    let F := F i
    let X₀ := R.spread (F.level b₀)
    let W := R.M.D.coords R.M.line R.M.cusp (F.level b₀)
    ∀ {b : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b) (c' : ℕ), c₀ ≤ c' →
    ∀ (e₀ : ℕ+) (he₀ : Nat.card (GL F.I (ZMod (2 ^ b))) ∣ e₀.val),
    (∃ n : ℕ, e₀.val ∣ C₀ * 2 ^ n) →
    ∀ (χ : k →+* qbar) (x : Sol C.P.zeroPoint N₁) (q' : R₁ →+* qbar)
      (va vb : N₁ →+* qbar), va = χ.comp x.toRingHom → vb = q'.comp (fromCover m N₁) →
    ∀ τ : qbar →+* ℂ, (∃ z ∈ D₁, (τ.comp q').comp (algebraMap A₁ R₁) = z.toRingHom) →
    let q := LocalSplitting.Receiver.Pullback.origin m p₀ χ
      ((LocalSplitting.Receiver.Pullback.fibre m p₀ hm).symm x)
    let M := R.seedMarked he₀ h₀ hb (va.comp R.coverBase)
    let M' := R.seedMarked he₀ h₀ hb (vb.comp R.coverBase)
    ∃ w w' : Ink W.Var,
      (∀ {l : ℕ} {V : Type} (j : Fin (l + 1) → J i) (shear : Fin (l + 1) → Equiv.Perm V)
        (γ : (X₀.route j shear).Markings M W), Lit w (X₀.route j shear) γ) ∧
      (∀ {l : ℕ} {V : Type} (j : Fin (l + 1) → J i) (shear : Fin (l + 1) → Equiv.Perm V)
        (γ : (X₀.route j shear).Markings M' W), Lit w' (X₀.route j shear) γ) ∧
      w.s (Emb.ofCompleted none τ) ≤ D₀ ∧ w'.s (Emb.ofCompleted none τ) ≤ D₀ ∧
      (∀ l : Lift k q (some : Z → Option Z),
        (l.feasible W (πAt i)).lowest (Emb.ofCompleted none τ) ≤ K₀ ∧
        ∀ o : Emb qbar, o.base = some p₁ →
          (l.feasible W (πAt i)).lowest o + w.s o ≤ c' * Real.log p₁.val) ∧
      ∀ l : Lift k q' η, (l.feasible W (πAt i)).lowest (Emb.ofCompleted none τ) ≤ K₀

/-- One choice of constants before specifying any of the levels, lifts,
embeddings, or walks. Only the bottom level and frames are fixed. -/
theorem frame_estimates [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] (b₀ : ℕ) (hp : p₁.val ≠ 2)
    (hD : IsCompact D₁) (C₀ : ℕ) (hC : 0 < C₀) :
    ∃ (D₀ K₀ : ℝ) (c₀ : ℕ), 0 ≤ D₀ ∧ 0 ≤ K₀ ∧
      a.FrameEstimates F m a₁ he p₀ hm η b₀ D₁ p₁ D₀ K₀ c₀ C₀ := by
  choose d hd using fun i => Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := J i)).ne'
  let u (i : S) := (Fintype.equivFinOfCardEq (hd i)).symm
  let := LocalSplitting.Receiver.Pullback.coordinates (k := k) m N₁ a₁
  have := C.P.etale B.ring
  have := cover_etale m N₁ a₁ he
  choose f g r _ _ h using fun i =>
    ((a.line i).spread ((F i).level b₀)).route_estimates_of_dvd (u i) m (u i).surjective
      (a.line i).cusp_mem a₁ he
      p₀ hm hp (show (0 : ℝ) < 1 from zero_lt_one) hD η C₀ hC
  obtain ⟨D₀, hD₀⟩ := (Set.finite_range f).bddAbove
  obtain ⟨K₀, hK₀⟩ := (Set.finite_range g).bddAbove
  obtain ⟨c₀, hc₀⟩ := (Set.finite_range r).bddAbove
  refine ⟨max 0 D₀, max 0 K₀, c₀, le_max_left _ _, le_max_left _ _, ?_⟩
  intro i R F X₀ W b h₀ hb c' hc e₀ he₀ hd₀ χ x q' va vb ha hb' τ hτ q M M'
  have hM : M = (X₀.levelAt χ x R.cusp_mem (F.level b) (F.reduces h₀ hb)).withOrder e₀ he₀ :=
    (congrArg (fun z : N₁ →+* qbar => R.seedMarked he₀ h₀ hb (z.comp R.coverBase)) ha).trans
      (R.seedMarked_atLift he₀ h₀ hb χ x)
  have hM' : M'.q = q'.comp (πAt i) := congrArg (fun z : N₁ →+* qbar => z.comp R.coverBase) hb'
  obtain ⟨w, w', hl, hl', hw, hw', ht, ht'⟩ :=
    h i c' ((hc₀ (Set.mem_range_self i)).trans hc) χ x (F.level b) (F.reduces h₀ hb)
      e₀ he₀ hd₀ q' M' hM' τ hτ
  have h₁ := (hD₀ (Set.mem_range_self i)).trans (le_max_right 0 D₀)
  have h₂ := (hK₀ (Set.mem_range_self i)).trans (le_max_right 0 K₀)
  refine ⟨w, w', ?_, hl', hw.trans h₁, hw'.trans h₁,
    fun l => ⟨(ht l).1.trans h₂, (ht l).2⟩, fun l => (ht' l).trans h₂⟩
  rw [hM]
  exact hl

end SeedLines
end SectionConjecture.LogBound.TraceCharts
