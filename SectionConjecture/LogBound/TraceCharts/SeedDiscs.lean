import SectionConjecture.LogBound.TraceCharts.SeedGraph
import SectionConjecture.LogBound.TraceCharts.MovingVertices

/-!
# One radius for the lines of a family of moving systems

Trmark 437–466. Each line has its own lift over the translated cover.
Choose the constants before the level of the growth estimate and before
any fibre point, and shrink all discs to a common radius.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open VolumeComparison Puiseux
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


namespace SeedLine

variable [IsAlgClosed k] [IsDomain T] {c₀ : T} (R : SeedLine C p q P Q c₀)

local notation "N₁" => C.P.Cover B.ring

/-- The bounds on a single lifted disc based at the central cover point. -/
def seedDiscAt (H₀ L₀ : ℝ) (u : N₁ →+* ℂ) (b : ℂ → R.M.D.R →+* ℂ) : Prop :=
  let x := u.comp ((C.P.fromSpread B.ring).comp R.M.A.incl)
  b 0 = x.comp R.M.D.ev ∧
    ∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) →
      (∀ a, b s (algebraMap R.M.A.R[X] R.M.D.R a) = eval₂ x s a) ∧
      (∀ t, AnalyticAt ℂ (fun s => b s t) s) ∧
      VertexBounds R.M.centre R.M.line.holes H₀ L₀ (b s)

/-- Choose the lifted family once per central point on this seed's line. -/
theorem exists_seedDiscs [Finite J] (F : SeedFrames R.cage.W) (b₁ : ℕ)
    {P₀ : ℝ → (N₁ →+* ℂ) → Prop} (hP : Growth P₀) :
    ∃ H₀ ≥ (1 : ℝ), ∃ Q₀ : ℝ → (R.M.D.R →+* ℂ) → Prop, Growth Q₀ ∧
      ∀ L₀ ≥ (0 : ℝ), ∃ b : (N₁ →+* ℂ) → ℂ → R.M.D.R →+* ℂ,
        ∀ u : N₁ →+* ℂ, P₀ L₀ u →
          R.seedDiscAt H₀ L₀ u (b u) ∧
          ∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) → Q₀ L₀ (b u s) := by
  have := R.M.D.etale
  let incl := (C.P.fromSpread B.ring).comp R.M.A.incl
  have clear (j) (t) (ht : t ∈ R.M.line.holes) (hne : t ≠ R.M.centre j) :
      IsUnit (incl (R.M.D.ev (R.M.centre j - t))) := by
    change IsUnit (R.coverBase (R.M.centre j - t))
    rw [map_sub]
    exact R.seedClear F b₁ j t ht hne
  obtain ⟨H, hH, Q, hQ, h⟩ := EtaleLift.moving_vertices R.M.D.ev R.M.D.zero
    incl hP R.M.centre R.M.line.holes clear
  refine ⟨H, hH, Q, hQ, ?_⟩
  intro L hL
  let b (x : N₁ →+* ℂ) := if hx : P₀ L x then (h L hL x hx).choose
    else fun _ : ℂ => x.comp R.coverBase
  refine ⟨b, fun u hu => ?_⟩
  have he : b u = (h L hL u hu).choose := dite_eq_left hu
  obtain ⟨h₀, hs⟩ := (h L hL u hu).choose_spec
  unfold seedDiscAt
  simp only [he]
  exact ⟨⟨h₀, fun s h => ⟨(hs s h).1, (hs s h).2.1, (hs s h).2.2.2⟩⟩,
    fun s h => (hs s h).2.2.1⟩

omit [IsAlgClosed k] [IsDomain T] in
theorem seedDiscAt_mono {u : N₁ →+* ℂ} {b : ℂ → R.M.D.R →+* ℂ}
    {H₀ H₁ L₀ : ℝ} (h : R.seedDiscAt H₀ L₀ u b) (hle : H₀ ≤ H₁) (hL : 0 ≤ L₀) :
    R.seedDiscAt H₁ L₀ u b := by
  have hneg := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg hle) (show 0 ≤ 1 + L₀ by positivity))
  refine ⟨h.1, fun s hs => ?_⟩
  obtain ⟨ha, hb, hv⟩ := h.2 s (hs.trans_le hneg)
  refine ⟨ha, hb, fun j => (hv.size j).trans ?_, fun j i hi hne => ?_⟩
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (by positivity))
  · exact (mul_le_mul_of_nonneg_left hneg (by norm_num : (0:ℝ) ≤ 2)).trans
      (hv.sep j i hi hne)

end SeedLine

namespace SeedLines

variable [IsAlgClosed k] {S : Type} {J I H : S → Type}
  {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  [Fintype S] [∀ i, Finite (J i)]

local notation "N₁" => C.P.Cover B.ring

/-- The height and radius constants are simultaneous over all the seeds.
Selection of the discs uses only the point of the common cover. -/
theorem exists_discs (F : ∀ t, SeedFrames (a.line t).cage.W)
    {P₀ : ℝ → (N₁ →+* ℂ) → Prop} (hP : Growth P₀) :
    ∃ H₀ ≥ (1 : ℝ), ∃ Q₀ : ∀ i, ℝ → ((a.line i).M.D.R →+* ℂ) → Prop,
      (∀ i, Growth (Q₀ i)) ∧
      ∀ L₀ ≥ (0 : ℝ), ∃ b : ∀ i, (N₁ →+* ℂ) → ℂ → (a.line i).M.D.R →+* ℂ,
        ∀ u : N₁ →+* ℂ, P₀ L₀ u → ∀ i,
          (a.line i).seedDiscAt H₀ L₀ u (b i u) ∧
          ∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) → Q₀ i L₀ (b i u s) := by
  choose A hA Q hQ hf using fun i => (a.line i).exists_seedDiscs (F i) 1 hP
  let M := 1 + ∑ i, A i
  have ha (i) : 0 ≤ A i := zero_le_one.trans (hA i)
  have hm (i) : A i ≤ M :=
    (Finset.single_le_sum (f := A) (fun j _ => ha j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨M, le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => ha j)), Q, hQ, ?_⟩
  intro L₀ hL
  choose b hb using fun i => hf i L₀ hL
  refine ⟨b, fun u hu i => ?_⟩
  obtain ⟨hd, hg⟩ := hb i u hu
  refine ⟨(a.line i).seedDiscAt_mono hd (hm i) hL, fun s hs => hg s (hs.trans_le ?_)⟩
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hm i)) (by positivity))

end SeedLines
end SectionConjecture.LogBound.TraceCharts
