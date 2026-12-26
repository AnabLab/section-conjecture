import SectionConjecture.LogBound.TorusExpansion.ArcInputs
import OAI.NumberTheory.ShaAV.Analytic.At

/-!
# The scalar tape on a common complex disc

Trperiod 800–838, 946–969. Fix the chart, coding field, digit rule and
prime power. The same radius and coefficient bound work at every level,
for every coordinate and at every complex embedding. After subtracting
the constant term, the displacement takes values in any prescribed
neighbourhood of zero on a smaller common disc.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

noncomputable section

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith PeriodBounds MovingGates.Radial
open OAI.NumberTheory.RankCircuits.EC InverseChart

local notation "w∞" => World.inf (RingEquiv.refl ℂ)

attribute [local instance] completedAlgebra FixedField.number

/-- The exponential coefficient estimate in one time variable gives
the coefficient bound at the reciprocal growth rate. -/
theorem coeffBound_of_exp {F : PowerSeries ℂ} {B L : ℝ}
    (hf : ∀ m : ℕ, ‖PowerSeries.coeff m F‖ ≤ Real.exp (B + L * m)) :
    w∞.CoeffBound (fun _ : Unit => Real.exp (-L)) F (Real.exp B) := by
  intro d
  obtain ⟨m, rfl⟩ : ∃ m, d = Finsupp.single () m := ⟨_, Finsupp.unique_single d⟩
  rw [World.monomialValue_const, Finsupp.degree_single]
  change ‖PowerSeries.coeff m F‖ * Real.exp (-L) ^ m ≤ Real.exp B
  refine (mul_le_mul_of_nonneg_right (hf m) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

/-- Shrinking by one half bounds the sum by twice the coefficient bound. -/
theorem gauss_half {F : PowerSeries ℂ} {B r : ℝ}
    (hf : w∞.CoeffBound (fun _ : Unit => r) F B) :
    w∞.Gauss (fun _ : Unit => (1 / 2 : ℝ) * r) F (B * 2) := by
  have hg := hf.gauss_shrink (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  norm_num [World.loss, Nat.card_eq_fintype_card] at hg ⊢
  exact hg

/-- The open disc in the complex time coordinate. -/
theorem timeDisc_open (r : ℝ) : IsOpen (w∞.disc (fun _ : Unit => r)) := by
  have h : w∞.disc (fun _ : Unit => r) = {x : Unit → ℂ | ‖x ()‖ < r} := by
    ext x
    simp [World.disc, World.v_inf]
    exact ⟨fun h => h (), fun h _ => h⟩
  rw [h]
  exact isOpen_lt (continuous_apply ()).norm continuous_const

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]}
  {K : IntermediateField ℚ k}

variable [Finite σ] [Finite ρ] [Finite τ] {R c a : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R}
  {hv : V.Fits B} {hw : Nested W B} {b : Parameters l.T.origin u}
  {A : OnTower Q.ground hv hw z b a}

/-- All choices affecting the slope occur before the interpolant. -/
def complexRate (Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R)
    (A : OnTower Q.ground hv hw z b a) (c : ℕ) : ℝ :=
  archRate ⟨p, Fact.out⟩ c
    (Real.log (Fintype.card b.J) + (A.growth + 1) + Q.rule.D + 1)

def complexRadius (Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R)
    (A : OnTower Q.ground hv hw z b a) (c : ℕ) : ℝ :=
  Real.exp (-complexRate Q A c)

theorem complexRadius_pos (Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R)
    (A : OnTower Q.ground hv hw z b a) (c : ℕ) : 0 < complexRadius Q A c :=
  Real.exp_pos _

namespace Interpolation

variable {s : l.Multiple} {d : LocalData W z I s} (Y : Interpolation A c d)
  (α : Q.ground.F →+* ℂ) (n : ℕ) (i : Slots σ ρ P.a ⊕ τ)

/-- The estimate applies to any ordinary embedding of the coding field. -/
theorem arc_coeff (m : ℕ) :
    ‖PowerSeries.coeff m (PowerSeries.map α (Y.arc n i))‖ ≤
      Real.exp (A.offset + complexRate Q A c * m) := by
  rw [PowerSeries.coeff_map]
  exact Arch.conjugate Q.ground.φ
    (Q.rule.arc_arch (RationalRows.weight Complexity.lie) c A.expansion.chart
      (Y.targets n) A.nonneg A.growth_nonneg i) α.toRatAlgHom m

theorem displacement_coeff (m : ℕ) :
    ‖PowerSeries.coeff m (displacement α (Y.arc n) i)‖ ≤
      Real.exp (A.offset + complexRate Q A c * m) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, displacement_zero, norm_zero]
    exact (Real.exp_pos _).le
  rw [displacement, map_sub, PowerSeries.coeff_C_of_ne_zero hm.ne', sub_zero]
  exact Y.arc_coeff α n i m

theorem arc_coeffBound :
    w∞.CoeffBound (fun _ : Unit => complexRadius Q A c)
      (PowerSeries.map α (Y.arc n i)) (Real.exp A.offset) :=
  coeffBound_of_exp (Y.arc_coeff α n i)

theorem displacement_coeffBound :
    w∞.CoeffBound (fun _ : Unit => complexRadius Q A c)
      (displacement α (Y.arc n) i) (Real.exp A.offset) :=
  coeffBound_of_exp (Y.displacement_coeff α n i)

theorem arc_hasSeriesAt :
    let F := PowerSeries.map α (Y.arc n i)
    w∞.HasSeriesAt (w∞.sum F) 0 F :=
  (Y.arc_coeffBound α n i).converges.hasSeries.hasSeriesAt_zero
    (fun _ => complexRadius_pos Q A c)

theorem displacement_hasSeriesAt :
    let F := displacement α (Y.arc n) i
    w∞.HasSeriesAt (w∞.sum F) 0 F :=
  (Y.displacement_coeffBound α n i).converges.hasSeries.hasSeriesAt_zero
    (fun _ => complexRadius_pos Q A c)

theorem arc_analyticAt {t : Unit → ℂ} (ht : t ∈ w∞.disc (fun _ : Unit => complexRadius Q A c)) :
    w∞.AnalyticAt (w∞.sum (PowerSeries.map α (Y.arc n i))) t :=
  (Y.arc_coeffBound α n i).converges.analytic.analyticAt ht

theorem displacement_analyticAt {t : Unit → ℂ}
    (ht : t ∈ w∞.disc (fun _ : Unit => complexRadius Q A c)) :
    w∞.AnalyticAt (w∞.sum (displacement α (Y.arc n) i)) t :=
  (Y.displacement_coeffBound α n i).converges.analytic.analyticAt ht

end Interpolation

/-- The same finite cutoffs approximate every embedded arc and its displacement
uniformly on a smaller closed disc. -/
theorem uniform_trunc {r ε : ℝ} (hr : r < complexRadius Q A c) (hε : 0 < ε) :
    ∀ᶠ t : Finset (Unit →₀ ℕ) in atTop, ∀ {s : l.Multiple} {d : LocalData W z I s}
      (Y : Interpolation A c d) (α : Q.ground.F →+* ℂ) (n : ℕ) (i : Slots σ ρ P.a ⊕ τ),
      ∀ x ∈ w∞.cdisc (fun _ : Unit => r),
        let F := PowerSeries.map α (Y.arc n i)
        let H := displacement α (Y.arc n) i
        ‖MvPolynomial.eval x (World.truncPoly t F) - w∞.sum F x‖ ≤ ε ∧
        ‖MvPolynomial.eval x (World.truncPoly t H) - w∞.sum H x‖ ≤ ε := by
  filter_upwards [w∞.eventually_trunc (r := fun _ : Unit => complexRadius Q A c)
    (s := fun _ : Unit => r) (fun _ => hr) (Real.exp A.offset) hε] with t ht
  intro s d Y α n i x hx
  exact ⟨ht _ (Y.arc_coeffBound α n i) x hx, ht _ (Y.displacement_coeffBound α n i) x hx⟩

/-- Shrink the time disc before choosing the point, interpolant, embedding
or level. The new radius bounds all the displacement series at once. -/
theorem small_gauss (Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R)
    (A : OnTower Q.ground hv hw z b a) (c : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < complexRadius Q A c ∧
      ∀ {s : l.Multiple} {d : LocalData W z I s} (Y : Interpolation A c d)
        (α : Q.ground.F →+* ℂ) (n : ℕ) (i : Slots σ ρ P.a ⊕ τ),
        w∞.Gauss (fun _ : Unit => r) (displacement α (Y.arc n) i) ε := by
  let M := Real.exp A.offset * 2
  let t := min 1 (ε / M)
  have hM : 0 < M := by unfold M; positivity
  have ht : 0 < t := lt_min zero_lt_one (div_pos hε hM)
  have ht₁ : t ≤ 1 := min_le_left ..
  have htε : t * M ≤ ε := (le_div_iff₀ hM).mp (min_le_right ..)
  have hr := complexRadius_pos Q A c
  refine ⟨t * ((1/2 : ℝ) * complexRadius Q A c), by positivity, ?_, ?_⟩
  · exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) ht₁) (by linarith)
  intro s d Y α n i
  exact ((gauss_half (Y.displacement_coeffBound α n i)).shrink
    (displacement_zero α (Y.arc n) i) ht ht₁).mono htε

/-- A common open disc around time zero on which every arc and displacement
is analytic and every displacement is strictly smaller than ε. -/
theorem small_image (Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R)
    (A : OnTower Q.ground hv hw z b a) (c : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < complexRadius Q A c ∧
      ∀ {s : l.Multiple} {d : LocalData W z I s} (Y : Interpolation A c d)
        (α : Q.ground.F →+* ℂ) (n : ℕ) (i : Slots σ ρ P.a ⊕ τ),
        ∀ x ∈ w∞.disc (fun _ : Unit => r),
          let F := PowerSeries.map α (Y.arc n i)
          let H := displacement α (Y.arc n) i
          w∞.AnalyticAt (w∞.sum F) x ∧ w∞.AnalyticAt (w∞.sum H) x ∧ ‖w∞.sum H x‖ < ε := by
  obtain ⟨r, hr, hr', h⟩ := small_gauss Q A c hε
  refine ⟨r, hr, hr', ?_⟩
  intro s d Y α n i x hx
  have hg := h Y α n i
  exact ⟨Y.arc_analyticAt α n i (w∞.disc_mono (fun _ => hr'.le) hx),
    hg.converges.analytic.analyticAt hx, hg.lt (displacement_zero α (Y.arc n) i) hε hx⟩

end
end SectionConjecture.LogBound.TorusExpansion
