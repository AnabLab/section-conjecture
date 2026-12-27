import SectionConjecture.LogBound.Hubs.Identity

/-!
# Moving a layout to one point

Lemma 22.4 (`lem:fixed5`), trmean.tex 283–311, and the motion law (V2) of the
addendum, Prop. 42 (`prop:L224`),
Addendum-Sections-covers-and-abelian-logarithms.tex 1354, at the finite place.
The identity from one point to a layout costs at most the largest distance from
the point to a support site, times the log dimension. Split the index into its
legs (`Layout.legEquivOn`) and send each leg with `price_link`. As for
`price_link`, this holds over an arbitrary ultrametric field. At a single point
the crude bound costs only the entries.

* `price_atom_le`: a matrix at a single point.
* `price_pair_le`: a matrix between two points.
* `price_motion_le`, `price_motion_le_swap`: the identity between a point and a
  layout.
* `dist_hub_wall_le`: the hub at distance `R` from the wall is within
  `R + Y ^ 2 / (2 * R)` of the wall points at height at most `Y`.
-/

namespace SectionConjecture.LogBound.Hubs

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.ThermalPrice PadicSchanuel.LocalWeights
open Tensor Tensor.Flat UltrametricAbsoluteValue
open scoped Matrix

open Schanuel.Presentation

variable {θ : ℝ} {F : Type} [Field F] [UltrametricAbsoluteValue F]
  {D X Y : Type} [Fintype D] [Nonempty D] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  (P : NonarchimedeanPrice F θ)

/-- At a single point the price of a matrix is at most its entry bound to the
power of the temperature: the crude bound, as a point has width zero. -/
theorem price_atom_le (q : Plane) {T : Matrix X Y F} {B : ℝ} (hT : EntrywiseNormBound T B) :
    P.ρ ((Layout.atom q X).prod (.atom q Y)) (vec T) ≤ B ^ θ := by
  have hs : ((Layout.atom q X).prod (.atom q Y)).supp ⊆ (↑({q} : Finset Plane) : Set Plane) := by
    intro z hz
    rcases Layout.supp_prod _ _ hz with h | h <;> simpa using Layout.supp_atom _ _ h
  have hw : width {q} = 0 := by simpa using Cap.width_pair q q
  refine (P.crude (Finset.singleton_nonempty q) hs (vec T)).trans ?_
  rw [hw, Real.rpow_zero, one_mul]
  exact Real.rpow_le_rpow (vectorSupNorm_nonneg _) hT.le P.tpos.le

/-- A matrix between two points costs at most its entry bound to the power of
the temperature, times the identity sent between the points (`price_link`). -/
theorem price_pair_le [DecidableEq D] (a b : Plane) {T : Matrix X D F} {B : ℝ}
    (hT : EntrywiseNormBound T B) :
    P.ρ ((Layout.atom a X).prod (.atom b D)) (vec T) ≤
      B ^ θ * Real.exp (dist a b * Real.log (Fintype.card D)) := by
  have h := price_mul P (.atom a X) (.atom a D) (.atom b D) T 1
  rw [Matrix.mul_one, price_link] at h
  exact h.trans (mul_le_mul_of_nonneg_right (price_atom_le P a hT) (Real.exp_pos _).le)

/-- **Moving the legs of a layout to one point.** The identity from the point
`q` to a layout costs at most `d * log (card X)` when every support site is
within distance `d` of `q`. Split the index into its legs
(`Layout.legEquivOn`) and send each one with `price_link`. The log dimensions
of the legs add up to that of `X`. -/
theorem price_motion_le [DecidableEq X] (q : Plane) (L : Layout Plane X) {d : ℝ}
    (hd : ∀ s ∈ L.supp, dist q s ≤ d) :
    P.ρ ((Layout.atom q X).prod L) (vec (1 : Matrix X X F)) ≤
      Real.exp (d * Real.log (Fintype.card X)) := by
  classical
  have : Finite L.supp := L.finite_supp.to_subtype
  have : Fintype L.supp := Fintype.ofFinite _
  let e := L.legEquivOn L.supp subset_rfl
  let f : X × X → ∀ s : L.supp, L.Leg s × L.Leg s :=
    fun x s => (L.coord s x.1, L.coord s x.2)
  have hl : ((Layout.atom q X).prod L).Local (Layout.pi fun s : L.supp =>
      (Layout.atom q (L.Leg s)).prod (.atom (s : Plane) (L.Leg s))) f := by
    rintro t ⟨x, x'⟩ ⟨y, y'⟩ ⟨h, h'⟩ s
    refine ⟨fun ht => congrArg (L.coord s) (h ht), fun ht => ?_⟩
    subst ht
    exact (L.coord_eq_iff _ _ _).mpr h'
  have hf : (tpi fun s : L.supp => vec (1 : Matrix (L.Leg s) (L.Leg s) F)) ∘ f = vec 1 := by
    ext ⟨x, y⟩
    simp only [Function.comp_apply, tpi_apply, f, vec, Matrix.one_apply]
    by_cases hxy : x = y
    · simp [hxy]
    · rw [ite_eq_right hxy]
      obtain ⟨s, hs⟩ := Function.ne_iff.mp (e.injective.ne hxy)
      exact Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)
  have hc : Real.log (Fintype.card X) = ∑ s : L.supp, Real.log (Fintype.card (L.Leg s)) := by
    rw [Fintype.card_congr e, Fintype.card_pi, Nat.cast_prod,
      Real.log_prod fun s _ => by positivity]
  rw [← hf]
  refine (P.pull_le hl _).trans ?_
  simp only [P.prod, price_link, ← Real.exp_sum, Real.exp_le_exp, hc, Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hd s s.2)
    (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))

/-- **Moving the legs of a layout to one point**, in the other direction: the
identity is symmetric, so this is `price_motion_le` with the two factors
swapped. -/
theorem price_motion_le_swap [DecidableEq X] (q : Plane) (L : Layout Plane X) {d : ℝ}
    (hd : ∀ s ∈ L.supp, dist q s ≤ d) :
    P.ρ (L.prod (.atom q X)) (vec (1 : Matrix X X F)) ≤
      Real.exp (d * Real.log (Fintype.card X)) := by
  have he : vec (1 : Matrix X X F) ∘ Equiv.prodComm X X = vec 1 := by
    ext ⟨i, j⟩
    simp [vec, Matrix.one_apply, eq_comm]
  have hl : (L.prod (.atom q X)).Local ((Layout.atom q X).prod L) (Equiv.prodComm X X) :=
    fun _ _ _ h => ⟨h.2, h.1⟩
  rw [← he, P.equiv hl]
  exact price_motion_le P q L hd

/-- A point of the wall at height at most `Y` is within `R + Y ^ 2 / (2 * R)` of
either hub position at distance `R` from the wall. -/
theorem dist_hub_wall_le (s : Side) {R Y y h : ℝ} (hR : 0 < R) (hh : |h| = R)
    (hy : |y| ≤ Y) : dist (s.hub h) (wall y) ≤ R + Y ^ 2 / (2 * R) := by
  have hc : 2 * R * (Y ^ 2 / (2 * R)) = Y ^ 2 := by field_simp
  have hh2 : h ^ 2 = R ^ 2 := by rw [← sq_abs, hh]
  have hy2 : y ^ 2 ≤ Y ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  rw [s.dist_hub_wall]
  calc Real.sqrt (h ^ 2 + y ^ 2) ≤ Real.sqrt ((R + Y ^ 2 / (2 * R)) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Y ^ 2 / (2 * R))])
    _ = R + Y ^ 2 / (2 * R) := Real.sqrt_sq (by positivity)

end
end SectionConjecture.LogBound.Hubs
