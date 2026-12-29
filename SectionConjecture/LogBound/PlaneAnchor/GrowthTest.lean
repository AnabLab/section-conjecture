import SectionConjecture.LogBound.PlaneAnchor.FaceGrowth
import SectionConjecture.LogBound.PlaneAnchor.AdaptedPeriods

/-!
# The marked circle for the plane boundary

C2.14 of the comparison for trperiod, Lemma `lem:gen`.
Write time as the radius at the base mark times exp(z). The marked
comparison has to hold on a whole half-plane in z, including every
lift of the contour. A change of rows chosen independently on each
disc would have no growth estimate. Uniqueness at the centre lets us
use the same change on the whole marking space.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart.CircleTest

open Matrix Filter Face
open scoped Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients

local notation "φ" => algebraMap ℚ ℂ

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite ι] [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {f : MvPolynomial (Option τ) S.A} (P : PlaneChart S z f)
    {n : Type} [Fintype n] [DecidableEq n]
    {N : Matrix n n ℚ} {U : S.H.Pt → Matrix n n ℂ}
    {V : Panel 2 P.star.U.H n} {X : Coeff P.star.U.H n}

/-- The logarithms of the punctured double disc. -/
def logs := {u : ℂ | ‖Complex.exp u‖ < 2}

/-- The Puiseux parameter of the unscaled time. -/
def angle (r : ℝ) (u : ℂ) : ℂ :=
  ((Real.log r : ℂ) + u) / (2 * Real.pi * Complex.I)

/-- The sheet on the logarithmic domain and its literal restriction to
the contour. Values outside the domain are immaterial. -/
structure Sheet (c : Contour) where
  mark : S.H.Mark → ℂ → P.star.U.H.Mark
  cont : ContinuousOn (Function.uncurry mark) (Set.univ ×ˢ logs)
  loc : ∀ s u, u ∈ logs → ∀ a, P.star.U.H.eval (mark s u) (P.star.loc.ψ (P.p a)) =
    evalTime (S.H.loc s) ((radius f s : ℂ) * Complex.exp u) a
  arc : Lift P c
  trace : ∀ s t, arc.v (s, t) = mark s (c.l t)

/-- Use `P.sectionAt 0` to see that the constant term of the radial
polynomial is a unit. Use `Boundary.radius_bounds` as in `disc_of_bounds`
on this polynomial. Lift `timePoint` jointly over the marking space times
`logs`, adapting `existsUnique_liftCircle` to the contractible half-plane.
The disc avoids all excluded points. Restrict to `c.l` using `c.exp_l`
to get the same lift on the contour. -/
theorem on_disc (c : Contour) : Disc f ∧ Nonempty (Sheet P c) := by
  sorry

variable {P} {c : Contour}

/-- At each fixed base mark, the logarithmic period is holomorphic.
Use the projection to the chart to check the lifted plot on translating
the log parameter by the plot variable. The coordinates are constant
or exponential. Use `chart_analytic` and `good.fits` at the resulting
plot, and transfer by `per`. -/
theorem holomorphic (good : X.Good) (per : X.P = V.P) (L : Sheet P c) (s : S.H.Mark) :
    ∀ i j, DifferentiableOn ℂ (fun u => (V.P (L.mark s u)).val i j) logs := by
  sorry

/-- A single-valued regular factor on the germ, in the proposed
constant change of Betti marking. All logarithms are used. -/
def Matches (r : ℝ) (M : Matrix n n ℂ) (p : ℂ → GL n ℂ) (b A : GL n ℂ) : Prop :=
  ∃ W : ℂ → Matrix n n ℂ, ContinuousAt W 0 ∧ W 0 = b.val ∧
    ∀ᶠ u in comap Complex.re atBot,
      A.val * (p u).val = (1 + angle r u • M) * W (Complex.exp u)

/-- Near one mark choose a single change, valid at every nearby mark.
Use the local expansion with constant free parameters and time equal
to the radius times exp(u). Compare its marks to `L.mark` on a small
connected neighbourhood times a far left half-plane. The two periods
have continuous values there and their ratio is rational by
`good.P_eq`, hence constant. To identify the centre with `C.value`
use `compare_regular` as in `Boundary.base_patches` and the same
rational constancy on the base. This last change commutes with N by
`C.turn` and the comparison. Retain the period formula for every u
in that half-plane, including translates by a full turn. -/
theorem local_change (h : P.Boundary V N U) (C : Continued S.H N U)
    (good : X.Good) (per : X.P = V.P) (sound : Continuous V.P)
    (L : Sheet P c) (s : S.H.Mark) :
    ∃ A : GL n ℂ, ∀ᶠ t in 𝓝 s,
      Matches (radius f t) (N.map φ) (V.P ∘ L.mark t) (C.value t) A := by
  sorry

/-- Descend the untwisted function through exp. In the far left
half-plane the germ makes it periodic. The identity theorem extends
periodicity to `logs`. Descend by local logarithms and remove the
singularity by the given limit. The value at zero is invertible and
the other values are products of units. Use `nilExp_val_exp` and the
square-zero hypothesis to read the twists.

For uniqueness compare two changes at u and u + 2πi. The difference
of the two equations for each change reads M times the regular part.
Subtract angle times this difference to recover the regular part.
The ratio of the changes thus fixes b in the limit, forcing equality. -/
theorem fill {r : ℝ} {M : Matrix n n ℂ} (square : M * M = 0)
    {p : ℂ → GL n ℂ} {b A : GL n ℂ}
    (hol : ∀ i j, DifferentiableOn ℂ (fun u => (p u).val i j) logs)
    (germ : Matches r M p b A) :
    (∃ Y : ℂ → GL n ℂ, Y 0 = b ∧
      (∀ i j, DiffContOnCl ℂ (fun w => (Y w).val i j) (Metric.ball (0 : ℂ) 1)) ∧
      ∀ u ∈ logs, A * p u = nilExp (angle r u • M) * Y (Complex.exp u)) ∧
    ∀ B, Matches r M p b B → B = A := by
  sorry

/-- Passing from local to global changes costs a single constant
matrix. No uniform estimate for a family of rational changes is needed. -/
theorem global_change (h : P.Boundary V N U) (C : Continued S.H N U)
    (good : X.Good) (per : X.P = V.P) (sound : Continuous V.P)
    (L : Sheet P c) :
    ∃ (A : GL n ℂ) (Y : S.H.Mark → ℂ → GL n ℂ), (∀ s, Y s 0 = C.value s) ∧
      (∀ s i j, DiffContOnCl ℂ (fun w => (Y s w).val i j) (Metric.ball (0 : ℂ) 1)) ∧
      ∀ s t, A * V.P (L.arc.v (s, t)) =
        nilExp (c.arg (radius f s) t • N.map φ) * Y s (c.z t) := by
  have sq : N.map φ * N.map φ = 0 := by
    rw [← Matrix.map_mul, h.square, Matrix.map_zero _ (map_zero _)]
  choose A hA using local_change h C good per sound L
  have result (s) := fill sq (holomorphic good per L s) (hA s).self_of_nhds
  have const : IsLocallyConstant A := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    filter_upwards [hA s] with t ht
    exact ((result t).2 _ ht).symm
  choose Y base analytic read using fun s => (result s).1
  refine ⟨A S.H.zero, Y, base, analytic, fun s t => ?_⟩
  rw [L.trace, const.apply_eq_of_preconnectedSpace S.H.zero s]
  have hl : c.l t ∈ logs := by
    change ‖Complex.exp (c.l t)‖ < 2
    rw [c.exp_l, c.unit]
    norm_num
  exact (read s _ hl).trans (by rw [c.exp_l]; rfl)

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart.CircleTest
