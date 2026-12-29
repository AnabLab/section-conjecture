import SectionConjecture.LogBound.PlaneAnchor.AdaptedPeriods
import SectionConjecture.LogBound.PlaneAnchor.AlongHit
import SectionConjecture.LogBound.PlaneAnchor.TangentCoefficient
import SectionConjecture.LogBound.PlaneAnchor.TangentExpansion
import SectionConjecture.LogBound.PlaneAnchor.CollectFractions
import SectionConjecture.LogBound.PlaneAnchor.TangentTensor

/-!
# Restriction of the plane connection along the zero section

For C2.13 of the comparison in trperiod, Lemma `lem:gen`, the plots
vary only in the base. The regular matrix on each plot comes from one
neighbourhood in the plane chart. This gives a common disc on which to
take the time limit of the derivatives. The algebraic one-form realizing
that limit is chosen on the base before the plot.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart.BaseSlice

open Matrix Filter
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.IteratedPeriods (HasMatrixDerivAtZero)
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Transport
open scoped Topology KaehlerDifferential

local notation "φ" => algebraMap ℚ ℂ

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite ι] [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {f : MvPolynomial (Option τ) S.A} (P : PlaneChart S z f)
    {n : Type} [Fintype n] [DecidableEq n]
    {N : Matrix n n ℚ} {U : S.H.Pt → Matrix n n ℂ}
    {V : Panel 2 P.star.U.H n} {X : Coeff P.star.U.H n}

/-- Clear powers of time, then the localization at `f`, as in
`PlaneChart.face_fraction`. Use the radial polynomials of the numerator
and the power of `f`, with every free coefficient zero. Apply the map
from `P.sectionAt 0` to the unit `P.p f` to see that the constant
coefficient of the latter is a unit. This works under just the section
hypothesis of `PlaneChart`, even if the entire face is unavailable. -/
theorem section_fraction (a : P.star.U.H.A) :
    ∃ (Q H : Polynomial S.H.A) (k : ℕ), IsUnit (H.coeff 0) ∧
      ∀ (g : Plot S.H) (r : ℂ) (p : Plot P.star.U.H),
        P.Along (Hom.id S.H) (fun _ => 0) g r p →
        (Q.map (S.H.eval (g.pt 0))).eval r =
          r ^ k * (H.map (S.H.eval (g.pt 0))).eval r * P.star.U.H.eval (p.pt 0) a := by
  sorry

/-- The constant term of a removable tangential coefficient descends.
We extract it on the section by the same argument as `along_hit`. -/
theorem hit (ω : Ω[P.star.U.H.A⁄ℚ]) :
    ∃ η : Ω[S.H.A⁄ℚ], ∀ (g : Plot S.H) (a : ℂ → ℂ), ContinuousAt a 0 →
      (∀ᶠ r in 𝓝[≠] (0 : ℂ), ∃ p, P.Along (Hom.id S.H) (fun _ => 0) g r p ∧
        p.hit ω = a r) → a 0 = g.hit η := by
  obtain ⟨m, b, ξ, hξ⟩ := P.tangent_expansion (Hom.id S.H) (fun _ => 0) ω
  let Y := {x : Plot S.H × ℂ × Plot P.star.U.H //
    P.Along (Hom.id S.H) (fun _ => 0) x.1 x.2.1 x.2.2}
  obtain ⟨Q, H, k, hu, he⟩ := collect_fractions (fun x : Y => S.H.eval (x.val.1.pt 0))
    (fun x => x.val.2.1) (fun x i => P.star.U.H.eval (x.val.2.2.pt 0) (b i)) (by
      intro i
      obtain ⟨q, h, l, unit, eq⟩ := section_fraction P (b i)
      exact ⟨q, h, l, unit, fun x => eq _ _ _ x.property⟩)
  obtain ⟨η, hη⟩ := tangent_coefficient ξ Q H k hu
  refine ⟨η, fun g a ha hp => hη g a ha ?_⟩
  filter_upwards [hp] with r hr
  obtain ⟨p, h, e⟩ := hr
  rw [← e, hξ g r p h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc]
  exact congrArg (· * g.hit (ξ i)) (he ⟨(g, r, p), h⟩ i)

variable {P}

/-- The base plot and time give a single strip with a constant rational
change at time zero. On a neighbourhood of the origin use the chart with
free coordinates zero, `g.glass.eventually` and `h.expansion`. Absorb the
left rational factor by conjugating the nilpotent and multiplying the
regular part on the left by its inverse. For the zero slice use
`compare_regular` as in `Boundary.base_patches` at each point of the
plot. The ratio to `C.value` is continuous, rational and hence constant
on a small disc. Invertibility at the origin follows from `C.eq`. -/
theorem strip (h : P.Boundary V N U) (C : Continued S.H N U) (g : Plot S.H) :
    ∃ (T : MarkedStrip V ((0 : ℂ), (0 : ℂ)) Prod.snd) (B : GL n ℚ),
      P.Located T.mark (fun z => S.H.loc (g.pt z.1)) (fun _ _ => 0) (0, 0) Prod.snd ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), (C.value (g.pt t)).val = B.val.map φ * T.U (t, 0) := by
  sorry

/-- Work near each point of the bidisc with nonzero time. Choose a
logarithm of that time, constant along the slice. Use the germ of the
translated plot (`g.glass.eventually`), `chart_analytic` and
`plot_through` as in `Located.parallel`. Apply `sheet_derivative` using
`good.P_eq` and `good.fits` transported by `per`. Cancel the constant
unipotent factor. At base parameter zero retain the same lifted plot
for all entries of the connection. -/
theorem parallel (good : X.Good) (per : X.P = V.P) (sound : Continuous V.P)
    (g : Plot S.H) (T : MarkedStrip V ((0 : ℂ), (0 : ℂ)) Prod.snd)
    (loc : P.Located T.mark (fun z => S.H.loc (g.pt z.1)) (fun _ _ => 0) (0, 0) Prod.snd) :
    (∀ᶠ y in 𝓝 ((0 : ℂ), (0 : ℂ)), y.2 ≠ 0 → ∀ i j,
      DifferentiableAt ℂ (fun t => T.U (t, y.2) i j) y.1) ∧
    ∀ᶠ r in 𝓝[≠] (0 : ℂ), ∃ p, P.Along (Hom.id S.H) (fun _ => 0) g r p ∧
      HasMatrixDerivAtZero (fun t => T.U (t, r)) (T.U (0, r) * X.omega.map p.hit) := by
  sorry

/-- Take the limit on a smaller common disc. Joint continuity gives
locally uniform convergence in the first variable as the second tends
to zero. Use the theorem on limits of holomorphic functions and their
derivatives, entry by entry. Define `G r` by multiplying that derivative
at zero on the left by the inverse of `Y (0,r)`. The inverse is continuous
near zero. Derivative uniqueness and cancellation give the last clause. -/
theorem removable (Y : ℂ × ℂ → Matrix n n ℂ)
    (reg : ∀ᶠ y in 𝓝 ((0 : ℂ), (0 : ℂ)), ContinuousAt Y y)
    (unit : IsUnit (Y (0, 0)))
    (hol : ∀ᶠ y in 𝓝 ((0 : ℂ), (0 : ℂ)), y.2 ≠ 0 → ∀ i j,
      DifferentiableAt ℂ (fun t => Y (t, y.2) i j) y.1) :
    ∃ G : ℂ → Matrix n n ℂ, (∀ i j, ContinuousAt (fun r => G r i j) 0) ∧
      HasMatrixDerivAtZero (fun t => Y (t, 0)) (Y (0, 0) * G 0) ∧
      ∀ᶠ r in 𝓝[≠] (0 : ℂ), ∀ M, HasMatrixDerivAtZero (fun t => Y (t, r)) (Y (0, r) * M) →
        M = G r := by
  sorry

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart.BaseSlice
