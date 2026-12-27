import SectionConjecture.LogBound.PlaneAnchor.EulerResidue

/-!
# Descent of tangential hits to the base
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport MvPolynomial
open Filter Topology
open scoped KaehlerDifferential Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    (P : PlaneChart S z F) {B : Hall} (b : Hom B S.H) (G : τ → B.A)

/-- Compatibility of a plot with the chosen family at fixed time. -/
def Along (g : Plot B) (r : ℂ) (p : Plot P.star.U.H) : Prop :=
  ∀ᶠ t in 𝓝 (0 : ℂ), P.coords (P.star.U.H.loc (p.pt t)) =
    eval₂Hom ((B.eval (g.pt t)).comp b.ψ) (splice (fun j => B.eval (g.pt t) (G j)) r)

/-- Evaluation on the tangent plot uses only finitely many forms on the base. -/
def TangentExpansion : Prop :=
  ∀ ω : Ω[P.star.U.H.A⁄ℚ],
    ∃ (m : ℕ) (a : Fin m → P.star.U.H.A) (η : Fin m → Ω[B.A⁄ℚ]),
      ∀ (g : Plot B) (r : ℂ) (p : Plot P.star.U.H), P.Along b G g r p →
        p.hit ω = ∑ i, P.star.U.H.eval (p.pt 0) (a i) * g.hit (η i)

/-- Simultaneous denominators for a finite list of coefficients. -/
def CommonDenominator (A : Type) [CommRing A] : Prop :=
  ∀ {m : ℕ} {Y : Type} (σ : Y → A →+* ℂ) (r : Y → ℂ) (f : Y → Fin m → ℂ),
    (∀ i, ∃ (p h : Polynomial A) (k : ℕ), IsUnit (h.coeff 0) ∧
      ∀ x, (p.map (σ x)).eval (r x) =
        r x ^ k * (h.map (σ x)).eval (r x) * f x i) →
    ∃ (Q : Fin m → Polynomial A) (H : Polynomial A) (k : ℕ), IsUnit (H.coeff 0) ∧
      ∀ x i, ((Q i).map (σ x)).eval (r x) =
        r x ^ k * (H.map (σ x)).eval (r x) * f x i

/-- Evaluate the regular part of a rational combination of hits. -/
def HitCoefficient (B : Hall) : Prop :=
  ∀ {m : ℕ} (ω : Fin m → Ω[B.A⁄ℚ]) (Q : Fin m → Polynomial B.A) (H : Polynomial B.A)
    (k : ℕ), IsUnit (H.coeff 0) →
    ∃ η : Ω[B.A⁄ℚ], ∀ (g : Plot B) (f : ℂ → ℂ), ContinuousAt f 0 →
      (∀ᶠ r in 𝓝[≠] (0 : ℂ),
        (∑ i, ((Q i).map (B.eval (g.pt 0))).eval r * g.hit (ω i)) =
        r ^ k * (H.map (B.eval (g.pt 0))).eval r * f r) →
      f 0 = g.hit η

/-- The rational presentation on the full polynomial face also serves
after substitution of base and free coefficients. -/
theorem along_fraction (frac : P.FaceFraction) (a : P.star.U.H.A) :
    ∃ (Q H : Polynomial B.A) (k : ℕ), IsUnit (H.coeff 0) ∧
      ∀ (g : Plot B) (r : ℂ) (p : Plot P.star.U.H), P.Along b G g r p →
        (Q.map (B.eval (g.pt 0))).eval r =
          r ^ k * (H.map (B.eval (g.pt 0))).eval r * P.star.U.H.eval (p.pt 0) a := by
  obtain ⟨q, h, k, hu, he⟩ := frac a
  let ρ := eval₂Hom b.ψ G
  refine ⟨q.map ρ, h.map ρ, k, ?_, fun g r p hp => ?_⟩
  · rw [Polynomial.coeff_map]
    exact hu.map ρ
  rw [Polynomial.map_map, Polynomial.map_map]
  apply he
  have eq : ((B.eval (g.pt 0)).comp ρ).comp C = (B.eval (g.pt 0)).comp b.ψ := by
    ext x
    simp [ρ]
  have eg (j : τ) : ((B.eval (g.pt 0)).comp ρ) (X j) = B.eval (g.pt 0) (G j) := by
    simp [ρ]
  simp only [eq, eg]
  exact hp.self_of_nhds

/-- A tangential limit is given by the same algebraic one-form on
every plot. The neighbourhood and lifted plot can vary with the time. -/
theorem along_hit (frac : P.FaceFraction) (expansion : P.TangentExpansion b G)
    (common : CommonDenominator B.A) (coeff : HitCoefficient B)
    (ω : Ω[P.star.U.H.A⁄ℚ]) :
    ∃ η : Ω[B.A⁄ℚ], ∀ (g : Plot B) (f : ℂ → ℂ), ContinuousAt f 0 →
      (∀ᶠ r in 𝓝[≠] (0 : ℂ), ∃ p, P.Along b G g r p ∧ p.hit ω = f r) →
      f 0 = g.hit η := by
  obtain ⟨m, a, ξ, hξ⟩ := expansion ω
  let Y := {x : Plot B × ℂ × Plot P.star.U.H // P.Along b G x.1 x.2.1 x.2.2}
  obtain ⟨Q, H, k, hu, he⟩ := common (fun x : Y => B.eval (x.val.1.pt 0))
    (fun x => x.val.2.1) (fun x i => P.star.U.H.eval (x.val.2.2.pt 0) (a i)) (by
      intro i
      obtain ⟨q, h, l, unit, eq⟩ := P.along_fraction b G frac (a i)
      exact ⟨q, h, l, unit, fun x => eq _ _ _ x.property⟩)
  obtain ⟨η, hη⟩ := coeff ξ Q H k hu
  refine ⟨η, fun g f hf hp => hη g f hf ?_⟩
  filter_upwards [hp] with r hr
  obtain ⟨p, h, e⟩ := hr
  rw [← e, hξ g r p h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc]
  exact congrArg (· * g.hit (ξ i)) (he ⟨(g, r, p), h⟩ i)

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
