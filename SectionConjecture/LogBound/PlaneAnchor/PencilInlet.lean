import SectionConjecture.LogBound.PlaneAnchor.MarkedPencil
import SectionConjecture.LogBound.PlaneAnchor.NodeEvaluation
import SectionConjecture.LogBound.PlaneAnchor.FormMinor
import SectionConjecture.LogBound.PlaneAnchor.Rechart
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Shrinking

/-!
# The labelled pencil on the common principal restriction

Choose the coefficients and the one excluded locus over the original
chart. The incidence conditions can then be imposed at the same time.
No nonvanishing at the original distinguished mark is required.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients.LegendreFamily
open MvPolynomial

variable {N ι : Type} [Finite N] [Finite ι] {d : ℕ}

/-- All the choices downstream of the first derivative, on the same chart. -/
def PencilOn (J : Hall) (z : ι → J.A) (a b : Terms d → J.A) (x : N → Fin 3 → J.A) : Prop :=
  Charted J.E z ∧ (∀ j, IsUnit (eval (x j) (form b))) ∧
    ∃ (U : Plain J.E (Terms d)) (F : MvPolynomial (Option (Terms d)) J.A)
      (P : PlaneChart (asAffine J) z F) (c : Hom P.star.U.H U.H)
      (g : Pass P.star.U.H (line J.E).H),
      U.poly = test d J.E ∧
      IsUnit (aeval (R := J.A) (OAI.AlgebraicGeometry.ZilberPink.Transport.splice
        (X (σ := Terms d) (R := J.A)) 0) F) ∧
      (∀ i, c.ψ (U.X i) = P.star.loc.ψ
        (P.p (C (a i) + X none * C (b i) + X none ^ 2 * X (some i)))) ∧
      ∀ u, coord (g.lift u) = P.star.U.H.eval u (P.star.loc.ψ (P.p (X none)))

private theorem choose_pencil {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {R : Type} [CommRing R] [IsDomain R] [Algebra E R]
    (A : Plain E (Terms d)) (ht : A.poly = test d E)
    (a : Terms d → R) (x : N → Fin 3 → R) (hx : ∀ j, ∃ i, x j i ≠ 0) :
    ∃ (b : Terms d → E) (r : R), r ≠ 0 ∧
      ∀ (J : Hall) (f : R →+* J.A) (z : ι → J.A), Charted J.E z →
      J.E = E → ∀ h : E ≤ J.E,
      (∀ v : E, f (algebraMap E R v) = algebraMap J.E J.A (IntermediateField.inclusion h v)) →
      IsUnit (f r) → PencilOn J z (f ∘ a) (f ∘ algebraMap E R ∘ b) (fun j => f ∘ x j) := by
  choose D hn hl he using fun j => node_evaluation d (x j) (hx j)
  obtain ⟨b, r, hr, h⟩ := marked_pencil A a D hn hl
  refine ⟨b, r, hr, ?_⟩
  intro J f z hz hE le comm unit
  subst E
  let F : R →ₐ[J.E] J.A := { f with commutes' := comm }
  obtain ⟨hd, q, P, c, g, hq, hc, hg⟩ := h (asAffine J) z hz F unit
  have eq : f ∘ algebraMap J.E R ∘ b = fun i => algebraMap J.E J.A (b i) :=
    funext fun i => F.commutes (b i)
  rw [eq]
  refine ⟨hz, ?_, A, q, P, c, g, ht, hq, hc, hg⟩
  intro j
  rw [← he j f]
  exact hd j

/-- One first variation and one additional factor for the open of the
incidence spread. This works even when the homogeneous coordinates
have only a nonzero common denominator before restriction. -/
theorem pencil_inlet {H : Hall} (A : Plain H.E (Terms d)) (ht : A.poly = test d H.E)
    (z : ι → H.A) (hz : Charted H.E z) (a : Terms d → H.A)
    (x : N → Fin 3 → H.A) (hx : ∀ j, ∃ i, x j i ≠ 0) :
    ∃ (b : Terms d → H.E) (s : H.A), s ≠ 0 ∧
      ∀ (J : Hall) (p : Pass J H) (r : H.A), p.Inlet r → s ∣ r →
      PencilOn J (p.ψ ∘ z) (p.ψ ∘ a) (p.ψ ∘ algebraMap H.E H.A ∘ b)
        (fun j => p.ψ ∘ x j) := by
  obtain ⟨b, s, hs, h⟩ := choose_pencil (ι := ι) A ht a x hx
  refine ⟨b, s, hs, ?_⟩
  intro J p r hp hd
  exact h J p.ψ _ (charted_pass p hp.principal.etale hz) hp.field p.le p.comm
    (isUnit_of_dvd_unit (map_dvd p.ψ hd) hp.unit)

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
