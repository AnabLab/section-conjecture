import SectionConjecture.LogBound.PlaneAnchor.PencilFactor
import SectionConjecture.LogBound.PlaneAnchor.PencilMaps
import SectionConjecture.LogBound.PlaneAnchor.SmoothingChoice

/-!
# One pencil for the nodes and the open of smooth forms

Choose the first derivative in the field of constants. Only the
base is shrunk to make the finitely many leading terms invertible.
The free second-order coefficients survive on the whole face.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients.LegendreFamily
open MvPolynomial

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {A τ N : Type} [CommRing A] [IsDomain A] [Algebra E A] [Finite τ] [Finite N]

/-- Take the linear tests to be evaluation of the first derivative at
each labelled node. The conclusion survives any further base restriction
that makes the one denominator a unit. -/
theorem marked_pencil (H : Plain E τ) (a : τ → A)
    (D : N → MvPolynomial τ A) (hne : ∀ j, D j ≠ 0) (hlin : ∀ j, (D j).IsHomogeneous 1) :
    ∃ (b : τ → E) (s : A), s ≠ 0 ∧
    ∀ {ι : Type} [Finite ι] (S : AffineChart E) (z : ι → S.A) (_ : Charted E z)
      (f : A →ₐ[E] S.A), IsUnit (f s) →
        (∀ j, IsUnit ((D j).eval₂ f.toRingHom (fun i => algebraMap E S.A (b i)))) ∧
        ∃ (F : MvPolynomial (Option τ) S.A) (P : PlaneChart S z F)
          (c : Hom P.star.U.H H.H) (g : Pass P.star.U.H (line E).H),
          IsUnit (aeval (R := S.A) (OAI.AlgebraicGeometry.ZilberPink.Transport.splice
            (X (σ := τ) (R := S.A)) 0) F) ∧
          (∀ i, c.ψ (H.X i) = P.star.loc.ψ
            (P.p (C (f (a i)) + X none * C (algebraMap E S.A (b i)) +
              X none ^ 2 * X (some i)))) ∧
          ∀ x, coord (g.lift x) = P.star.U.H.eval x (P.star.loc.ψ (P.p (X none))) := by
  let R : MvPolynomial τ A :=
    aeval (fun i => C (a i) + X i) (MvPolynomial.map (algebraMap E A) H.poly)
  let tests : Option N → MvPolynomial τ A := fun j => j.elim R D
  have ht : ∀ j, tests j ≠ 0 := by
    rintro (_ | j)
    · exact translate_ne a H.poly H.ne
    · exact hne j
  obtain ⟨b, v, s, hs, hv, hd⟩ := smoothing_choice E tests ht
  refine ⟨b, s, hs, ?_⟩
  intro ι iι S z hz f hu
  constructor
  · intro j
    have hj := hd (some j)
    change eval _ (homogeneousComponent _ (D j)) ∣ s at hj
    rw [homogeneousComponent_of_mem (m := v (some j)) (n := 1) (hlin j)] at hj
    split at hj
    · have h := isUnit_of_dvd_unit (map_dvd f.toRingHom hj) hu
      rw [eval₂_comp] at h
      have e : f.toRingHom ∘ (fun i => algebraMap E A (b i)) =
          (fun i => algebraMap E S.A (b i)) := funext fun i => f.commutes _
      rwa [e] at h
    · exact (hs (by simpa using hj)).elim
  obtain ⟨Q, hQ, h⟩ :=
    pencil_factor f H.poly a b R rfl (v none) s hu (hv none) (hd none)
  let F : MvPolynomial (Option τ) S.A := (X none ^ 2 - 1) * Q
  have hf : IsUnit (face F) := by
    unfold F
    rw [map_mul]
    exact IsUnit.mul (by simp [face]) hQ
  have e : (fun j => Option.elim j (0 : MvPolynomial τ S.A) X) =
      OAI.AlgebraicGeometry.ZilberPink.Transport.splice X 0 := by
    funext i
    cases i <;> rfl
  unfold face at hf
  rw [e] at hf
  obtain ⟨P⟩ := exists_planeChart S z F hz hf
  obtain ⟨c, g, hc, hg⟩ := pencil_maps P H (f ∘ a) (fun i => algebraMap E S.A (b i))
    (dvd_mul_right _ _) (v none) Q (dvd_mul_left _ _) h
  exact ⟨F, P, c, g, hf, hc, hg⟩

end SectionConjecture.LogBound.PlaneAnchor
