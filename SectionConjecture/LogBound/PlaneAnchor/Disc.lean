import SectionConjecture.LogBound.PlaneAnchor.Radial
import SectionConjecture.LogBound.PlaneAnchor.Time
import SectionConjecture.LogBound.PlaneAnchor.LiftCircle

/-!
# The localized transverse disc and its markings

Apply the radius estimate to the restriction of the excluded polynomial.
A single lift at the base point fixes a continuous marking of the entire
family of boundary circles. No markings of the interior are needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Face

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients
open OAI.AlgebraicGeometry.ZilberPink.Transport MvPolynomial

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}

/-- Properties of the transverse disc used on the punctured plane chart. -/
structure Disc (F : MvPolynomial (Option τ) S.A) : Prop where
  unit : IsUnit ((radial F).coeff 0)
  pos (s : S.H.Mark) : 0 < radius F s
  lower (s : S.H.Mark) (w : ℂ) (hw : ‖w‖ ≤ 2 * radius F s) :
    ‖S.H.eval s ((radial F).coeff 0)‖ / 2 ≤ ‖evalTime (S.H.loc s) w F‖
  growth {X : Type} (g : Growth X) (x : X → S.H.Mark) (hx : g.marks x) :
    g.Bound (fun t => radius F (x t)) ∧ g.Bound (fun t => (radius F (x t))⁻¹) ∧
      g.Bound (fun t => Real.log (radius F (x t)))

/-- The numerical estimate for a single polynomial suffices on the whole chart.
The argument `bounds` is the radius estimate of #3142. -/
theorem disc_of_bounds [Finite τ]
    (hf : IsUnit (aeval (R := S.A) (splice (MvPolynomial.X (σ := τ) (R := S.A)) 0) F))
    (bounds : ∀ {X : Type} (g : Growth X) (n : ℕ) (a : X → ℕ → ℂ),
      (∀ i ≤ n, g.Bound (fun x => a x i)) → (∀ x, a x 0 ≠ 0) →
      g.Bound (fun x => (a x 0)⁻¹) →
      let r := fun x => ‖a x 0‖ / (4 * (1 + ∑ i ∈ Finset.range (n + 1), ‖a x i‖))
      (∀ x, 0 < r x ∧ r x ≤ 1/4) ∧ g.Bound r ∧ g.Bound (fun x => (r x)⁻¹) ∧
        g.Bound (fun x => Real.log (r x)) ∧ ∀ x (w : ℂ), ‖w‖ ≤ 2 * r x →
          ‖a x 0‖ / 2 ≤ ‖∑ i ∈ Finset.range (n+1), a x i * w^i‖) : Disc F := by
  have h := radial_unit F hf
  have h0 (s : S.H.Mark) : S.H.eval s ((radial F).coeff 0) ≠ 0 := (h.map _).ne_zero
  let g : Growth Unit := ⟨fun _ => 2, fun _ => le_rfl⟩
  have he (s : S.H.Mark) := bounds g (radial F).natDegree
    (fun _ i => S.H.eval s ((radial F).coeff i)) (fun _ _ => Growth.const _)
    (fun _ => h0 s) (Growth.const _)
  refine ⟨h, fun s => ((he s).1 ()).1, fun s w hw => ?_, fun g x hx => ?_⟩
  · rw [eval_radial]
    exact (he s).2.2.2.2 () w hw
  · obtain ⟨-, hr, hi, hl, -⟩ := bounds g (radial F).natDegree
      (fun t i => S.H.eval (x t) ((radial F).coeff i)) (fun _ _ => hx _)
      (fun t => h0 (x t)) (coeff_inv_bound F hx h)
    exact ⟨hr, hi, hl⟩

namespace Disc

variable (D : Disc F)
include D

lemma avoids (s : S.H.Mark) (w : ℂ) (hw : ‖w‖ ≤ 2 * radius F s) :
    evalTime (S.H.loc s) w F ≠ 0 :=
  norm_pos_iff.mp ((half_pos (norm_pos_iff.mpr (D.unit.map (S.H.eval s)).ne_zero)).trans_le
    (D.lower s w hw))

lemma time_le (c : Contour) (s : S.H.Mark) (t : ℝ) :
    ‖c.time (radius F s) t‖ ≤ 2 * radius F s := by
  rw [c.norm_time, Real.norm_of_nonneg (D.pos s).le, two_mul]
  exact le_add_of_nonneg_left (D.pos s).le

lemma inv_bound {X : Type} {g : Growth X} {x : X → S.H.Mark} (hx : g.marks x)
    (c : Contour) :
    (liftBound g).Bound (fun t : X × ℝ =>
      (evalTime (S.H.loc (x t.1)) (c.time (radius F (x t.1)) t.2) F)⁻¹) := by
  obtain ⟨k,hk⟩ := coeff_inv_bound F hx D.unit
  refine ⟨k+1, fun t => ?_⟩
  have h := D.lower _ _ (D.time_le c (x t.1) t.2)
  have hp := norm_pos_iff.mpr (D.unit.map (S.H.eval (x t.1))).ne_zero
  rw [norm_inv, pow_succ]
  refine (le_trans (inv_anti₀ (half_pos hp) h) ?_)
  rw [inv_div, div_eq_mul_inv, mul_comm]
  exact mul_le_mul (by rw [← norm_inv]; exact hk t.1) (g.two t.1) (by norm_num)
    (pow_nonneg (g.nonneg _) _)

lemma time_ne (c : Contour) (s : S.H.Mark) (t : ℝ) :
    c.time (radius F s) t ≠ 0 := by
  rw [← norm_pos_iff, c.norm_time, Real.norm_of_nonneg (D.pos s).le]
  exact D.pos s

end Disc

variable (P : PlaneChart S z F) (c : Contour)

/-- A marking of the boundary of each transverse disc, with the contour parameter
retained. The projection equation identifies every regular function on the open. -/
structure Lift where
  v : C(S.H.Mark × ℝ, P.star.U.H.Mark)
  eval (a : S.H.Mark × ℝ) (f : MvPolynomial (Option τ) S.A) :
    P.star.U.H.eval (v a) (P.star.loc.ψ (P.p f)) =
      evalTime (S.H.loc a.1) (c.time (radius F a.1) a.2) f

lemma exists_lift (D : Disc F) : Nonempty (Lift P c) := by
  let w := fun a : S.H.Mark × ℝ => c.time (radius F a.1) a.2
  have hw (a) : w a ≠ 0 := D.time_ne c _ _
  have hF (a) : evalTime (S.H.loc a.1) (w a) F ≠ 0 := D.avoids _ _ (D.time_le c _ _)
  let a := (S.H.zero, (0 : ℝ))
  obtain ⟨v₀, h₀⟩ := P.star.U.H.surjective
    (timePoint P (S.H.loc a.1) (w a) (hw a) (hF a))
  obtain ⟨v, -, hv⟩ := liftCircle P (c.continuous_time (continuous_radius F)) hw hF v₀ h₀
  exact ⟨⟨v,hv⟩⟩

/-- A prescribed marking along the positive radius extends to the whole
contour. The lift agrees along the entire section by covering uniqueness. -/
lemma lift_from_positive (D : Disc F) (u : C(S.H.Mark, P.star.U.H.Mark))
    (hu : ∀ s f, P.star.U.H.eval (u s) (P.star.loc.ψ (P.p f)) =
      evalTime (S.H.loc s) (radius F s) f) :
    ∃ V : Lift P c, ∀ s, V.v (s, 0) = u s := by
  let w := fun a : S.H.Mark × ℝ => c.time (radius F a.1) a.2
  have hw (a) : w a ≠ 0 := D.time_ne c _ _
  have hF (a) : evalTime (S.H.loc a.1) (w a) F ≠ 0 := D.avoids _ _ (D.time_le c _ _)
  have h (s) : P.star.U.H.loc (u s) =
      timePoint P (S.H.loc s) (w (s, 0)) (hw (s, 0)) (hF (s, 0)) := by
    refine timePoint_unique P _ _ _ _ _ fun f => ?_
    simp only [w, Contour.time, c.start, mul_one]
    exact hu s f
  obtain ⟨v, hv, he⟩ := liftCircle P (c.continuous_time (continuous_radius F)) hw hF
    (u S.H.zero) (h S.H.zero)
  refine ⟨⟨v, he⟩, congrFun ?_⟩
  change (fun s => v (s, 0)) = u
  refine P.star.U.H.covering.eq_of_comp_eq
    (v.continuous.comp (continuous_id.prodMk continuous_const)) u.continuous ?_ S.H.zero hv
  funext s
  exact (timePoint_unique P _ _ (hw (s, 0)) (hF (s, 0)) _ (he (s, 0))).trans (h s).symm

end SectionConjecture.LogBound.PlaneAnchor.Face
