import SectionConjecture.LogBound.PlaneAnchor.PlaneFibre
import SectionConjecture.LogBound.PlaneAnchor.TurnLog
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Setting

/-!
# Coordinates of the positive turn on one marked plane chart

The lift at a logarithm has prescribed base, free coordinates and time.
These determine the location at either endpoint. Along a circular turn
we ask for continuity of the chosen marks only on that lifted path.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)
open MvPolynomial Filter Topology
open scoped unitInterval

namespace Node

/-- A unit increase of the logarithmic coordinate traces a positive turn. -/
theorem q_turn {z w : ℂ} (hz : Puiseux.q z = w) (t : I) :
    Puiseux.q (z + (t : ℂ)) = turnParameter w t :=
  (Puiseux.q_add z (t : ℂ)).trans (congrArg (fun u => u * Puiseux.q (t : ℂ)) hz)

/-- A neighbourhood of a point of the face contains every turn based
sufficiently close to the point, uniformly in the other parameters. -/
theorem eventually_whole_turn {T R : Type*} [TopologicalSpace T] [TopologicalSpace R]
    {p : T} {g : R} {D : T × R × ℂ → Prop}
    (h : ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), D y) :
    ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ t, D (y.1, y.2.1, turnParameter y.2.2 t) := by
  rw [nhds_prod_eq, nhds_prod_eq] at h ⊢
  obtain ⟨P, hp, Q, hq, join⟩ := eventually_prod_iff.mp h
  obtain ⟨G, hg, W, hw, pair⟩ := eventually_prod_iff.mp hq
  refine eventually_prod_iff.mpr ⟨P, hp, fun y => ∀ t, Q (y.1, turnParameter y.2 t),
    ?_, fun {_} h₁ {_} h₂ t => join h₁ (h₂ t)⟩
  exact eventually_prod_iff.mpr ⟨G, hg, fun z => ∀ t, W (turnParameter z t),
    eventually_turnParameter hw,
    fun {_} h₁ {_} h₂ t => pair h₁ (h₂ t)⟩

end Node

namespace PlaneChart

open Node

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι τ : Type}
    {S : AffineChart E} {a : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    (P : PlaneChart S a F)

/-- Both endpoints lie over the same point of the punctured chart.
There is no continuity assumption on the marks for this assertion. -/
theorem loc_add_one {b : S.H.Pt} {G : τ → ℂ} {w z : ℂ} {s : ℂ → P.star.U.H.Mark}
    (h : ∀ l, Puiseux.q l = w → P.coords (P.star.U.H.loc (s l)) =
      eval₂Hom b.toRingHom (splice G w)) (hz : Puiseux.q z = w) :
    P.star.U.H.loc (s z) = P.star.U.H.loc (s (z + 1)) :=
  P.coords_inj ((h z hz).trans (h _ ((Puiseux.q_add_one z).trans hz)).symm)

/-- The location condition with one neighbourhood for every logarithm. -/
theorem eventually_loc_add_one {Y : Type*} [TopologicalSpace Y] {x : Y}
    {b : Y → S.H.Pt} {G : Y → τ → ℂ} {w : Y → ℂ} {s : Y → ℂ → P.star.U.H.Mark}
    (h : ∀ᶠ y in 𝓝 x, ∀ z, Puiseux.q z = w y → P.coords (P.star.U.H.loc (s y z)) =
      eval₂Hom (b y).toRingHom (splice (G y) (w y))) :
    ∀ᶠ y in 𝓝 x, ∀ z, Puiseux.q z = w y →
      P.star.U.H.loc (s y z) = P.star.U.H.loc (s y (z + 1)) :=
  h.mono fun y hy _ hz => P.loc_add_one (s := s y) hy hz

/-- Read all the coordinates on the punctured chart from the evaluation
formula. The time and the free coordinates use the original ring elements. -/
theorem mark_coordinates {b : S.H.Pt} {G : τ → ℂ} {w : ℂ} {s : P.star.U.H.Mark}
    (h : P.coords (P.star.U.H.loc s) = eval₂Hom b.toRingHom (splice G w)) :
    P.base.pt (P.star.U.H.loc s) = b ∧
    (∀ i, P.star.U.H.eval s (P.star.loc.ψ (P.p (X (some i)))) = G i) ∧
    P.star.U.H.eval s (P.star.loc.ψ (P.p (X none))) = w := by
  have hx (i : Option τ) :
      P.star.U.H.eval s (P.star.loc.ψ (P.p (X i))) = splice G w i :=
    (RingHom.congr_fun h (X i)).trans (eval₂Hom_X' ..)
  refine ⟨Sol.ext fun u => ?_, fun i => hx (some i), hx none⟩
  exact (P.coords_C _ u).symm.trans ((RingHom.congr_fun h (C u)).trans (eval₂Hom_C ..))

/-- The path of actual marks, its endpoint equality and the full coordinate
formula on the closed turn. The base and free slots are fixed along each
turn, but may vary in the neighbourhood of the face. -/
theorem turn_path {T R : Type*} [TopologicalSpace T] [TopologicalSpace R]
    {p : T} {g : R} {b : T → S.H.Pt} {G : R → τ → ℂ}
    {s : T × R × ℂ → ℂ → P.star.U.H.Mark}
    (h : ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ z, Puiseux.q z = y.2.2 →
      P.coords (P.star.U.H.loc (s y z)) =
        eval₂Hom (b y.1).toRingHom (splice (G y.2.1) y.2.2)) :
    ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ z, Puiseux.q z = y.2.2 →
      Continuous (fun t : I => s (y.1, y.2.1, turnParameter y.2.2 t) (z + (t : ℂ))) →
      P.star.U.H.loc (s y z) = P.star.U.H.loc (s y (z + 1)) ∧
      ∃ γ : Path (s y z) (s y (z + 1)), ∀ t,
        γ t = s (y.1, y.2.1, turnParameter y.2.2 t) (z + (t : ℂ)) ∧
        P.coords (P.star.U.H.loc (γ t)) =
          eval₂Hom (b y.1).toRingHom (splice (G y.2.1) (turnParameter y.2.2 t)) ∧
        P.star.U.H.eval (γ t) (P.star.loc.ψ (P.p (X none))) = turnParameter y.2.2 t := by
  filter_upwards [h, eventually_whole_turn h] with y hy hall
  intro z hz hc
  let γ : Path (s y z) (s y (z + 1)) :=
    ⟨⟨_, hc⟩, by simp, by simp⟩
  refine ⟨P.loc_add_one (s := s y) hy hz, γ, fun t => ?_⟩
  have he : P.coords (P.star.U.H.loc (γ t)) =
      eval₂Hom (b y.1).toRingHom (splice (G y.2.1) (turnParameter y.2.2 t)) :=
    hall t _ (q_turn hz t)
  exact ⟨rfl, he, (P.mark_coordinates he).2.2⟩

end PlaneChart
end SectionConjecture.LogBound.PlaneAnchor
