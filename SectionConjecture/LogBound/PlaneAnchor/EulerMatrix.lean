import SectionConjecture.LogBound.PlaneAnchor.StripLocation
import SectionConjecture.LogBound.PlaneAnchor.StripResidue

/-!
# Contraction of the smooth connection along plane Euler plots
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
    (P : PlaneChart S z F)

/-- Regular representatives for velocity along exponential changes in time. -/
def EulerScalar : Prop :=
  ∀ a : P.star.U.H.A, ∃ e : P.star.U.H.A,
    ∀ (b : S.H.Pt) (G : τ → ℂ) (r : ℂ) (u : ℂ → P.star.U.H.Pt),
      (∀ᶠ t in 𝓝 (0 : ℂ), P.coords (u t) =
        eval₂Hom b.toRingHom (splice G (r * Complex.exp t))) →
      HasDerivAt (fun t => u t a) (u 0 e) 0

open KaehlerDifferential

/-- Contract a one-form with the time Euler field, simultaneously for
every lifted plot, without choosing a lift of the field to the marks. -/
theorem euler_form (scalar : P.EulerScalar) (ω : Ω[P.star.U.H.A⁄ℚ]) :
    ∃ e : P.star.U.H.A, ∀ (b : S.H.Pt) (G : τ → ℂ) (r : ℂ) (p : Plot P.star.U.H),
      (∀ᶠ t in 𝓝 (0 : ℂ), P.coords (P.star.U.H.loc (p.pt t)) =
        eval₂Hom b.toRingHom (splice G (r * Complex.exp t))) →
      p.hit ω = P.star.U.H.eval (p.pt 0) e := by
  have h : ω ∈ Submodule.span P.star.U.H.A (Set.range (D ℚ P.star.U.H.A)) := by
    rw [span_range_derivation]
    trivial
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨e, he⟩ := scalar a
    exact ⟨e, fun b G r p hp =>
      (p.der a).unique (he b G r (fun t => P.star.U.H.loc (p.pt t)) hp)⟩
  | zero => exact ⟨0, fun _ _ _ p _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨d, hd⟩ := hy
    refine ⟨a + d, fun b G r p hp => ?_⟩
    rw [map_add, map_add, ha b G r p hp, hd b G r p hp]
  | smul c y _ hy =>
    obtain ⟨d, hd⟩ := hy
    refine ⟨c * d, fun b G r p hp => ?_⟩
    rw [LinearMap.map_smulₛₗ, smul_eq_mul, hd b G r p hp, map_mul]

variable {n : Type} [Fintype n] [DecidableEq n] (V : Panel 2 P.star.U.H n)

/-- One regular matrix for the smooth connection on all the plots. -/
theorem euler_matrix (scalar : P.EulerScalar) :
    ∃ W : Matrix n n P.star.U.H.A, ∀ (b : S.H.Pt) (G : τ → ℂ) (r : ℂ) (p : Plot P.star.U.H),
      (∀ᶠ t in 𝓝 (0 : ℂ), P.coords (P.star.U.H.loc (p.pt t)) =
        eval₂Hom b.toRingHom (splice G (r * Complex.exp t))) →
      V.conn.map p.hit = W.map (P.star.U.H.eval (p.pt 0)) := by
  choose W hW using fun i j => P.euler_form scalar (V.conn i j)
  exact ⟨Matrix.of W, fun b G r p hp => Matrix.ext fun i j => hW i j b G r p hp⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
