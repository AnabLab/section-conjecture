import SectionConjecture.LogBound.PlaneAnchor.PieceDensity
import SectionConjecture.LogBound.PlaneAnchor.ChartArc
import SectionConjecture.LogBound.PlaneAnchor.ChartCrossing

/-!
# Reading disc and crossing pieces

The pointwise chart equations are checked in the local time of the piece.
They then give the density identity for every differentiable change of speed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Clock

open AlgebraicGeometry Filter Topology
open scoped unitInterval

variable {Y : SchFT ℂ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] {s : B}
    {X Y' P Q D : Γ(Y.X, ⊤)} {q : I → Y.pt (Sp.pt (RingHom.id ℂ))}

/-- The scalar integrand on a regular disc arc with its given derivative. -/
theorem Reads.arc {x y A C : B × ℂ → ℂ} {γ γ' : ℝ → ℂ} (cop : IsCoprime P Q)
    (hγ : ∀ t : I, HasDerivAt γ (γ' t) t)
    (h : ∀ t : I, let z := (s, γ t)
      DifferentiableAt ℂ x z ∧ DifferentiableAt ℂ y z ∧
      fderiv ℂ x z (0, 1) = (q t).val.evalΓ P * C z ∧
      fderiv ℂ y z (0, 1) = (q t).val.evalΓ Q * C z ∧
      (q t).val.evalΓ D = A z) :
    Reads X Y' P Q D q (fun t => (x (s, γ t), y (s, γ t)))
      (fun t => A (s, γ t) * C (s, γ t) * γ' t) := by
  intro g a b t v ρ ht hρ he cx cy
  obtain ⟨hx, hy, dx, dy, hD⟩ := h ⟨ρ t, ht⟩
  rw [← he] at dx dy hD
  exact PlaneTest.chartDensity_arc (s := s) (x := x) (y := y) (A := A) (C := C)
    (g := g) (a := a) (b := b) X Y' P Q D cop hρ (hγ ⟨ρ t, ht⟩) cx cy hx hy dx dy hD

/-- The scalar integrand on a logarithmic crossing, including a waist. -/
theorem Reads.traverse {x y A d F : B × ℂ × ℂ → ℂ} {w : B → ℂ} {u₀ v₀ L : ℂ}
    (cop : IsCoprime P Q)
    (h : ∀ t : I, let z := (s, Node.traverse u₀ v₀ L t)
      DifferentiableAt ℂ x z ∧ DifferentiableAt ℂ y z ∧
      DifferentiableAt ℂ d z ∧ DifferentiableAt ℂ F (s, x z, y z) ∧
      (∀ᶠ r in 𝓝 z, F (r.1, x r, y r) = d r * (r.2.1 * r.2.2 - w r.1)) ∧
      z.2.1 * z.2.2 = w s ∧ d z ≠ 0 ∧
      (q t).val.evalΓ P = fderiv ℂ F (s, x z, y z) (0, 0, 1) ∧
      (q t).val.evalΓ Q = -fderiv ℂ F (s, x z, y z) (0, 1, 0) ∧
      (q t).val.evalΓ D = A z) :
    Reads X Y' P Q D q (fun t => (x (s, Node.traverse u₀ v₀ L t), y (s, Node.traverse u₀ v₀ L t)))
      (fun t => L * Node.density A x y d (s, Node.traverse u₀ v₀ L t)) := by
  intro g a b t v ρ ht hρ he cx cy
  obtain ⟨hx, hy, hd, hF, eq, hz, hn, hp, hq, hD⟩ := h ⟨ρ t, ht⟩
  rw [← he] at hp hq hD
  exact PlaneTest.chartDensity_traverse (s := s) (x := x) (y := y) (A := A) (h := d)
    (F := F) (w := w) (u₀ := u₀) (v₀ := v₀) (L := L) (g := g) (a := a) (b := b)
    X Y' P Q D cop hρ cx cy hx hy hd hF eq hz hn hp hq hD

end SectionConjecture.LogBound.PlaneAnchor.Clock
