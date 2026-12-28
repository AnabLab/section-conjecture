import SectionConjecture.LogBound.PlaneAnchor.PencilAdjoints
import SectionConjecture.LogBound.PlaneAnchor.JoinedAdjoints

/-!
# The actual measured columns at time zero
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily

open AlgebraicGeometry MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open SectionConjecture.LogBound.PlaneTest

variable [Current] {J : Hall} {d : ℕ} {ι R : Type} [Finite ι] [CommRing R]
  {Z : SchFT J.A} {p : R →+* J.A} {a : Terms d → R}
  {z : ι → J.A} {b : Terms d → J.A}
  {q : SFT.Cart (Sp.map p) Z (model a).sft} (L : PencilFamily z b q)

/-- The pencil has the original coefficients along the whole zero face. -/
theorem face_coeff (i : Terms d) :
    L.D.ρ (pencil L.P (p ∘ a) b i) = C (p (a i)) := by
  dsimp only [pencil]
  rw [L.D.hρ]
  simp [OAI.AlgebraicGeometry.ZilberPink.Transport.splice]
  rfl

include L in
theorem face_infinity : IsUnit (infinityTest (p ∘ a)) := by
  have h := L.infinity.map (L.D.s.ψ.comp L.D.ρ)
  rw [map_infinityTest] at h
  convert h using 2
  funext i
  change p (a i) = L.D.s.ψ (L.D.ρ (pencil L.P (p ∘ a) b i))
  rw [L.face_coeff, L.D.zero]
  symm
  exact aeval_C _ _

attribute [local instance] pencilNoetherian

variable (hd : 3 ≤ d) {n : Type} [Fintype n] [DecidableEq n]
  (m : Marking L.P.star.U.H n (Cell.single (model L.coeffsAt).sft) 1)
  (u : L.Adjoints hd m)

omit [Fintype n] in
/-- Restrict the whole-chart numerator. All the free coefficients drop out
before evaluating at any particular point of the face. -/
theorem numerator_face (k : n) :
    MvPolynomial.map L.D.ρ (L.numerator hd m u k) =
      MvPolynomial.map C (frameColumn (chosenSplits hd (p ∘ a) L.face_infinity) (u.e k)) := by
  have h := L.infinity.map L.D.ρ
  rw [map_infinityTest] at h
  unfold numerator
  rw [frameColumn_natural hd _ L.infinity _ h L.D.ρ (fun _ => rfl)]
  exact (frameColumn_natural hd _ L.face_infinity _ h C
    (fun i => (L.face_coeff i).symm) (u.e k)).symm

variable {K : Type} [Field K] [Algebra ℚ K] (σ : J.A →+* K)

/-- The measured numerator at the zero section in the original column order. -/
def centralColumn (k : n) : MvPolynomial (Fin 2) K :=
  MvPolynomial.map (σ.comp (L.D.s.ψ.comp L.D.ρ)) (L.numerator hd m u k)

omit [Fintype n] in
theorem centralColumn_eq (k : n) (h : IsUnit (infinityTest (σ ∘ p ∘ a))) :
    L.centralColumn hd m u σ k =
      frameColumn (chosenSplits hd (σ ∘ p ∘ a) h) (u.e k) := by
  refine frameColumn_natural hd _ L.infinity _ h _ ?_ _
  intro i
  change σ (L.D.s.ψ (L.D.ρ (pencil L.P (p ∘ a) b i))) = σ (p (a i))
  rw [L.face_coeff, L.D.zero]
  exact congrArg σ (aeval_C _ _)

/-- All non-tree attachment readings of the actual adjoints suffice to kill the
entire joining line. -/
theorem centralColumn_zero (line : onJoiningHom (form (σ ∘ p ∘ a)) = 0)
    {I : Type} [Fintype I] (x : I → K) (hx : Function.Injective x)
    (hs : d - 3 < Fintype.card I) (c : n → K)
    (hz : ∀ j, eval ![x j, 0] (∑ k, C (c k) * L.centralColumn hd m u σ k) = 0) :
    onJoining (∑ k, C (c k) * L.centralColumn hd m u σ k) = 0 := by
  have h := L.face_infinity.map σ
  rw [map_infinityTest] at h
  have e : (∑ k, C (c k) * L.centralColumn hd m u σ k) =
      ∑ i, C (c (u.e.symm i)) * frameColumn (chosenSplits hd (σ ∘ p ∘ a) h) i := by
    refine Fintype.sum_equiv u.e _ _ fun k => ?_
    rw [L.centralColumn_eq hd m u σ k h, Equiv.symm_apply_apply]
  rw [e] at hz ⊢
  exact joining_zero _ line x hx hs (c ∘ u.e.symm) hz

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.PencilFamily
