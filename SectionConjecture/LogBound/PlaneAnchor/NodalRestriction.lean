import SectionConjecture.LogBound.PlaneAnchor.NodalSpread
import SectionConjecture.LogBound.PlaneAnchor.FormOpen
import SectionConjecture.LogBound.PlaneAnchor.PencilInlet

/-!
# The pencil and incidence data on one open

Take the base equation and its labelled nodes before the final restriction.
The same denominator works for every chart over the original coefficient
field, including the chart chosen for the incidence frames.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi MvPolynomial

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {R : Type} [CommRing R] [IsDomain R] [Algebra E R]
    {N : Type} [Finite N] {d : ℕ}

/-- Choose the first variation and the extra denominator at the generic
mark, independently of the further open used to frame the incidence diagram. -/
theorem nodal_restriction (a : Terms d → R) (x : N → Fin 3 → R) (hd : 3 ≤ d)
    (u : R →+* ℂ) (inj : Function.Injective u)
    (h : NodalForm (u ∘ a) (fun e => u ∘ x e)) :
    ∃ (b : Terms d → E) (r : R), u r ≠ 0 ∧
      ∀ {ι : Type} [Finite ι] (J : AffineChart E) (f : R →ₐ[E] J.A),
      IsUnit (f r) → ∀ (z : ι → J.A), Charted E z →
        PencilOn J.H z (f ∘ a) (f ∘ algebraMap E R ∘ b) (fun e => f ∘ x e) ∧
        IsUnit (infinityTest (f ∘ a)) ∧
        ∀ v : J.A →+* ℂ, NodalForm ((v.comp f.toRingHom) ∘ a)
          (fun e => (v.comp f.toRingHom) ∘ x e) := by
  obtain ⟨A, _, ht, _⟩ := exists_fermat E hd
  obtain ⟨t, nt, keep⟩ := nodal_spread a x hd u inj h
  have ni : u (infinityTest a) ≠ 0 := by
    rw [map_infinityTest]
    exact (infinity_cut hd _ (homogeneous _)).mpr ⟨h.monic.trans_ne one_ne_zero, h.infinity⟩
  have live (j : N) : ∃ k, x j k ≠ 0 :=
    ⟨1, fun e => one_ne_zero ((h.affine j).symm.trans
      ((congrArg u e).trans (map_zero u)))⟩
  choose D hn hl he using fun j => node_evaluation d (x j) (live j)
  obtain ⟨b, s, ns, work⟩ := marked_pencil A a D hn hl
  refine ⟨b, s * (infinityTest a * t), ?_, ?_⟩
  · rw [map_mul, map_mul]
    exact mul_ne_zero ((map_ne_zero_iff _ inj).mpr ns)
      (mul_ne_zero ni ((map_ne_zero_iff _ inj).mpr nt))
  intro ι iι J f unit z hz
  rw [map_mul, map_mul, IsUnit.mul_iff, IsUnit.mul_iff] at unit
  have infinity : IsUnit (infinityTest (f ∘ a)) := by
    have hunit : IsUnit (f.toRingHom (infinityTest a)) := unit.2.1
    rw [map_infinityTest] at hunit
    exact hunit
  refine ⟨?_, infinity, fun v => keep (v.comp f.toRingHom) (unit.2.2.map v).ne_zero⟩
  obtain ⟨hd, q, P, c, g, hq, hc, hg⟩ := work J z hz f unit.1
  have eq : f ∘ algebraMap E R ∘ b = fun i => algebraMap E J.A (b i) :=
    funext fun i => f.commutes (b i)
  rw [eq]
  refine ⟨hz, ?_, A, q, P, c, g, ht, hq, hc, hg⟩
  intro j
  have hj := hd j
  rw [he] at hj
  exact hj

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
