import SectionConjecture.LogBound.RegularForms.Arguments
import SectionConjecture.LogBound.RegularForms.Sum

/-!
# Regularity of the translation Jacobian

Trperiod 779–815. In the same selected coordinates, the partial
derivatives of the addition law along the second argument, read
on the normalized section of the first, are regular germs.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.RegularForms

open SAV AV Vertical Vertical.Family FormalExtension Division MvPowerSeries InverseChart

variable {k σ : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n r : ℕ}
  {V : Family G n} {s : V.Normalized O} {u : σ → O.R} {b : Parameters O.origin u}
  {e : b.J ⊕ Fin n ≃ Fin r} {F : Fin r → MvPowerSeries (Fin 2 × Fin r) k}
  {L : Type} [NormedField L] [Algebra k L] (A : Law s L)
  {f : O.R →ₐ[k] b.Series}

include A in
theorem translation (hf : b.IsInverse f) (hF : Universal s e F) (i j : Fin r) :
    F i ∈ firstOrder O.origin f (axes e) (1, j) := by
  obtain ⟨Y, Z, ⟨x, v, hx, _, hx', hv, rfl⟩, ⟨y, w, hy, _, hy', hw, rfl⟩, h⟩ := hF
  refine sum_mem A hf hx hy ?_ ?_ ?_ ?_ h i
  · intro a
    rw [← hf.subst_eq hx a]
    simp only [hx']
    exact first_arg e a j
  · intro a
    rw [← hf.subst_eq hy a]
    simp only [hy']
    exact last_arg e a j
  · intro l
    rw [hv]
    exact vars _ hf _ _
  · intro l
    rw [hw]
    exact vars _ hf _ _

include A in
theorem jacobian (hf : b.IsInverse f) (hF : Universal s e F) (i j : Fin r) :
    killCompl (base e) (hF.group.jacobian i j) ∈ germs O.origin f := by
  rw [MvFormalGroup.jacobian, Matrix.of_apply, MvFormalGroup.subst₂_X_zero]
  exact (translation A hf hF i j).2

end SectionConjecture.LogBound.RegularForms
