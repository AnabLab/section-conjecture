import SectionConjecture.LogBound.FormalExtension.Primitive
import SectionConjecture.LogBound.RegularForms.FirstOrder

/-!
# Restricting the translation Jacobian to the normalized section

Trperiod 779–815. Set the second argument of addition to the identity
and the vertical block of the first one to zero. In the surviving
base variables a coordinate is a regular germ, by the choice of the
inverse chart.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.RegularForms

noncomputable section

open SAV AV Vertical FormalExtension MvPowerSeries InverseChart

variable {k σ J : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n r : ℕ}
  {u : σ → O.R} {b : Parameters O.origin u}

/-- Include the selected base variables in the extension coordinates. -/
def base (e : J ⊕ Fin n ≃ Fin r) : J ↪ Fin r :=
  ⟨fun j => e (.inl j), fun _ _ h => Sum.inl.inj (e.injective h)⟩

theorem base_restrict (e : J ⊕ Fin n ≃ Fin r) (f : MvPowerSeries (Fin r) k) :
    along e f = killCompl (base e) f := by
  rw [along, restrict_subst]
  congr 1
  funext i
  obtain ⟨j | j, rfl⟩ := e.surjective i
  · rw [pack_base]
    exact (killCompl_X (e := base e) j).symm
  · rw [pack_vector, killCompl_X_eq_zero]
    · rfl
    · rintro ⟨l, hl⟩
      exact Sum.inl_ne_inr (e.injective hl)

/-- Restriction to the first argument on the section. -/
def axes (e : J ⊕ Fin n ≃ Fin r) :
    MvPowerSeries (Fin 2 × Fin r) k →ₐ[k] MvPowerSeries J k :=
  (killCompl (base e)).comp (killCompl (Function.Embedding.sectR 0 (Fin r)))

variable (e : b.J ⊕ Fin n ≃ Fin r) {f : O.R →ₐ[k] b.Series}

theorem vars (hf : b.IsInverse f) (i j : Fin 2 × Fin r) :
    X j ∈ firstOrder O.origin f (axes e) i := by
  refine variable_mem _ _ ?_
  rw [axes, AlgHom.comp_apply]
  obtain ⟨c, j⟩ := j
  have hc : c = 0 ∨ c = 1 := by omega
  rcases hc with rfl | rfl
  · rw [show killCompl (Function.Embedding.sectR 0 (Fin r))
        (X (R := k) ((0 : Fin 2), j)) = X j from killCompl_X j, ← base_restrict, along,
        subst_X (hasSubst_of_constantCoeff_zero
          (pack_centered (k := k) e constantCoeff_X (v := 0) (fun _ => map_zero _)))]
    obtain ⟨l | l, rfl⟩ := e.surjective j
    · rw [pack_base, ← hf.parameter]
      exact image _ _ _
    · rw [pack_vector]; exact zero_mem _
  · rw [killCompl_X_eq_zero (by simp), map_zero]
    exact zero_mem _

end
end SectionConjecture.LogBound.RegularForms
