import SectionConjecture.LogBound.RegularForms.Axes

/-!
# The two arguments of the universal addition law

Trperiod 779–815. Differentiating in the second block annihilates
the first. For the second block, restriction after differentiation
keeps only a constant. In the first block the restriction recovers
the original inverse chart.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.RegularForms

noncomputable section

open SAV AV Vertical FormalExtension MvPowerSeries InverseChart

variable {k σ J : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n r : ℕ}
  {u : σ → O.R} {b : Parameters O.origin u}

/-- Selected base parameters of argument c. -/
def block (e : J ⊕ Fin n ≃ Fin r) (c : Fin 2) : J ↪ Fin 2 × Fin r :=
  (base e).trans (Function.Embedding.sectR c _)

variable (e : b.J ⊕ Fin n ≃ Fin r) {f : O.R →ₐ[k] b.Series}

theorem first_arg (a : O.R) (j : Fin r) :
    subst (fun l => X (R := k) (block e 0 l)) (f a) ∈ firstOrder O.origin f (axes e) (1, j) := by
  constructor
  · rw [axes, AlgHom.comp_apply, killCompl_subst _ (hasSubst_of_constantCoeff_zero
      fun _ => constantCoeff_X _)]
    have he (l : b.J) : killCompl (Function.Embedding.sectR 0 (Fin r))
        (X (R := k) (block e 0 l)) = X (base e l) := killCompl_X _
    simp only [he]
    rw [killCompl_subst_X_embedding]
    exact image _ _ a
  · have hn : ((1 : Fin 2), j) ∉ Set.range (block e 0) := by
      rintro ⟨l, hl⟩
      exact zero_ne_one (congrArg Prod.fst hl)
    rw [pderiv_subst_X_embedding_of_notMem _ _ hn, map_zero]
    exact zero_mem _

theorem last_value (g : b.Series) : axes e (subst (fun l => X (R := k) (block e 1 l)) g)
    ∈ germs O.origin f := by
  have hn (l) : block e 1 l ∉ Set.range (Function.Embedding.sectR 0 (Fin r)) := by
    rintro ⟨l, hl⟩
    exact zero_ne_one (congrArg Prod.fst hl)
  rw [axes, AlgHom.comp_apply, killCompl_subst_X_of_notMem _ hn]
  change killCompl (base e) (algebraMap k _ _) ∈ _
  rw [AlgHom.commutes]
  exact (germs _ _).algebraMap_mem _

theorem last_arg (a : O.R) (j : Fin r) :
    subst (fun l => X (R := k) (block e 1 l)) (f a) ∈ firstOrder O.origin f (axes e) (1, j) := by
  refine ⟨last_value e _, ?_⟩
  by_cases h : ((1 : Fin 2), j) ∈ Set.range (block e 1)
  · obtain ⟨l, he⟩ := h
    rw [← he, pderiv_subst_X_embedding]
    exact last_value _ _
  · rw [pderiv_subst_X_embedding_of_notMem _ _ h, map_zero]
    exact zero_mem _

end
end SectionConjecture.LogBound.RegularForms
