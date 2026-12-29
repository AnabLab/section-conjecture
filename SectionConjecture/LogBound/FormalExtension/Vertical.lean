import SectionConjecture.LogBound.FormalExtension.Linear

/-!
# The formal logarithm on the vector subgroup

Trperiod 779–815. On the vertical subgroup the law is ordinary
addition. Its logarithm is therefore equal to its own linear part.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FormalExtension

noncomputable section

open SAV AV Vertical InverseChart MvPowerSeries

variable {k σ T J : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n r : ℕ}
  {V : Family G n} {s : V.Normalized O} {u : σ → O.R} {b : Parameters O.origin u}

/-- Inclusion of the vertical block. -/
def right (e : J ⊕ Fin n ≃ Fin r) : Fin n ↪ Fin r :=
  ⟨fun j => e (.inr j), fun _ _ h => Sum.inr.inj (e.injective h)⟩

theorem right_restrict (e : J ⊕ Fin n ≃ Fin r) (f : MvPowerSeries (Fin r) k) :
    subst (pack e 0 (X (R := k))) f = killCompl (right e) f := by
  rw [restrict_subst]
  congr 1
  funext i
  obtain ⟨j | j, rfl⟩ := e.surjective i
  · rw [pack_base, killCompl_X_eq_zero]
    · rfl
    · rintro ⟨l, hl⟩
      exact Sum.inr_ne_inl (e.injective hl)
  · rw [pack_vector]
    exact (killCompl_X (e := right e) j).symm

variable [CharZero k] {e : b.J ⊕ Fin n ≃ Fin r} {F : Fin r → MvPowerSeries (Fin 2 × Fin r) k}
  {ℓ : Fin r → MvPowerSeries (Fin r) k}

theorem Universal.vector_X (hF : Universal s e F)
    (hℓ : hF.group.IsLogarithm (RingHom.id k) ℓ) (i : Fin r) :
    subst (pack e 0 (X (R := k))) (ℓ i) = pack e 0 (X (R := k)) i := by
  let v : Fin n → MvPowerSeries (Fin n) k := X
  let p := pack e 0 v
  have hp : Presents s e p (V.ι _ v) := .vector constantCoeff_X
  have h₂ : Presents s e (pack e 0 (v + v)) (V.ι _ v + V.ι _ v) := by
    rw [← map_add]
    exact .vector (fun j => by simp [v])
  have he : (fun j => scale (Fin n) 2 (p j)) = pack e 0 (v + v) := by
    funext j
    obtain ⟨l | l, rfl⟩ := e.surjective j
    · simp [p]
    · simp [p, v, scale_X, two_smul]
  refine linear_of_double ?_ ?_ fun j => ?_
  · rw [scale_subst hp.centered, he]
    exact hF.additive hℓ hp hp h₂ i
  · obtain ⟨j | j, rfl⟩ := e.surjective i
    · simp
    · simp [scale_X, two_smul]
  · have hs := hasSubst_of_constantCoeff_zero hp.centered
    change coeff _ (subst p (ℓ i)) = coeff _ (p i)
    rw [← subst_X (R := k) hs i]
    change coeff _ (subst (pack e 0 (X (R := k))) (ℓ i)) = coeff _ (subst (pack e 0 (X (R := k))) (X (R := k) i))
    rw [right_restrict, right_restrict, coeff_killCompl, coeff_killCompl,
      Finsupp.embDomain_single, hℓ.2.1, coeff_X]
    simp only [Finsupp.single_left_inj one_ne_zero]

end
end SectionConjecture.LogBound.FormalExtension
