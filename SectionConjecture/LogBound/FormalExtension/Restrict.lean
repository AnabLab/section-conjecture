import SectionConjecture.LogBound.FormalExtension.Vertical

/-!
# The logarithm along the normalized section

Trperiod 779–815. Take the formal primitive on the base variables
alone. For an arbitrary point the vertical vector contributes
exactly its own coordinates to the logarithm.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FormalExtension

noncomputable section

open SAV AV Vertical InverseChart MvPowerSeries

variable {k σ T J : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n r : ℕ}
  {V : Family G n} {s : V.Normalized O} {u : σ → O.R} {b : Parameters O.origin u}

theorem pack_centered (e : J ⊕ Fin n ≃ Fin r)
    {x : J → MvPowerSeries T k} {v : Fin n → MvPowerSeries T k}
    (hx : ∀ i, constantCoeff (x i) = 0) (hv : ∀ j, constantCoeff (v j) = 0)
    (i : Fin r) : constantCoeff (pack e x v i) = 0 := by
  obtain ⟨j | j, rfl⟩ := e.surjective i
  · rw [pack_base, hx]
  · rw [pack_vector, hv]

theorem subst_pack (e : J ⊕ Fin n ≃ Fin r) {U : Type}
    (a : U → MvPowerSeries T k) (x : J → MvPowerSeries U k) (v : Fin n → MvPowerSeries U k) :
    (fun i => subst a (pack e x v i)) =
      pack e (fun j => subst a (x j)) (fun j => subst a (v j)) := by
  funext i
  obtain ⟨j | j, rfl⟩ := e.surjective i
  · rw [pack_base, pack_base]
  · rw [pack_vector, pack_vector]

/-- Restrict a formal function to the normalized section. -/
def along (e : J ⊕ Fin n ≃ Fin r) (f : MvPowerSeries (Fin r) k) : MvPowerSeries J k :=
  subst (pack e X 0) f

theorem subst_along [Finite J] (e : J ⊕ Fin n ≃ Fin r)
    {x : J → MvPowerSeries T k} (hx : ∀ i, constantCoeff (x i) = 0)
    (f : MvPowerSeries (Fin r) k) : subst x (along e f) = subst (pack e x 0) f := by
  have hs := hasSubst_of_constantCoeff_zero hx
  have h := hasSubst_of_constantCoeff_zero (pack_centered (k := k) e constantCoeff_X
    (v := 0) (fun _ => map_zero _))
  rw [along, subst_comp_subst_apply h hs, subst_pack e x]
  simp only [subst_X hs, Pi.zero_apply, ← substAlgHom_apply hs, map_zero]
  rfl

variable [CharZero k] {e : b.J ⊕ Fin n ≃ Fin r} {F : Fin r → MvPowerSeries (Fin 2 × Fin r) k}
  {ℓ : Fin r → MvPowerSeries (Fin r) k}

theorem Universal.vector (hF : Universal s e F)
    (hℓ : hF.group.IsLogarithm (RingHom.id k) ℓ)
    {v : Fin n → MvPowerSeries T k} (hv : ∀ j, constantCoeff (v j) = 0) (i : Fin r) :
    subst (pack e 0 v) (ℓ i) = pack e 0 v i := by
  have hs := hasSubst_of_constantCoeff_zero hv
  have h := hasSubst_of_constantCoeff_zero (pack_centered (k := k) e
    (x := 0) (fun _ => map_zero _) constantCoeff_X)
  have he := congrArg (subst v) (hF.vector_X hℓ i)
  rw [subst_comp_subst_apply h hs, subst_pack e v] at he
  have h' := congrFun (subst_pack e v 0 X) i
  rw [h'] at he
  simp only [subst_X hs, Pi.zero_apply, ← substAlgHom_apply hs, map_zero] at he
  exact he

theorem Universal.log_split (hF : Universal s e F)
    (hℓ : hF.group.IsLogarithm (RingHom.id k) ℓ)
    {x : O.R →ₐ[k] MvPowerSeries T k} {v : Fin n → MvPowerSeries T k}
    (hx : ∀ a, constantCoeff (x a) = O.origin a) (hv : ∀ j, constantCoeff (v j) = 0)
    (i : Fin r) : subst (pack e (x ∘ b.coord) v) (ℓ i) =
      subst (x ∘ b.coord) (along e (ℓ i)) + pack e 0 v i := by
  have h : Presents s e (pack e (x ∘ b.coord) v) (split s x 0 + V.ι _ v) := by
    rw [show split s x 0 + V.ι _ v = split s x v by simp [split]]
    exact .of_split hx hv
  have h₀ (j) : constantCoeff ((x ∘ b.coord) j) = 0 := (hx _).trans (b.coord_zero j)
  rw [hF.additive hℓ (.of_split hx (fun _ => map_zero _)) (.vector hv) h,
    hF.vector hℓ hv, subst_along e h₀]
  rfl

end
end SectionConjecture.LogBound.FormalExtension
