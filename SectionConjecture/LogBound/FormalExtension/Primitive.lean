import SectionConjecture.LogBound.FormalExtension.Restrict

/-!
# Formal primitives along the section

Trperiod 779–815. These primitives vanish at the origin. Their
derivatives are entries of the inverse translation Jacobian on
the base chart. They recover the additive law with its actual
vertical correction for every formal sum.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FormalExtension

noncomputable section

open SAV AV Vertical Vertical.Family InverseChart MvPowerSeries

variable {k σ T J : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n r : ℕ}
  {V : Family G n} {s : V.Normalized O} {u : σ → O.R} {b : Parameters O.origin u}

theorem along_derivative (e : J ⊕ Fin n ≃ Fin r) (f : MvPowerSeries (Fin r) k) (j : J) :
    pderiv j (along e f) = along e (pderiv (e (.inl j)) f) := by
  have h := hasSubst_of_constantCoeff_zero (pack_centered (k := k) e constantCoeff_X
    (v := 0) (fun _ => map_zero _))
  rw [along, pderiv_subst_eq_sum h, Finset.sum_eq_single (e (.inl j))]
  · rw [pack_base, pderiv_X_self, mul_one]
    rfl
  · intro i _ hi
    obtain ⟨l | l, rfl⟩ := e.surjective i
    · rw [pack_base, pderiv_X_of_ne (fun he => hi (by rw [he])), mul_zero]
    · rw [pack_vector, Pi.zero_apply, map_zero, mul_zero]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

/-- A single formal group and logarithm for the extension. -/
structure Primitive (s : V.Normalized O) (e : b.J ⊕ Fin n ≃ Fin r) where
  F : Fin r → MvPowerSeries (Fin 2 × Fin r) k
  law : Universal s e F
  ℓ : Fin r → MvPowerSeries (Fin r) k
  log : law.group.IsLogarithm (RingHom.id k) ℓ

theorem primitive [CharZero k] (s : V.Normalized O) (e : b.J ⊕ Fin n ≃ Fin r)
    {f : O.R →ₐ[k] b.Series} (hf : b.IsInverse f)
    {L : Type} [NormedField L] [Algebra k L] (A : Law s L) : Nonempty (Primitive s e) := by
  obtain ⟨F, h⟩ := universal s e hf A
  obtain ⟨ℓ, hℓ, _⟩ := h.group.exists_isLogarithm (RingHom.id k) h.comm
  exact ⟨⟨F, h, ℓ, hℓ⟩⟩

namespace Primitive

variable {e : b.J ⊕ Fin n ≃ Fin r} (P : Primitive s e)

/-- The logarithm at the normalized section. -/
def series (i : Fin r) : b.Series := along e (P.ℓ i)

theorem origin (i : Fin r) : constantCoeff (P.series i) = 0 :=
  (closed_point (pack_centered e constantCoeff_X (fun _ => map_zero _)) (P.ℓ i)).trans (P.log.1 i)

theorem derivative (i : Fin r) (j : b.J) :
    pderiv j (P.series i) = along e (P.law.group.jacobian⁻¹ i (e (.inl j))) := by
  rw [series, along_derivative, differential P.log]

theorem addition [CharZero k] {x y z : O.R →ₐ[k] MvPowerSeries T k}
    {v : Fin n → MvPowerSeries T k}
    (hx : ∀ a, constantCoeff (x a) = O.origin a) (hy : ∀ a, constantCoeff (y a) = O.origin a)
    (hz : ∀ a, constantCoeff (z a) = O.origin a) (hv : ∀ i, constantCoeff (v i) = 0)
    (he : V.map x s.val + V.map y s.val = split s z v) (i : Fin r) :
    subst (z ∘ b.coord) (P.series i) + pack e 0 v i =
      subst (x ∘ b.coord) (P.series i) + subst (y ∘ b.coord) (P.series i) := by
  have h : Presents s e (pack e (z ∘ b.coord) v) (split s x 0 + split s y 0) := by
    rw [show split s x 0 + split s y 0 = split s z v by simpa [split] using he]
    exact .of_split hz hv
  have hx₀ (j) : constantCoeff ((x ∘ b.coord) j) = 0 := (hx _).trans (b.coord_zero j)
  have hy₀ (j) : constantCoeff ((y ∘ b.coord) j) = 0 := (hy _).trans (b.coord_zero j)
  rw [series, ← P.law.log_split P.log hz hv, subst_along _ hx₀, subst_along _ hy₀]
  exact P.law.additive P.log (.of_split hx (fun _ => map_zero _))
    (.of_split hy (fun _ => map_zero _)) h i

end Primitive
end
end SectionConjecture.LogBound.FormalExtension
