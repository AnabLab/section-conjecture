import SectionConjecture.LogBound.TorusCharts.SplitGerms
import SectionConjecture.LogBound.TorusExpansion.TranslatedLog

/-!
# Regular differentials of the logarithm on the translated chart

Trperiod 950–969. Split the logarithm into the primitive on the base
and the vertical vector. The base differential is regular because all
functions of the origin chart pull back to regular germs. The chain
rule then uses only the first derivatives of the formal parameters.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FormalExtension.Primitive

noncomputable section

open SAV AV Vertical Vertical.Family InverseChart MvPowerSeries RegularForms

variable {k E σ ρ : Type} [Field k] [CommRing E] [Algebra k E]
  {G : AbVar k} {O : OriginChart G} {n r h : ℕ}
  {V : Family G n} {s : V.Normalized O} {u : σ → O.R} {b : Parameters O.origin u}
  {e : b.J ⊕ Fin n ≃ Fin r} {f : O.R →ₐ[k] b.Series}
  {χ : E →ₐ[k] k} {F : E →ₐ[k] MvPowerSeries (Fin h) k}
  {x : O.R →ₐ[k] MvPowerSeries (Fin h) k}

/-- Pull back the numerator and denominator along the same formal point. -/
private theorem subst_germ (hf : b.IsInverse f) (hF : centre.comp F = χ)
    (hx : ∀ a, constantCoeff (x a) = O.origin a) (hx' : ∀ a, x a ∈ germs χ F)
    {y : b.Series} (hy : y ∈ germs O.origin f) :
    subst (x ∘ b.coord) y ∈ germs χ F := by
  obtain ⟨d, hd⟩ := hy
  have hs : HasSubst (fun j => x (b.coord j)) :=
    hasSubst_of_constantCoeff_zero (fun j => (hx _).trans (b.coord_zero j))
  have he := congrArg (subst (fun j => x (b.coord j))) hd
  rw [subst_mul hs, hf.subst_eq hx, hf.subst_eq hx] at he
  have hu : IsUnit (x d.den) := by
    rw [isUnit_iff_constantCoeff, hx, isUnit_iff_ne_zero]
    exact d.nz
  have hF' : ∀ a, constantCoeff (F a) = χ a := DFunLike.congr_fun hF
  exact divide hF' (hx' d.den) (hx' d.num) hu he

variable {L : Type} [NormedField L] [Algebra k L] (P : Primitive s e) (A : Law s L)
  {p : Fin r → MvPowerSeries (Fin h) k} {Z : V.B E}

include A in
/-- In a split presentation, the vertical part of the logarithm is linear.
Each term of the horizontal derivative is the pullback of a regular
differential coefficient times a derivative of one parameter. -/
theorem log_mem [CharZero k] (hf : b.IsInverse f) (hF : centre.comp F = χ)
    (hp : Presents s e p (V.map F Z)) (j : Fin h)
    (hd : ∀ l, pderiv j (p l) ∈ germs χ F) (i : Fin r) :
    pderiv j (subst p (P.ℓ i)) ∈ germs χ F := by
  have hZ := hp.at_centre
  rw [V.comp, hF] at hZ
  obtain ⟨x, v, hx, hv, hx', _, he⟩ := TorusCharts.split_germs s hF hZ
  have heq : p = pack e (x ∘ b.coord) v := hp.inj (by rw [← he]; exact .of_split hx hv)
  rw [heq] at hd ⊢
  rw [P.law.log_split P.log hx hv, map_add]
  apply Subalgebra.add_mem
  · have hs : HasSubst (x ∘ b.coord) :=
      hasSubst_of_constantCoeff_zero (fun l => (hx _).trans (b.coord_zero l))
    rw [pderiv_subst_eq_sum hs]
    refine Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ ?_ ?_
    · exact subst_germ hf hF hx hx' (primitive_mem A P hf i l)
    · simpa only [pack_base] using hd (e (.inl l))
  · obtain ⟨l | l, rfl⟩ := e.surjective i
    · rw [pack_base, Pi.zero_apply, map_zero]
      exact Subalgebra.zero_mem _
    · rw [pack_vector]
      simpa only [pack_vector] using hd (e (.inr l))

include A in
/-- All displayed Lie coordinates satisfy the regularity hypothesis in
the original scalar chart, including after any fixed change of rows. -/
theorem chartLog_mem [CharZero k] (z : ρ → O.R) (hf : b.IsInverse f) (hF : centre.comp F = χ)
    (hp : Presents s e p (V.map F Z))
    (hd : ∀ j l, pderiv j (p l) ∈ germs χ F) (i : ρ ⊕ Fin n) (j : Fin h) :
    pderiv j (P.chartLog z p i) ∈ germs χ F := by
  cases i with
  | inl l =>
    rw [chartLog, Sum.elim_inl, map_sum]
    refine Subalgebra.sum_mem _ fun t _ => ?_
    rw [Derivation.map_smul]
    exact (germs _ _).smul_mem (P.log_mem A hf hF hp j (hd j) _) _
  | inr l => exact P.log_mem A hf hF hp j (hd j) _

end
end SectionConjecture.LogBound.FormalExtension.Primitive
