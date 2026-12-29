import SectionConjecture.LogBound.RegularForms.LawValues

/-!
# First derivatives of a sum in formal coordinates

Trperiod 779–815. Apply the preceding result to all the coordinates
of the sum, including the vertical block of the extension.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.RegularForms

open SAV AV Vertical Vertical.Family FormalExtension Division MvPowerSeries InverseChart

variable {k σ T : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n r : ℕ}
  {V : Family G n} {s : V.Normalized O} {u : σ → O.R} {b : Parameters O.origin u}
  {e : b.J ⊕ Fin n ≃ Fin r} {p : Fin r → MvPowerSeries T k}
  {L : Type} [NormedField L] [Algebra k L] (A : Law s L)
  {f : O.R →ₐ[k] b.Series} {φ : MvPowerSeries T k →ₐ[k] b.Series} {i : T}

include A in
theorem sum_mem (hf : b.IsInverse f)
    {x y : O.R →ₐ[k] MvPowerSeries T k} {v w : Fin n → MvPowerSeries T k}
    (hx : ∀ a, constantCoeff (x a) = O.origin a) (hy : ∀ a, constantCoeff (y a) = O.origin a)
    (hx' : ∀ a, x a ∈ firstOrder O.origin f φ i)
    (hy' : ∀ a, y a ∈ firstOrder O.origin f φ i)
    (hv : ∀ j, v j ∈ firstOrder O.origin f φ i)
    (hw : ∀ j, w j ∈ firstOrder O.origin f φ i)
    (h : Presents s e p (split s x v + split s y w)) (j : Fin r) :
    p j ∈ firstOrder O.origin f φ i := by
  obtain ⟨z, t, _, _, h₁, h₂, he⟩ := h
  have hd := FormalExtension.regular A hx hy
  rw [add_split A x y v w hd] at he
  obtain ⟨hz, ht⟩ := split_inj s he
  obtain ⟨l | l, rfl⟩ := e.surjective j
  · rw [← h₁, hz, AlgHom.comp_apply]
    exact localized hf.origin hx' hy' hd _
  · rw [← h₂, ht, Pi.add_apply, Pi.add_apply, Function.comp_apply]
    exact add_mem (add_mem (hv l) (hw l)) (localized hf.origin hx' hy' hd _)

end SectionConjecture.LogBound.RegularForms
