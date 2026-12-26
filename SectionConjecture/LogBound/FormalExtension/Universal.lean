import SectionConjecture.LogBound.FormalExtension.Centre
import SectionConjecture.Foundations.MvFormalGroup

/-!
# The sum of two universal formal points

Trperiod 779–815. Apply the chart to the two independent tuples of
variables. Every formal sum is obtained from this one by substitution.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FormalExtension

noncomputable section

open SAV AV Vertical Vertical.Family InverseChart MvPowerSeries MvFormalGroup

variable {k σ T U : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n r : ℕ}
  {V : Family G n} {s : V.Normalized O} {u : σ → O.R} {b : Parameters O.origin u}
  {e : b.J ⊕ Fin n ≃ Fin r} {p q : Fin r → MvPowerSeries T k} {Y Z : V.B (MvPowerSeries T k)}

theorem Presents.substitute (hp : Presents s e p Y) {a : T → MvPowerSeries U k}
    [Finite T] (ha : ∀ t, constantCoeff (a t) = 0) :
    Presents s e (fun i => subst a (p i)) (V.map (substAlgHom
      (hasSubst_of_constantCoeff_zero ha)) Y) := by
  obtain ⟨x, v, hx, hv, hi, hj, rfl⟩ := hp
  rw [map_split]
  refine ⟨_, _, fun r => ?_, fun j => ?_, fun i => ?_, fun j => ?_, rfl⟩
  · rw [AlgHom.comp_apply, substAlgHom_apply, closed_point ha, hx]
  · rw [Function.comp_apply, substAlgHom_apply, closed_point ha, hv]
  · rw [AlgHom.comp_apply, substAlgHom_apply, hi]
  · rw [Function.comp_apply, substAlgHom_apply, hj]

/-- The law represents the sum of the two independent formal points. -/
def Universal (s : V.Normalized O) (e : b.J ⊕ Fin n ≃ Fin r)
    (F : Fin r → MvPowerSeries (Fin 2 × Fin r) k) : Prop :=
  ∃ Y Z, Presents s e (fun i => X ((0 : Fin 2), i)) Y ∧
    Presents s e (fun i => X ((1 : Fin 2), i)) Z ∧ Presents s e F (Y + Z)

theorem universal (s : V.Normalized O) (e : b.J ⊕ Fin n ≃ Fin r)
    {f : O.R →ₐ[k] b.Series} (hf : b.IsInverse f)
    {L : Type} [NormedField L] [Algebra k L] (A : Law s L) : ∃ F, Universal s e F := by
  have h (c : Fin 2) : ∃ Y, Presents s e (fun i => X (c, i)) Y :=
    Presents.exists_point hf fun _ => constantCoeff_X _
  obtain ⟨Y, hY⟩ := h 0
  obtain ⟨Z, hZ⟩ := h 1
  obtain ⟨F, hF⟩ := hY.add A hZ
  exact ⟨F, Y, Z, hY, hZ, hF⟩

namespace Universal

variable {F : Fin r → MvPowerSeries (Fin 2 × Fin r) k}

theorem sum (hF : Universal s e F) (hp : Presents s e p Y) (hq : Presents s e q Z) :
    Presents s e (fun i => subst₂ (F i) p q) (Y + Z) := by
  obtain ⟨Y', Z', hY, hZ, h⟩ := hF
  let a := fun x : Fin 2 × Fin r => ![p, q] x.1 x.2
  have ha (x) : constantCoeff (a x) = 0 := by
    rcases x with ⟨c, i⟩
    fin_cases c
    exacts [hp.centered i, hq.centered i]
  have hy := hY.substitute ha
  have hz := hZ.substitute ha
  simp only [subst_X (hasSubst_of_constantCoeff_zero ha)] at hy hz
  have hs := h.substitute ha
  rw [map_add, hy.unique hp, hz.unique hq] at hs
  exact hs

end Universal
end
end SectionConjecture.LogBound.FormalExtension
